//! Variable naming: debug-info names where available, generated otherwise.

use std::collections::{BTreeMap, BTreeSet};

use disassembler::Proto;
use lua_ast::is_lua_ident;

use crate::webs::{Analysis, VarId};

/// Register of each debug local: the number of locals still active when it
/// starts (locals are allocated in declaration order).
fn local_regs(proto: &Proto) -> Vec<u16> {
    let locs = &proto.locals;
    // Luau records each local's register.
    if locs.iter().all(|l| l.reg.is_some()) && !locs.is_empty() {
        return locs.iter().map(|l| l.reg.unwrap()).collect();
    }
    let mut regs = vec![0u16; locs.len()];
    let mut active: Vec<usize> = Vec::new();
    for i in 0..locs.len() {
        let s = locs[i].start_pc;
        active.retain(|&j| locs[j].end_pc > s);
        regs[i] = active.len() as u16;
        active.push(i);
    }
    regs
}

/// Source names from the debug info, by variable.
pub fn debug_names(proto: &Proto, an: &Analysis) -> BTreeMap<VarId, String> {
    let mut out = BTreeMap::new();
    if proto.locals.is_empty() { return out; }
    let regs = local_regs(proto);
    let find = |reg: u16, pc: usize, def: bool| -> Option<&str> {
        let mut best: Option<usize> = None;
        for (i, l) in proto.locals.iter().enumerate() {
            if regs[i] != reg || l.name.starts_with('(') { continue; }
            let active = if def { l.start_pc <= pc + 1 && pc < l.end_pc } else { l.start_pc <= pc && pc < l.end_pc };
            if active && best.map_or(true, |b| proto.locals[b].start_pc <= l.start_pc) { best = Some(i); }
        }
        best.map(|i| proto.locals[i].name.as_str())
    };
    for (v, info) in an.vars.iter().enumerate() {
        let name = if let Some(p) = info.param {
            // A 5.5 vararg parameter starts after VARARGPREP.
            find(p, 0, false).or_else(|| find(p, 1, false))
        } else {
            info.def_pcs.iter().find_map(|&pc| find(info.reg, pc, true))
                .or_else(|| info.use_pcs.iter().find_map(|&pc| find(info.reg, pc, false)))
        };
        if let Some(n) = name {
            if is_lua_ident(n) { out.insert(v, n.to_string()); }
        }
    }
    out
}

/// Pick final names.  `kinds` says what each variable holds ('t' table,
/// 'f' function, 'i'/'k'/'v' loop variables, otherwise plain).
pub fn assign(
    vars: &BTreeSet<VarId>,
    params: &[VarId],
    debug: &BTreeMap<VarId, String>,
    kinds: &BTreeMap<VarId, char>,
    avoid: &BTreeSet<String>,
) -> BTreeMap<VarId, String> {
    let mut taken: BTreeSet<String> = avoid.clone();
    let mut out = BTreeMap::new();
    let fresh = |base: &str, taken: &mut BTreeSet<String>| -> String {
        let mut k = 2;
        loop {
            let n = format!("{}_{}", base, k);
            if !taken.contains(&n) { taken.insert(n.clone()); return n; }
            k += 1;
        }
    };
    let mut counters: BTreeMap<&str, usize> = BTreeMap::new();
    let mut generated = |prefix: &'static str, taken: &mut BTreeSet<String>| -> String {
        let c = counters.entry(prefix).or_insert(0);
        loop {
            let n = format!("{}{}", prefix, *c);
            *c += 1;
            if !taken.contains(&n) { taken.insert(n.clone()); return n; }
        }
    };
    let order: Vec<VarId> = params.iter().copied().chain(vars.iter().copied().filter(|v| !params.contains(v))).collect();
    for v in order {
        let name = if let Some(d) = debug.get(&v) {
            if taken.contains(d) { fresh(d, &mut taken) } else { taken.insert(d.clone()); d.clone() }
        } else if params.contains(&v) {
            generated("_p", &mut taken)
        } else {
            let prefix = match kinds.get(&v) {
                Some('t') => "_t",
                Some('f') => "_f",
                Some('i') => "_i",
                Some('k') => "_k",
                _ => "_v",
            };
            generated(prefix, &mut taken)
        };
        out.insert(v, name);
    }
    out
}



use lua_ast::{Block, Expr, Stat};

pub fn semantic_names(body: &Block) -> BTreeMap<VarId, String> {
    let mut out = BTreeMap::new();
    let mut assignments = Vec::new();
    collect_assignments(body, &mut assignments);
    for _ in 0..4 {
        let before = out.len();
        for (id, rhs) in &assignments {
            if let Some(name) = semantic_expr_name(rhs, &out) { out.entry(*id).or_insert(name); }
        }
        if out.len() == before { break; }
    }
    out
}

fn collect_assignments(body: &Block, out: &mut Vec<(VarId, Expr)>) {
    for stat in body {
        match stat {
            Stat::Local { names, values } => {
                for (lhs, rhs) in names.iter().zip(values.iter()) {
                    if let Some(id) = var_name_id(lhs) { out.push((id, rhs.clone())); }
                }
            }
            Stat::Assign { lhs, rhs } => {
                for (lhs, rhs) in lhs.iter().zip(rhs.iter()) {
                    if let Some(id) = var_id(lhs) { out.push((id, rhs.clone())); }
                }
            }
            _ => {}
        }
        crate::astpass::for_each_child(stat, &mut |child| collect_assignments(child, out));
    }
}

fn var_id(expr: &Expr) -> Option<VarId> {
    let Expr::Name(name) = expr else { return None };
    name.strip_prefix("@v").and_then(|value| value.parse().ok())
}

fn var_name_id(name: &str) -> Option<VarId> {
    name.strip_prefix("@v").and_then(|value| value.parse().ok())
}

fn ident_tail(expr: &Expr) -> Option<&str> {
    match expr {
        Expr::Name(name) if is_lua_ident(name) => Some(name),
        Expr::Index { key, .. } => key.as_str_utf8().filter(|name| is_lua_ident(name)),
        _ => None,
    }
}

fn expr_name(expr: &Expr, suggestions: &BTreeMap<VarId, String>) -> Option<String> {
    if let Some(name) = ident_tail(expr) { return Some(name.to_owned()); }
    if let Some(id) = var_id(expr) { return suggestions.get(&id).cloned(); }
    None
}

fn expr_path(expr: &Expr) -> Option<Vec<String>> {
    match expr {
        Expr::Name(name) if is_lua_ident(name) => Some(vec![name.clone()]),
        Expr::Index { table, key } => {
            let mut path = expr_path(table)?;
            path.push(key.as_str_utf8()?.to_owned());
            Some(path)
        }
        _ => None,
    }
}

fn lower_camel(name: &str) -> String {
    let mut chars = name.chars();
    match chars.next() {
        Some(first) => first.to_lowercase().collect::<String>() + chars.as_str(),
        None => String::new(),
    }
}

fn semantic_expr_name(expr: &Expr, suggestions: &BTreeMap<VarId, String>) -> Option<String> {
    match expr {
        Expr::Name(name) if matches!(name.as_str(), "workspace" | "script") => Some(name.clone()),
        Expr::Index { table, key } => {
            let member = key.as_str_utf8()?;
            if let Some(path) = expr_path(expr) {
                if path.len() >= 3 && path[0] == "Enum" {
                    let enum_type = &path[path.len() - 2];
                    let enum_member = &path[path.len() - 1];
                    let suffix = enum_type.strip_prefix("User").unwrap_or(enum_type);
                    return Some(format!("{}{}", lower_camel(enum_member), suffix));
                }
            }
            let base = expr_name(table, suggestions)?;
            if base == "_G" && member == "classes" { return Some("classes".into()); }
            if base == "_G" && member == "NEXT" { return Some("NEXT".into()); }
            if base == "classes" { return Some(format!("{}Module", lower_camel(member))); }
            if base == "game" { return Some(member.to_owned()); }
            if base == "CFrame" && member == "fromOrientation" { return Some(member.to_owned()); }
            None
        }
        Expr::Call { func, args } => {
            let member = ident_tail(func)?;
            let base = match func.as_ref() { Expr::Index { table, .. } => expr_name(table, suggestions), _ => None }?;
            if base == "game" && member == "GetService" {
                if let Some(Expr::Str(value)) = args.first() {
                    if let Ok(name) = std::str::from_utf8(value) { return Some(name.to_owned()); }
                }
            }
            if base == "Enum" { return Some(format!("{}Value", lower_camel(member))); }
            match (base.as_str(), member) {
                ("CFrame", "fromOrientation") => Some("fromOrientation".into()),
                ("Random", "new") => Some("randomGenerator".into()),
                ("RaycastParams", "new") => Some("raycastParams".into()),
                ("CFrame", "new") => Some("cframe".into()),
                _ => None,
            }
        }
        Expr::Method { obj, method, args } if method == "GetService" => {
            if let Some(Expr::Str(value)) = args.first() {
                if let Ok(name) = std::str::from_utf8(value) {
                    if is_lua_ident(name) {
                        let local_name = match name {
                            "RunService" => "runService".to_owned(),
                            "Players" => "playersService".to_owned(),
                            "Workspace" => "workspaceService".to_owned(),
                            _ => format!("{}Service", lower_camel(name)),
                        };
                        return Some(local_name);
                    }
                }
            }
            let _ = obj;
            None
        }
        _ => None,
    }
}123456789101112131415161718192021222324252627282930313233343536373839404142434445464748495051525354555657585960616263646566676869707172737475767778798081828384858687888990919293949596979899100101102103104105106107108109110111112113114115116117118119120121122123124125126127128129130131132133134135136137138139140141153154155156157158159160161162163164165166167168169170171172173174175176177178179180181182183184185186187188189190191192193194195196197198199200201202203204205206207208209210211212213214215216217218219220221222223224225226//! Variable naming: debug-info names where available, generated otherwise.
use std::collections::{BTreeMap, BTreeSet};
use disassembler::Proto;use lua_ast::is_lua_ident;
use crate::webs::{Analysis, VarId};
/// Register of each debug local: the number of locals still active when it/// starts (locals are allocated in declaration order).fn local_regs(proto: &Proto) -> Vec<u16> {    let locs = &proto.locals;    // Luau records each local's register.    if locs.iter().all(|l| l.reg.is_some()) && !locs.is_empty() {        return locs.iter().map(|l| l.reg.unwrap()).collect();    }    let mut regs = vec![0u16; locs.len()];    let mut active: Vec<usize> = Vec::new();    for i in 0..locs.len() {        let s = locs[i].start_pc;        active.retain(|&j| locs[j].end_pc > s);        regs[i] = active.len() as u16;        active.push(i);    }    regs}
/// Source names from the debug info, by variable.pub fn debug_names(proto: &Proto, an: &Analysis) -> BTreeMap<VarId, String> {    let mut out = BTreeMap::new();    if proto.locals.is_empty() { return out; }    let regs = local_regs(proto);    let find = |reg: u16, pc: usize, def: bool| -> Option<&str> {        let mut best: Option<usize> = None;        for (i, l) in proto.locals.iter().enumerate() {            if regs[i] != reg || l.name.starts_with('(') { continue; }            let active = if def { l.start_pc <= pc + 1 && pc < l.end_pc } else { l.start_pc <= pc && pc < l.end_pc };            if active && best.map_or(true, |b| proto.locals[b].start_pc <= l.start_pc) { best = Some(i); }        }        best.map(|i| proto.locals[i].name.as_str())    };    for (v, info) in an.vars.iter().enumerate() {        let name = if let Some(p) = info.param {            // A 5.5 vararg parameter starts after VARARGPREP.            find(p, 0, false).or_else(|| find(p, 1, false))        } else {            info.def_pcs.iter().find_map(|&pc| find(info.reg, pc, true))                .or_else(|| info.use_pcs.iter().find_map(|&pc| find(info.reg, pc, false)))        };        if let Some(n) = name {            if is_lua_ident(n) { out.insert(v, n.to_string()); }        }    }    out}
/// Pick final names.  `kinds` says what each variable holds ('t' table,/// 'f' function, 'i'/'k'/'v' loop variables, otherwise plain).pub fn assign(    vars: &BTreeSet<VarId>,    params: &[VarId],    debug: &BTreeMap<VarId, String>,    kinds: &BTreeMap<VarId, char>,    avoid: &BTreeSet<String>,) -> BTreeMap<VarId, String> {    let mut taken: BTreeSet<String> = avoid.clone();    let mut out = BTreeMap::new();    let fresh = |base: &str, taken: &mut BTreeSet<String>| -> String {        let mut k = 2;        loop {            let n = format!("{}_{}", base, k);            if !taken.contains(&n) { taken.insert(n.clone()); return n; }            k += 1;        }    };    let mut counters: BTreeMap<&str, usize> = BTreeMap::new();    let mut generated = |prefix: &'static str, taken: &mut BTreeSet<String>| -> String {        let c = counters.entry(prefix).or_insert(0);        loop {            let n = format!("{}{}", prefix, *c);            *c += 1;            if !taken.contains(&n) { taken.insert(n.clone()); return n; }        }    };    let order: Vec<VarId> = params.iter().copied().chain(vars.iter().copied().filter(|v| !params.contains(v))).collect();    for v in order {        let name = if let Some(d) = debug.get(&v) {            if taken.contains(d) { fresh(d, &mut taken) } else { taken.insert(d.clone()); d.clone() }        } else if params.contains(&v) {            generated("_p", &mut taken)        } else {            let prefix = match kinds.get(&v) {                Some('t') => "_t",                Some('f') => "_f",                Some('i') => "_i",                Some('k') => "_k",                _ => "_v",            };            generated(prefix, &mut taken)        };        out.insert(v, name);    }    out}


use lua_ast::{Block, Expr, Stat};
pub fn semantic_names(body: &Block) -> BTreeMap<VarId, String> {    let mut out = BTreeMap::new();    let mut assignments = Vec::new();    collect_assignments(body, &mut assignments);    for _ in 0..4 {        let before = out.len();        for (id, rhs) in &assignments {            if let Some(name) = semantic_expr_name(rhs, &out) { out.entry(*id).or_insert(name); }        }        if out.len() == before { break; }    }    out}
fn collect_assignments(body: &Block, out: &mut Vec<(VarId, Expr)>) {    for stat in body {        match stat {            Stat::Local { names, values } => {                for (lhs, rhs) in names.iter().zip(values.iter()) {                    if let Some(id) = var_name_id(lhs) { out.push((id, rhs.clone())); }                }            }            Stat::Assign { lhs, rhs } => {                for (lhs, rhs) in lhs.iter().zip(rhs.iter()) {                    if let Some(id) = var_id(lhs) { out.push((id, rhs.clone())); }                }            }            _ => {}        }        crate::astpass::for_each_child(stat, &mut |child| collect_assignments(child, out));    }fn ident_tail(expr: &Expr) -> Option<&str> {    match expr {        Expr::Name(name) if is_lua_ident(name) => Some(name),        Expr::Index { key, .. } => key.as_str_utf8().filter(|name| is_lua_ident(name)),        _ => None,    }}
fn expr_name(expr: &Expr, suggestions: &BTreeMap<VarId, String>) -> Option<String> {    if let Some(name) = ident_tail(expr) { return Some(name.to_owned()); }    if let Some(id) = var_id(expr) { return suggestions.get(&id).cloned(); }    None}
fn expr_path(expr: &Expr) -> Option<Vec<String>> {    match expr {        Expr::Name(name) if is_lua_ident(name) => Some(vec![name.clone()]),        Expr::Index { table, key } => {            let mut path = expr_path(table)?;            path.push(key.as_str_utf8()?.to_owned());            Some(path)        }        _ => None,    }}
fn lower_camel(name: &str) -> String {    let mut chars = name.chars();    match chars.next() {        Some(first) => first.to_lowercase().collect::<String>() + chars.as_str(),        None => String::new(),    }}
fn semantic_expr_name(expr: &Expr, suggestions: &BTreeMap<VarId, String>) -> Option<String> {    match expr {        Expr::Name(name) if matches!(name.as_str(), "workspace" | "script") => Some(name.clone()),        Expr::Index { table, key } => {            let member = key.as_str_utf8()?;            if let Some(path) = expr_path(expr) {                if path.len() >= 3 && path[0] == "Enum" {                    let enum_type = &path[path.len() - 2];                    let enum_member = &path[path.len() - 1];                    return Some(format!("{}{}", lower_camel(enum_member), enum_type));                }            }            let base = expr_name(table, suggestions)?;            if base == "_G" && member == "classes" { return Some("classes".into()); }            if base == "_G" && member == "NEXT" { return Some("NEXT".into()); }            if base == "classes" { return Some(format!("{}Module", lower_camel(member))); }            if base == "game" { return Some(member.to_owned()); }            if base == "CFrame" && member == "fromOrientation" { return Some(member.to_owned()); }            None        }        Expr::Call { func, args } => {            let member = ident_tail(func)?;            let base = match func.as_ref() { Expr::Index { table, .. } => expr_name(table, suggestions), _ => None }?;            if base == "game" && member == "GetService" {                if let Some(Expr::Str(value)) = args.first() {                    if let Ok(name) = std::str::from_utf8(value) { return Some(name.to_owned()); }                }            }            if base == "Enum" { return Some(format!("{}Value", lower_camel(member))); }            match (base.as_str(), member) {                ("CFrame", "fromOrientation") => Some("fromOrientation".into()),                ("Random", "new") => Some("randomGenerator".into()),                ("RaycastParams", "new") => Some("raycastParams".into()),                ("CFrame", "new") => Some("cframe".into()),                _ => None,            }        }        _ => None,    }}
