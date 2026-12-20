//! Presentation passes for recovered source. Keep mutable values, repeated
//! calls and expressions with unknown effects in their original order.
use crate::{astpass, webs::VarId};
use lua_ast::{BinOp as B, Block, Expr as E, Stat as S, UnOp};
use std::collections::{BTreeMap, BTreeSet};

fn id(n: &str) -> Option<VarId> {
    n.strip_prefix("@v")?.parse().ok()
}

fn copy(s: &S) -> Option<(&str, &str)> {
    let S::Assign { lhs, rhs } = s else {
        return None;
    };
    let ([E::Name(dest)], [E::Name(src)]) = (lhs.as_slice(), rhs.as_slice()) else {
        return None;
    };
    (id(dest).is_some() && id(src).is_some()).then_some((dest, src))
}

pub fn clean_copies(body: &mut Block, pinned: &[bool]) {
    let mut mutable = BTreeSet::new();
    writes(body, &mut mutable);
    let mut aliases = BTreeMap::<String, String>::new();
    fn scan(
        block: &mut Block,
        pinned: &[bool],
        mutable: &BTreeSet<String>,
        aliases: &mut BTreeMap<String, String>,
    ) {
        block.retain_mut(|s| {
            astpass::for_each_child_mut(s, &mut |b| scan(b, pinned, mutable, aliases));
            if let S::Local { names, values } = s
                && let ([dest], [E::Name(src)]) = (names.as_slice(), values.as_slice())
                && let (Some(a), Some(b)) = (id(dest), id(src))
                && a != b
                && pinned.get(a) == Some(&false)
                && pinned.get(b) == Some(&false)
                && !mutable.contains(src)
                && !mutable.contains(dest)
            {
                let original = aliases.get(src).unwrap_or(src).clone();
                aliases.insert(dest.clone(), original);
                return false;
            }
            true
        });
    }
    scan(body, pinned, &mutable, &mut aliases);
    if !aliases.is_empty() {
        lua_ast::transform_block(body, &mut |e| {
            if let E::Name(n) = e
                && let Some(a) = aliases.get(n)
            {
                n.clone_from(a);
            }
        });
    }
    eliminate_adjacent(body);
}

fn eliminate_adjacent(body: &mut Block) {
    let mut out = Vec::with_capacity(body.len());
    for mut s in std::mem::take(body) {
        astpass::for_each_child_mut(&mut s, &mut eliminate_adjacent);
        if let Some((d, v)) = copy(&s) {
            if d == v || out.last().and_then(copy) == Some((d, v)) {
                continue;
            }
            if let Some(S::Local { names, values }) = out.last() {
                if matches!((names.as_slice(),values.as_slice()), ([n],[E::Name(a)]) if n==d && a==v)
                {
                    continue;
                }
            }
        }
        out.push(s);
    }
    *body = out;
}

fn number(e: &E) -> Option<f64> {
    match e {
        E::Float(x) if x.is_finite() => Some(*x),
        E::Integer(x) if x.unsigned_abs() <= 1 << 53 => Some(*x as f64),
        _ => None,
    }
}

fn calc(e: &E) -> Option<E> {
    let boolean = |v| if v { E::True } else { E::False };
    let n = match e {
        E::UnOp {
            op: UnOp::Neg,
            operand,
        } => -number(operand)?,
        E::UnOp {
            op: UnOp::Not,
            operand,
        } => {
            return match operand.as_ref() {
                E::Nil | E::False => Some(E::True),
                E::True | E::Integer(_) | E::Float(_) | E::Str(_) => Some(E::False),
                _ => None,
            };
        }
        E::UnOp {
            op: UnOp::Len,
            operand,
        } => {
            let E::Str(s) = operand.as_ref() else {
                return None;
            };
            return Some(E::Integer(s.len() as i64));
        }
        E::BinOp { op, lhs, rhs } => {
            if let (B::Concat, E::Str(a), E::Str(b)) = (op, lhs.as_ref(), rhs.as_ref()) {
                return (a.len() + b.len() <= 65536)
                    .then(|| E::Str([a.as_slice(), b.as_slice()].concat()));
            }
            let (x, y) = (number(lhs)?, number(rhs)?);
            match op {
                B::Add => x + y,
                B::Sub => x - y,
                B::Mul => x * y,
                B::Div if y != 0.0 => x / y,
                B::IDiv if y != 0.0 => (x / y).floor(),
                B::Mod
                    if y != 0.0
                        && x.fract() == 0.0
                        && y.fract() == 0.0
                        && x.abs() < 1e12
                        && y.abs() < 1e12 =>
                {
                    x - (x / y).floor() * y
                }
                B::Pow if y == 2.0 => x * x,
                B::Lt => return Some(boolean(x < y)),
                B::Le => return Some(boolean(x <= y)),
                B::Gt => return Some(boolean(x > y)),
                B::Ge => return Some(boolean(x >= y)),
                B::Eq => return Some(boolean(x == y)),
                B::Ne => return Some(boolean(x != y)),
                _ => return None,
            }
        }
        _ => return None,
    };
    if !n.is_finite() || n.is_subnormal() {
        return None;
    }
    Some(
        if n.fract() == 0.0 && n.abs() < 1e15 && n.to_bits() != (-0.0f64).to_bits() {
            E::Integer(n as i64)
        } else {
            E::Float(n)
        },
    )
}

pub fn fold(e: &mut E) {
    if let Some(v) = calc(e) {
        *e = v;
    }
}

fn literal_type(e: &E) -> Option<&'static str> {
    match e {
        E::True | E::False => Some("boolean"),
        E::Str(_) => Some("string"),
        E::Integer(_) | E::Float(_) => Some("number"),
        E::Table(_) => Some("table"),
        E::UnOp { op: UnOp::Not, .. }
        | E::BinOp {
            op: B::Eq | B::Ne | B::Lt | B::Gt | B::Le | B::Ge,
            ..
        } => Some("boolean"),
        E::BinOp { op: B::Concat, .. } => Some("string"),
        _ => None,
    }
}

#[derive(Default)]
struct Evidence(BTreeMap<VarId, BTreeSet<&'static str>>);

impl Evidence {
    fn add(&mut self, n: &str, t: &'static str) {
        if let Some(v) = id(n) {
            self.0.entry(v).or_default().insert(t);
        }
    }
    fn expression(&mut self, e: &E) {
        match e {
            E::BinOp {
                op: B::Add | B::Sub | B::Mul | B::Div | B::Mod | B::Pow | B::IDiv,
                lhs,
                rhs,
            } => {
                for (a, b) in [(lhs, rhs), (rhs, lhs)] {
                    if let E::Name(n) = a.as_ref()
                        && number(b).is_some()
                    {
                        self.add(n, "number");
                    }
                }
            }
            E::Call { func, args } => {
                if let E::Index { table, key } = func.as_ref()
                    && let (E::Name(lib), E::Str(member), Some(E::Name(n))) =
                        (table.as_ref(), key.as_ref(), args.first())
                {
                    match (lib.as_str(), member.as_slice()) {
                        (
                            "math",
                            b"abs" | b"floor" | b"ceil" | b"sqrt" | b"sin" | b"cos" | b"round",
                        ) => self.add(n, "number"),
                        (
                            "string",
                            b"len" | b"upper" | b"lower" | b"sub" | b"byte" | b"find" | b"match",
                        ) => self.add(n, "string"),
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    fn scan(&mut self, block: &Block) {
        for s in block {
            if let S::Local { names, values } = s {
                for (n, e) in names.iter().zip(values) {
                    if let Some(t) = literal_type(e) {
                        self.add(n, t);
                    }
                }
            }
            astpass::for_each_child(s, &mut |b| self.scan(b));
        }
    }
}

pub fn infer(
    body: &mut Block,
    params: &[VarId],
    debug: &mut BTreeMap<VarId, String>,
    tags: &[u8],
) -> Vec<Option<String>> {
    let mut evidence = Evidence::default();
    evidence.scan(body);
    lua_ast::transform_block(body, &mut |e| evidence.expression(e));
    let mut types = BTreeMap::new();
    for (v, found) in evidence.0 {
        if found.len() != 1 {
            continue;
        }
        let t = *found.first().unwrap();
        let name = match t {
            "string" => "text",
            "boolean" => "flag",
            "number" => "numberValue",
            "table" => "items",
            _ => continue,
        };
        debug.entry(v).or_insert_with(|| name.to_owned());
        if t != "table" && !lua_ast::is_ever_assigned(body, &format!("@v{v}")) {
            types.insert(v, t.to_string());
        }
    }
    // Luau Bytecode.h: preserve optional primitive annotations when retained.
    // Object/class tags carry no usable source type name here.
    params
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let Some(&tag) = tags.get(i) else {
                return types.get(p).cloned();
            };
            let ty = match tag & 127 {
                0 => "nil",
                1 => "boolean",
                2 => "number",
                3 => "string",
                6 => "thread",
                9 => "buffer",
                15 => return types.get(p).cloned(),
                _ => return None,
            };
            Some(if tag & 128 != 0 && ty != "nil" {
                format!("{ty}?")
            } else {
                ty.to_string()
            })
        })
        .collect()
}

// An optimizer can erase the entire original callee. Only reconstruct a
// call if a unique local, non-capturing definition is still in scope.
struct Template {
    name: String,
    params: Vec<String>,
    expr: E,
}

fn shape(t: &E, params: &[String], used: &mut BTreeSet<String>) -> Option<usize> {
    match t {
        E::BinOp {
            op: B::Add | B::Sub | B::Mul | B::Div | B::Mod | B::IDiv | B::Pow,
            lhs,
            rhs,
        } => Some(1 + shape(lhs, params, used)? + shape(rhs, params, used)?),
        E::Name(n) if params.contains(n) => {
            used.insert(n.clone());
            Some(0)
        }
        _ if number(t).is_some() => Some(0),
        _ => None,
    }
}

fn matches_template(
    t: &E,
    e: &E,
    params: &[String],
    locals: &BTreeSet<String>,
    args: &mut [Option<E>],
) -> bool {
    match (t, e) {
        (E::Name(p), _) if number(e).is_some() || matches!(e,E::Name(n) if locals.contains(n)) => {
            let Some(i) = params.iter().position(|v| v == p) else {
                return false;
            };
            if let Some(prev) = &args[i] {
                return prev == e;
            }
            args[i] = Some(e.clone());
            true
        }
        (
            E::BinOp { op, lhs, rhs },
            E::BinOp {
                op: b,
                lhs: x,
                rhs: y,
            },
        ) => {
            op == b
                && matches_template(lhs, x, params, locals, args)
                && matches_template(rhs, y, params, locals, args)
        }
        _ => number(t).is_some() && t == e,
    }
}

fn substitute(e: &mut E, defs: &[Template], locals: &BTreeSet<String>) {
    if !matches!(e, E::BinOp { .. }) {
        return;
    }
    let mut found = None;
    for t in defs {
        let mut args = vec![None; t.params.len()];
        if matches_template(&t.expr, e, &t.params, locals, &mut args) {
            if found.is_some() {
                return;
            }
            let Some(args) = args.into_iter().collect::<Option<Vec<_>>>() else {
                return;
            };
            found = Some(E::Call {
                func: Box::new(E::Name(t.name.clone())),
                args,
            });
        }
    }
    if let Some(call) = found {
        *e = call;
    }
}

fn writes(block: &Block, out: &mut BTreeSet<String>) {
    for s in block {
        if let S::Assign { lhs, .. } = s {
            for e in lhs {
                if let E::Name(n) = e {
                    out.insert(n.clone());
                }
            }
        }
        astpass::for_each_child(s, &mut |b| writes(b, out));
    }
}

pub fn recover_calls(body: &mut Block, params: &[String]) {
    let mut written = BTreeSet::new();
    writes(body, &mut written);
    lua_ast::transform_block(body, &mut |e| {
        if let E::Function(f) = e {
            writes(&f.body, &mut written)
        }
    });
    let mut locals: BTreeSet<String> = params.iter().cloned().collect();
    let mut defs = Vec::<Template>::new();
    for s in body {
        let values: Option<&mut [E]> = match s {
            S::Local { values, .. } | S::Return(values) | S::Assign { rhs: values, .. } => {
                Some(values)
            }
            S::Call(e) => Some(std::slice::from_mut(e) as &mut [E]),
            _ => None,
        };
        if let Some(values) = values
            && !defs.is_empty()
        {
            for e in values {
                let mut nested = false;
                lua_ast::transform_expr(e, &mut |x| nested |= matches!(x, E::Function(_)));
                if !nested {
                    lua_ast::transform_expr(e, &mut |x| substitute(x, &defs, &locals));
                }
            }
        }
        if let S::Local { names, values } = s {
            for n in names.iter() {
                if !locals.insert(n.clone()) {
                    defs.clear();
                }
            }
            if let ([n], [E::Function(f)]) = (names.as_slice(), values.as_slice())
                && !written.contains(n)
                && !f.has_vararg
                && (1..=4).contains(&f.params.len())
                && let [S::Return(ret)] = f.body.as_slice()
                && let [expr] = ret.as_slice()
            {
                let mut used = BTreeSet::new();
                if let Some(2..=16) = shape(expr, &f.params, &mut used)
                    && used.len() == f.params.len()
                {
                    defs.push(Template {
                        name: n.clone(),
                        params: f.params.clone(),
                        expr: expr.clone(),
                    });
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn n(s: &str) -> E {
        E::Name(s.into())
    }
    fn assign(dst: &str, v: E) -> S {
        S::Assign {
            lhs: vec![n(dst)],
            rhs: vec![v],
        }
    }
    fn plus(a: E, b: E) -> E {
        E::BinOp {
            op: B::Add,
            lhs: Box::new(a),
            rhs: Box::new(b),
        }
    }

    #[test]
    fn fold_nested_literals_and_avoid_nonfinite() {
        let mut value = plus(plus(E::Integer(2), E::Integer(3)), E::Integer(4));
        lua_ast::transform_expr(&mut value, &mut fold);
        assert_eq!(value, E::Integer(9));
        let mut zero = E::BinOp {
            op: B::Div,
            lhs: Box::new(E::Integer(1)),
            rhs: Box::new(E::Integer(0)),
        };
        fold(&mut zero);
        assert!(matches!(zero, E::BinOp { .. }));
    }

    #[test]
    fn remove_only_redundant_local_copies() {
        let call = E::Call {
            func: Box::new(n("get")),
            args: vec![],
        };
        let mut body = vec![
            assign("@v1", n("@v1")),
            assign("@v1", n("@v2")),
            assign("@v1", n("@v2")),
            assign("global", n("global")),
            assign("@v2", call.clone()),
            assign("@v2", call),
        ];
        clean_copies(&mut body, &[false; 3]);
        assert_eq!(body.len(), 4);
        assert_eq!(body[1], assign("global", n("global")));
        assert_eq!(body[2], body[3]);
    }

    #[test]
    fn avoid_mutable_or_captured_aliases() {
        let alias = S::Local {
            names: vec!["@v1".into()],
            values: vec![n("@v0")],
        };
        let mut body = vec![alias.clone(), S::Return(vec![n("@v1")])];
        clean_copies(&mut body, &[true, false]);
        assert_eq!(body.len(), 2);
        clean_copies(&mut body, &[false, false]);
        assert_eq!(body, vec![S::Return(vec![n("@v0")])]);
        let mut changed = vec![
            alias,
            assign("@v0", E::Integer(1)),
            S::Return(vec![n("@v1")]),
        ];
        clean_copies(&mut changed, &[false, false]);
        assert_eq!(changed.len(), 3);
    }

    #[test]
    fn skip_ambiguous_or_reassigned_templates() {
        let expr = |param| plus(plus(n(param), E::Integer(1)), E::Integer(2));
        let def = |name: &str| S::Local {
            names: vec![name.to_owned()],
            values: vec![E::Function(Box::new(lua_ast::FuncBody {
                params: vec!["x".into()],
                param_types: vec![],
                has_vararg: false,
                vararg_name: None,
                debug_comment: None,
                body: vec![S::Return(vec![expr("x")])],
            }))],
        };
        for second in [def("other"), assign("first", n("g"))] {
            let mut body = vec![def("first"), second, S::Return(vec![expr("y")])];
            let expected = body.clone();
            recover_calls(&mut body, &["y".into()]);
            assert_eq!(body, expected);
        }
    }
}
