use crate::{Options, UpvalueDetail, ir::Cap};
use disassembler::Proto;

fn clean(s: &str) -> String {
    s.chars()
        .filter(|c| !c.is_control() && *c != ']')
        .take(160)
        .collect()
}

pub fn comment(p: &Proto, names: &[String], caps: &[Cap], opts: Options) -> Option<String> {
    if !opts.debug_info {
        return None;
    }
    let mut parts = Vec::new();
    if opts.include_function_name
        && let Some(name) = p.debug_name.as_deref()
    {
        let name = clean(name);
        if !name.is_empty() {
            parts.push(format!("Name: {name}"));
        }
    }
    if opts.include_source_line && p.linedefined != 0 {
        parts.push(format!("Line: {}", p.linedefined));
    }
    if opts.include_upvalues {
        let mut captures = Vec::new();
        for (i, fallback) in names.iter().enumerate() {
            if fallback == "_ENV" {
                continue;
            }
            let name = p
                .upvalue_names
                .get(i)
                .map(|s| clean(s))
                .filter(|s| !s.is_empty())
                .unwrap_or_else(|| clean(fallback));
            let kind = match caps.get(i) {
                Some(Cap::Val(_)) => Some("value"),
                Some(Cap::Reg(_)) => Some("ref"),
                Some(Cap::Up(_)) => Some("upvalue"),
                None => None,
            };
            captures.push(match (opts.upvalue_detail, kind) {
                (UpvalueDetail::Index, Some(k)) => format!("{name} ({k}, #{i})"),
                (UpvalueDetail::Index, None) => format!("{name} (#{i})"),
                (UpvalueDetail::Kind, Some(k)) => format!("{name} ({k})"),
                _ => name,
            });
        }
        if !captures.is_empty() {
            parts.push(format!("Upvalues: {}", captures.join(", ")));
        }
    }
    (!parts.is_empty()).then(|| parts.join(" | "))
}
