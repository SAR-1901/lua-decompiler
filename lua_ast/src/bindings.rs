//! Recognize conditional bindings before printing, while scopes are intact.
use crate::{Block, Expr, Stat, UnOp, count_in_stat, count_name_uses, is_ever_assigned};

pub(crate) struct Binding<'a> {
    pub name: &'a str,
    pub value: &'a Expr,
    pub mutable: bool,
}

fn single(s: &Stat) -> Option<(&str, &Expr)> {
    let Stat::Local { names, values } = s else {
        return None;
    };
    let ([name], [value]) = (names.as_slice(), values.as_slice()) else {
        return None;
    };
    Some((name, value))
}

fn binding<'a>(name: &'a str, value: &'a Expr, body: &Block) -> Binding<'a> {
    // A nested function can write the captured variable after the test.
    let mut captured = false;
    for s in body {
        crate::transform_stat(&mut s.clone(), &mut |e| {
            if let Expr::Function(f) = e {
                captured |= count_name_uses(&f.body, name) != 0;
            }
        });
    }
    Binding {
        name,
        value,
        mutable: captured || is_ever_assigned(body, name),
    }
}

pub(crate) fn if_binding(stats: &[Stat]) -> Option<Binding<'_>> {
    let [init, test @ Stat::If { branches, .. }, rest @ ..] = stats else {
        return None;
    };
    let (name, value) = single(init)?;
    let (Expr::Name(check), body) = branches.first()? else {
        return None;
    };
    if name != check {
        return None;
    }
    // The declaration must not be needed in another branch or after the if.
    let mut all = 0;
    count_in_stat(test, name, &mut all);
    if all != 1 + count_name_uses(body, name) {
        return None;
    }
    for s in rest {
        let mut uses = 0;
        count_in_stat(s, name, &mut uses);
        if uses != 0 {
            return None;
        }
    }
    Some(binding(name, value, body))
}

// A hoisted initializer followed by 'while x' runs only once. Only fold
// loop-local initializers that are evaluated on every iteration.
pub(crate) fn while_binding<'a>(cond: &Expr, body: &'a Block) -> Option<Binding<'a>> {
    if !matches!(cond, Expr::True) {
        return None;
    }
    let [
        init,
        Stat::If {
            branches,
            else_body: None,
        },
        ..,
    ] = body.as_slice()
    else {
        return None;
    };
    let (name, value) = single(init)?;
    let [
        (
            Expr::UnOp {
                op: UnOp::Not,
                operand,
            },
            stop,
        ),
    ] = branches.as_slice()
    else {
        return None;
    };
    if !matches!(operand.as_ref(), Expr::Name(n) if n == name)
        || !matches!(stop.as_slice(), [Stat::Break])
    {
        return None;
    }
    Some(binding(name, value, body))
}

pub(crate) fn mentions(e: &Expr, name: &str) -> bool {
    let mut found = false;
    crate::transform_expr(&mut e.clone(), &mut |x| {
        found |= matches!(x,Expr::Name(n) if n == name);
    });
    found
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{FormatOptions, print_block_with};
    fn n(s: &str) -> Expr {
        Expr::Name(s.to_owned())
    }
    fn init() -> Stat {
        Stat::Local {
            names: vec!["v".into()],
            values: vec![n("input")],
        }
    }
    fn guard() -> Stat {
        Stat::If {
            branches: vec![(n("v"), vec![Stat::Return(vec![n("v")])])],
            else_body: None,
        }
    }
    fn show(b: Block) -> String {
        print_block_with(
            &b,
            0,
            &FormatOptions {
                scoped_condition_bindings: true,
                ..FormatOptions::default()
            },
        )
    }
    #[test]
    fn protect_scope_and_repeat_guard() {
        let b = vec![init(), guard()];
        assert!(show(b.clone()).starts_with("if const v = input then"));
        assert!(!show(vec![init(), guard(), Stat::Return(vec![n("v")])]).contains("if const"));
        assert!(
            !show(vec![Stat::Repeat {
                cond: n("v"),
                body: b.clone()
            }])
            .contains("if const")
        );
        assert!(
            show(vec![Stat::If {
                branches: vec![(n("other"), vec![])],
                else_body: Some(b)
            }])
            .contains("elseif const v = input then")
        );
    }
    #[test]
    fn bind_only_per_iteration_values() {
        let stop = Stat::If {
            branches: vec![(
                Expr::UnOp {
                    op: UnOp::Not,
                    operand: Box::new(n("v")),
                },
                vec![Stat::Break],
            )],
            else_body: None,
        };
        let change = Stat::Assign {
            lhs: vec![n("v")],
            rhs: vec![Expr::False],
        };
        assert!(
            show(vec![Stat::While {
                cond: Expr::True,
                body: vec![init(), stop, change]
            }])
            .contains("while local v = input do")
        );
        assert!(
            !show(vec![
                init(),
                Stat::While {
                    cond: n("v"),
                    body: vec![]
                }
            ])
            .contains("while const")
        );
    }
}
