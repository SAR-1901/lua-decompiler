use crate::{Expr, Stat};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CommentLayout {
    Block,
    Inline,
}

#[derive(Clone, Copy, Debug)]
pub struct FormatOptions {
    pub indent_width: usize,
    pub column_limit: usize,
    pub group_related_statements: bool,
    pub parenthesize_conditions: bool,
    pub append_semicolons: bool,
    pub scoped_condition_bindings: bool,
    pub function_comment_layout: CommentLayout,
}

impl Default for FormatOptions {
    fn default() -> Self {
        Self {
            indent_width: 4,
            column_limit: 500,
            group_related_statements: true,
            parenthesize_conditions: false,
            append_semicolons: false,
            scoped_condition_bindings: false,
            function_comment_layout: CommentLayout::Block,
        }
    }
}

#[derive(PartialEq)]
enum Group {
    Binding,
    Call,
    Function,
    Control,
    Exit,
    Label,
}

fn group(s: &Stat) -> Group {
    match s {
        Stat::Local { values, .. } | Stat::Assign { rhs: values, .. }
            if matches!(values.as_slice(), [Expr::Function(_)]) =>
        {
            Group::Function
        }
        Stat::Local { .. } | Stat::Assign { .. } => Group::Binding,
        Stat::Call(_) => Group::Call,
        Stat::Return(_) | Stat::Break | Stat::Goto(_) => Group::Exit,
        Stat::Label(_) => Group::Label,
        _ => Group::Control,
    }
}

pub(crate) fn separate(prev: &Stat, next: &Stat) -> bool {
    let (a, b) = (group(prev), group(next));
    a != Group::Label && (a != b || matches!(a, Group::Function | Group::Control))
}
