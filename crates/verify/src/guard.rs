//! Translate a closed subset of predicate declarations into Lean constructors.
//! Only fixed strings below can contribute to a term. Names are display-only.
use tsc_syntax::{NodeArena, NodeArrayId, NodeId, SyntaxKind as K};

fn ty(arena: &NodeArena, id: NodeId) -> Option<String> {
    let n = arena.node(id);
    let atom = match n.kind {
        K::StringKeyword => "str",
        K::NumberKeyword => "num",
        K::BigIntKeyword => "big",
        K::BooleanKeyword => "bool",
        K::SymbolKeyword => "sym",
        K::UndefinedKeyword => "undef",
        K::LiteralType if arena.node(n.as_literal_type()?.literal?).kind == K::NullKeyword => {
            "null"
        }
        K::NeverKeyword => return Some(".never".into()),
        K::ParenthesizedType => return ty(arena, n.as_parenthesized_type()?.r#type?),
        K::UnionType | K::IntersectionType => {
            let (op, ids) = if let Some(u) = n.as_union_type() {
                ("union", u.types?)
            } else {
                ("inter", n.as_intersection_type()?.types?)
            };
            let mut terms = arena.node_array(ids).nodes.iter().map(|&id| ty(arena, id));
            let first = terms.next()??;
            return terms.try_fold(first, |l, r| Some(format!("(.{op} {l} {})", r?)));
        }
        _ => return None,
    };
    Some(format!("(.atom .{atom})"))
}

pub enum Test {
    TypeOf(&'static str),
    Null,
    Undefined,
    Nullish,
}

pub struct Comparison {
    pub operand: NodeId,
    pub equal: bool,
    pub test: Test,
}

fn strip(arena: &NodeArena, mut id: NodeId) -> Option<NodeId> {
    while let Some(paren) = arena.node(id).as_parenthesized_expression() {
        id = paren.expression?;
    }
    Some(id)
}

// Only reorder a literal or an unshadowed undefined. The other operand
// may itself be a partial expression and must be evaluated exactly once.
pub fn comparison(
    arena: &NodeArena,
    left: NodeId,
    op: K,
    right: NodeId,
    global_undefined: bool,
) -> Option<Comparison> {
    let (equal, strict) = match op {
        K::EqualsEqualsEqualsToken => (true, true),
        K::ExclamationEqualsEqualsToken => (false, true),
        K::EqualsEqualsToken => (true, false),
        K::ExclamationEqualsToken => (false, false),
        _ => return None,
    };
    let left = strip(arena, left)?;
    let right = strip(arena, right)?;
    for (expr, literal) in [(left, right), (right, left)] {
        if strict {
            if let (Some(unary), Some(tag)) = (
                arena.node(expr).as_type_of_expression(),
                tag(arena, literal),
            ) {
                return Some(Comparison {
                    operand: strip(arena, unary.expression?)?,
                    equal,
                    test: Test::TypeOf(tag),
                });
            }
        }
        let test = if arena.node(literal).kind == K::NullKeyword {
            Test::Null
        } else if global_undefined
            && arena
                .node(literal)
                .as_identifier()
                .is_some_and(|n| n.text() == "undefined")
        {
            Test::Undefined
        } else {
            continue;
        };
        return Some(Comparison {
            operand: expr,
            equal,
            test: if strict { test } else { Test::Nullish },
        });
    }
    None
}

fn expr(arena: &NodeArena, id: NodeId, param: &str, global_undefined: bool) -> Option<String> {
    let n = arena.node(id);
    match n.kind {
        K::TrueKeyword => return Some("(.lit true)".into()),
        K::FalseKeyword => return Some("(.lit false)".into()),
        K::ParenthesizedExpression => {
            return expr(
                arena,
                n.as_parenthesized_expression()?.expression?,
                param,
                global_undefined,
            )
        }
        K::PrefixUnaryExpression => {
            let e = n.as_prefix_unary_expression()?;
            if e.operator != K::ExclamationToken {
                return None;
            }
            return Some(format!(
                "(.neg {})",
                expr(arena, e.operand?, param, global_undefined)?
            ));
        }
        _ => {}
    }
    let e = n.as_binary_expression()?;
    let op = arena.node(e.operator_token?).kind;
    let (left, right) = (e.left?, e.right?);
    if matches!(op, K::AmpersandAmpersandToken | K::BarBarToken) {
        let ctor = if op == K::AmpersandAmpersandToken {
            "both"
        } else {
            "either"
        };
        return Some(format!(
            "(.{ctor} {} {})",
            expr(arena, left, param, global_undefined)?,
            expr(arena, right, param, global_undefined)?
        ));
    }
    let cmp = comparison(arena, left, op, right, global_undefined)?;
    if arena.node(cmp.operand).as_identifier()?.text() != param {
        return None;
    }
    let test = match cmp.test {
        Test::TypeOf(tag) => format!("(.test .{tag})"),
        Test::Null => "(.missing .null)".into(),
        Test::Undefined => "(.missing .undef)".into(),
        Test::Nullish => "(.missing .either)".into(),
    };
    Some(if cmp.equal {
        test
    } else {
        format!("(.neg {test})")
    })
}

fn tag(arena: &NodeArena, right: NodeId) -> Option<&'static str> {
    Some(
        match arena.text_str(arena.node(right).as_string_literal()?.text)? {
            "string" => "str",
            "number" => "num",
            "bigint" => "big",
            "boolean" => "bool",
            "symbol" => "sym",
            "object" => "obj",
            "undefined" => "undef",
            "function" => "fn",
            _ => return None,
        },
    )
}

pub fn predicate(
    arena: &NodeArena,
    params: NodeArrayId,
    result: NodeId,
    body: NodeId,
    global_undefined: bool,
) -> Option<String> {
    let &[p] = arena.node_array(params).nodes else {
        return None;
    };
    let p = arena.node(p).as_parameter()?;
    if p.question_token.is_some()
        || p.dot_dot_dot_token.is_some()
        || p.initializer.is_some()
        || p.modifiers.is_some()
    {
        return None;
    }
    let param = arena.node(p.name?).as_identifier()?.text();
    let global_undefined = global_undefined && param != "undefined";
    let pred = arena.node(result).as_type_predicate()?;
    if pred.asserts_modifier.is_some()
        || arena.node(pred.parameter_name?).as_identifier()?.text() != param
    {
        return None;
    }
    let body = if let Some(block) = arena.node(body).as_block() {
        let &[stmt] = arena.node_array(block.statements?).nodes else {
            return None;
        };
        arena.node(stmt).as_return_statement()?.expression?
    } else {
        body
    };
    Some(format!(
        "⟨{}, {}, {}⟩",
        ty(arena, p.r#type?)?,
        ty(arena, pred.r#type?)?,
        expr(arena, body, param, global_undefined)?
    ))
}
