//! Admit only closed literal expressions in the source-only inventory.
//! Lean rechecks the spelling, supported numbers, scopes and all uses.
use super::{program, NodeArena, NodeId, K};
use tsc_types::NodeFlags;

fn scalar(a: &NodeArena, id: NodeId) -> bool {
    let node = a.node(id);
    matches!(
        node.kind,
        K::NumericLiteral
            | K::BigIntLiteral
            | K::StringLiteral
            | K::NoSubstitutionTemplateLiteral
            | K::TrueKeyword
            | K::FalseKeyword
    ) || node.as_prefix_unary_expression().is_some_and(|p| {
        p.operator == K::MinusToken
            && p.operand
                .is_some_and(|x| matches!(a.node(x).kind, K::NumericLiteral | K::BigIntLiteral))
    })
}

pub(super) fn binding(a: &NodeArena, id: NodeId) -> Option<&'static str> {
    let stmt = a.node(id).as_variable_statement()?;
    let list = a.node(stmt.declaration_list?);
    if stmt.modifiers.is_some_and(
        |m| !matches!(a.node_array(m).nodes, [x] if a.node(*x).kind == K::ExportKeyword),
    ) || (list.flags & NodeFlags::BLOCK_SCOPED.bits()) != NodeFlags::CONST.bits()
    {
        return None;
    }
    let &[key] = a
        .node_array(list.as_variable_declaration_list()?.declarations?)
        .nodes
    else {
        return None;
    };
    let decl = a.node(key).as_variable_declaration()?;
    let cast = a.node(decl.initializer?).as_as_expression()?;
    let ty = a.node(cast.r#type?).as_type_reference()?;
    if decl.r#type.is_some()
        || decl.exclamation_token.is_some()
        || ty.type_arguments.is_some()
        || program::ident(a, ty.type_name).ok()? != "const"
    {
        return None;
    }
    let value = cast.expression?;
    let closed = if let Some(tuple) = a.node(value).as_array_literal_expression() {
        a.node_array(tuple.elements?)
            .nodes
            .iter()
            .all(|&x| a.node(x).kind == K::NullKeyword || scalar(a, x))
    } else {
        scalar(a, value)
    };
    if !closed {
        return None;
    }
    program::ident(a, decl.name).ok()
}

#[test]
fn alias_inventory_covers_const_assertion_fixtures() -> super::Result<()> {
    use super::Feature;
    for (id, expected) in [
        ("typeQuery", "check_value check_alias check_readonly check_length check_element check_slot check_empty check_local check_utility check_parameter check_result Tag"),
        ("typeQueryFault", "check_widening check_mutable check_slot check_length check_last check_element"),
    ] {
        let text = std::fs::read_to_string(crate::ROOT.join(format!("proofs/types/{id}.ts")))?;
        let (mode, names) = Feature::type_contract(&text)?;
        assert_eq!(mode, Feature::TypeLevel);
        assert_eq!(names, expected.split_whitespace().collect::<Vec<_>>());
    }
    Ok(())
}

#[test]
fn alias_inventory_separates_values_and_types() -> super::Result<()> {
    use super::Feature;
    let text = concat!(
        "export const check_value = [1, -2, 3n, false, null, 's',] as const; ",
        "type check_value = [typeof check_value[1], -2]; ",
        "const T = true as const; type T<A> = typeof T; type T_ensures<A extends 1> = true;"
    );
    let (mode, names) = Feature::type_contract(text)?;
    assert_eq!(mode, Feature::TypeLevel);
    assert_eq!(names, ["check_value", "T"]);
    let claim = "type check_x = [typeof x, 1];";
    for bad in [
        "const x = 1;",
        "let x = 1 as const;",
        "const x: number = 1 as const;",
        "const x = 1 as number;",
        "const x = 1 as const, y = 2 as const;",
        "const x = 1 as const; const x = 2 as const;",
        "const x = [x] as const;",
        "const x = [y] as const; const y = 1 as const;",
        "const x = [f()] as const;",
        "const x = [a.b] as const;",
        "const x = [1,,3] as const;",
        "const x = [1, ...a] as const;",
        "const x = 1\nas const;",
        "const x = 1/*\n*/as const;",
        "const x = 1 as const; x++;",
        "type x = 1;",
    ] {
        assert!(
            Feature::type_contract(&format!("{bad} {claim}")).is_err(),
            "{bad}"
        );
    }
    assert!(Feature::type_contract(&format!("{claim} const x = 1 as const;")).is_err());
    Ok(())
}
