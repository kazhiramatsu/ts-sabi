//! Propose a local name for each direct call through an imported namespace.
//! The unmodified files are still used for typechecking, emission, output
//! matching, and Lean's independent token-by-token origin check.
use super::{program, Import, NodeArena, NodeId, Result};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn resolve(
    arena: &NodeArena,
    statements: &[NodeId],
    body: &str,
    imports: &mut [Import],
) -> Result<Option<String>> {
    if imports.iter().all(|i| i.namespace.is_none()) {
        return Ok(None);
    }
    let [binding] = imports else {
        return Err("expected a single namespace import".into());
    };
    let base = binding.namespace.as_deref().ok_or("missing import name")?;
    let mut identifiers = BTreeMap::new();
    let mut accesses = Vec::new();
    let mut pending = statements.to_vec();
    while let Some(id) = pending.pop() {
        let node = arena.node(id);
        if let Some(word) = node.as_identifier() {
            identifiers
                .entry(word.text())
                .or_insert_with(BTreeSet::new)
                .insert(id);
        }
        if let Some(call) = node.as_call_expression() {
            let target = call
                .expression
                .and_then(|f| arena.node(f).as_property_access_expression());
            if let Some(path) =
                target.filter(|path| program::ident(arena, path.expression) == Ok(base))
            {
                if call.question_dot_token.is_some()
                    || path.question_dot_token.is_some()
                    || call.type_arguments.is_some()
                {
                    return Err("expected an unconditional namespace call".into());
                }
                let name = program::ident(arena, path.name)?;
                if name == base {
                    return Err("namespace and member names must differ".into());
                }
                accesses.push((
                    node.pos,
                    path.expression.ok_or("missing namespace")?,
                    path.name.ok_or("missing member name")?,
                    name,
                ));
            }
        }
        tsc_syntax::for_each_child(arena, node, |child| {
            pending.push(child);
            false
        });
    }

    // Reserve each imported member name throughout the body. This prevents
    // the proposed unqualified call from capturing a parameter or a local,
    // and disallows an existing bare reference to an imported name.
    let prefix = format!("{base}.");
    if accesses.is_empty() || body.matches(&prefix).count() != accesses.len() {
        return Err("expected direct, contiguous namespace calls".into());
    }
    accesses.sort_by_key(|access| access.0);
    let mut seen = BTreeSet::new();
    for (_, object_id, member_id, member) in accesses {
        if !identifiers
            .get_mut(base)
            .is_some_and(|ids| ids.remove(&object_id))
            || !identifiers
                .get_mut(member)
                .is_some_and(|ids| ids.remove(&member_id))
        {
            return Err("namespace use is not a direct call".into());
        }
        if seen.insert(member) {
            binding.names.push(member.to_owned());
        }
    }
    for name in std::iter::once(base).chain(seen) {
        if identifiers.get(name).is_some_and(|ids| !ids.is_empty()) {
            return Err(format!("ambiguous or detached namespace reference {name}").into());
        }
    }
    Ok(Some(body.replace(&prefix, "")))
}
