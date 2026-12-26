//! Normalize finite record unions and intersections in written order.
//! Lean reconstructs the same products from the original source tokens.
use super::{ident, required, Field, Literal, NodeArena, NodeId, Record, Result, Row, Sort, K};
use crate::program::{
    generics::{self, Bindings},
    Domains,
};
use std::collections::{BTreeMap, BTreeSet};
use tsc_syntax::NodeArrayId;

impl Field {
    fn overlaps(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Constant(x), Self::Constant(y)) => x == y,
            _ => self.sort() == other.sort(),
        }
    }
}

fn combine(left: &Row, right: &Row) -> Option<Row> {
    let mut result = left.clone();
    for (&key, field) in right {
        if let Some(previous) = result.get(key) {
            if !previous.overlaps(field) {
                return None;
            }
            if matches!(previous, Field::Constant(_)) {
                continue;
            }
        }
        result.insert(key, field.clone());
    }
    Some(result)
}

fn rows(
    a: &NodeArena,
    id: NodeId,
    domains: &Domains,
    slots: &Bindings,
) -> Result<Option<Vec<Row>>> {
    let n = a.node(id);
    if let Some(paren) = n.as_parenthesized_type() {
        return rows(a, required(paren.r#type)?, domains, slots);
    }
    if let Some(reference) = n.as_type_reference() {
        if generics::lookup(a, id, slots)?.is_some() {
            return Ok(None);
        }
        return Ok(match domains.aliases.get(ident(a, reference.type_name)?) {
            Some(&Sort::Record(index)) => Some(domains.records[index].rows.clone()),
            _ => None,
        });
    }
    if let Some(literal) = n.as_type_literal() {
        return Ok(Some(vec![row(a, required(literal.members)?, slots)?]));
    }
    if let Some(interface) = n.as_interface_declaration() {
        let mut inherited = Row::new();
        if let Some(clauses) = interface.heritage_clauses {
            for &clause in a.node_array(clauses).nodes {
                let heritage = required(a.node(clause).as_heritage_clause())?;
                if heritage.token != K::ExtendsKeyword {
                    return Err("expected interface extends clause".into());
                }
                for &parent in a.node_array(required(heritage.types)?).nodes {
                    let base = required(a.node(parent).as_expression_with_type_arguments())?;
                    let name = ident(a, base.expression)?;
                    if base.type_arguments.is_some() || slots.contains_key(name) {
                        return Err("generic interface parent is unsupported".into());
                    }
                    let Some(&Sort::Record(i)) = domains.aliases.get(name) else {
                        return Err(format!("{name}: expected an earlier record declaration"));
                    };
                    let [fields] = domains.records[i].rows.as_slice() else {
                        return Err(format!("{name}: interface base must be a single record"));
                    };
                    inherited =
                        combine(&inherited, fields).ok_or("conflicting inherited properties")?;
                }
            }
        }
        let members = required(interface.members)?;
        if !inherited.is_empty() && a.node_array(members).nodes.is_empty() {
            return Ok(Some(vec![inherited]));
        }
        let combined = combine(&inherited, &row(a, members, slots)?)
            .ok_or("incompatible interface property")?;
        return Ok(Some(vec![combined]));
    }
    let (parts, intersection) = if let Some(u) = n.as_union_type() {
        (required(u.types)?, false)
    } else if let Some(i) = n.as_intersection_type() {
        (required(i.types)?, true)
    } else {
        return Ok(None);
    };
    let Some((&first, rest)) = a.node_array(parts).nodes.split_first() else {
        return Err("empty record type".into());
    };
    let Some(mut result) = rows(a, first, domains, slots)? else {
        return Ok(None);
    };
    for &part in rest {
        let Some(next) = rows(a, part, domains, slots)? else {
            return Ok(None);
        };
        if intersection {
            result = result
                .iter()
                .flat_map(|left| next.iter().filter_map(move |right| combine(left, right)))
                .collect();
        } else {
            result.extend(next);
        }
    }
    Ok(Some(result))
}

fn row(a: &NodeArena, members: NodeArrayId, slots: &Bindings) -> Result<Row> {
    let mut result = Row::new();
    for &member in a.node_array(members).nodes {
        let field = a
            .node(member)
            .as_property_signature()
            .ok_or("expected a data property")?;
        let name = ident(a, field.name)?;
        if field.initializer.is_some()
            || field.question_token.is_some()
            || field.modifiers.is_some_and(|mods| {
                a.node_array(mods)
                    .nodes
                    .iter()
                    .any(|&m| a.node(m).kind != K::ReadonlyKeyword)
            })
        {
            return Err(format!("{name}: expected a required property"));
        }
        let ty = required(field.r#type)?;
        let data = if let Some(lit) = a.node(ty).as_literal_type() {
            Field::Constant(required(Literal::parse(a, required(lit.literal)?))?)
        } else {
            let sort = match generics::lookup(a, ty, slots)? {
                Some(sort) => sort,
                None => Sort::parse(a, ty)?,
            };
            if !matches!(sort, Sort::Text | Sort::Number | Sort::Big | Sort::Bool) {
                return Err(format!("{name}: unsupported field type"));
            }
            Field::Input(sort)
        };
        if result.insert(name, data).is_some() {
            return Err(format!("duplicate field {name}"));
        }
    }
    if result.is_empty() {
        return Err("empty object type admits non-object values".into());
    }
    Ok(result)
}

impl Record {
    pub(in crate::program) fn parse(
        a: &NodeArena,
        id: NodeId,
        domains: &Domains,
        slots: &Bindings,
    ) -> Result<Option<Self>> {
        if a.node(id).as_type_reference().is_some() {
            return Ok(None);
        }
        let Some(rows) = rows(a, id, domains, slots)? else {
            return Ok(None);
        };
        Self::from_rows(rows).map(Some)
    }

    pub(super) fn from_rows(rows: Vec<Row>) -> Result<Self> {
        if rows.is_empty() {
            return Err("record intersection has no inhabitants".into());
        }
        let mut properties = BTreeMap::new();
        for row in &rows {
            for (&name, field) in row {
                let sort = field.sort();
                let entry = properties.entry(name).or_insert(sort);
                if *entry != sort {
                    *entry = Sort::Union(entry.mask()? | field.mask());
                }
            }
        }
        let discriminant = properties.keys().copied().find(|name| {
            let tags: BTreeSet<_> = rows
                .iter()
                .filter_map(|r| match r.get(name) {
                    Some(Field::Constant(tag)) => Some(tag),
                    _ => None,
                })
                .collect();
            tags.len() == rows.len()
        });
        // A single tag is sufficient but not necessary. Different
        // pairs of variants may be separated by different properties.
        if discriminant.is_none() {
            for (i, row) in rows.iter().enumerate() {
                for other in &rows[..i] {
                    if row
                        .iter()
                        .all(|(key, left)| other.get(key).is_none_or(|right| left.overlaps(right)))
                    {
                        return Err(format!("object variant {i} overlaps an earlier variant"));
                    }
                }
            }
        }
        Ok(Self {
            rows,
            properties,
            discriminant,
        })
    }
}
