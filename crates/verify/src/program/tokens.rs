//! Keep occurrences in lexical order, even when values repeat or appear
//! only as tags in type annotations. Lean decodes the original tokens.
use super::{required, BTreeMap, BTreeSet, Lower, NodeArena, NodeId, Result, K};
use tsc_syntax::for_each_child;

pub(super) struct Occurrences<T> {
    pub values: Vec<T>,
    indices: BTreeMap<u32, usize>,
}

impl<T> From<BTreeMap<u32, T>> for Occurrences<T> {
    fn from(decoded: BTreeMap<u32, T>) -> Self {
        let indices = decoded
            .keys()
            .enumerate()
            .map(|(i, &end)| (end, i))
            .collect();
        Self {
            indices,
            values: decoded.into_values().collect(),
        }
    }
}

impl<T> Occurrences<T> {
    pub(super) fn at(&self, end: u32) -> Result<(usize, &T)> {
        let index = *required(self.indices.get(&end))?;
        Ok((index, &self.values[index]))
    }
}

pub(super) struct Tokens {
    pub quoted: Occurrences<Vec<u16>>,
    pub big: Occurrences<String>,
    pub numeric: Occurrences<(Vec<u8>, i64)>,
    pub equations: BTreeSet<String>,
    pub annotations: Vec<NodeId>,
}

// The tsc-rs scanner converts binary and octal bigint digits to decimal.
// Hexadecimal tokens retain their radix. Only sanitized numerals can be
// spliced into Lean. Their exact values are independently checked there.
pub(super) fn bigint(a: &NodeArena, id: NodeId) -> Result<String> {
    let literal = required(a.node(id).as_big_int_literal())?;
    let token = required(required(a.text_str(literal.text))?.strip_suffix('n'))?;
    if let Some(hex) = token
        .strip_prefix("0x")
        .or_else(|| token.strip_prefix("0X"))
    {
        if !hex.is_empty() && hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            let digits = hex.trim_start_matches('0');
            return Ok(match digits {
                "" => "0".to_owned(),
                "1" => "1".to_owned(),
                _ => format!("0x{digits}"),
            });
        }
    } else if !token.is_empty() && token.bytes().all(|b| b.is_ascii_digit()) {
        return Ok(token.to_owned());
    }
    Err("invalid bigint literal".into())
}

// The tag sees raw source units, including invalid escapes and line
// continuations. Normalize physical line endings before UTF-16 encoding.
fn raw_tokens(
    a: &NodeArena,
    id: NodeId,
    quoted: &mut BTreeMap<u32, Vec<u16>>,
    pending: &mut Vec<(NodeId, bool)>,
) -> Result<()> {
    let tag = required(a.node(id).as_tagged_template_expression())?;
    let access = a.node(required(tag.tag)?);
    let property = required(access.as_property_access_expression())?;
    if tag.type_arguments.is_some()
        || tag.question_dot_token.is_some()
        || property.question_dot_token.is_some()
        || super::ident(a, property.expression)? != "String"
        || super::ident(a, property.name)? != "raw"
    {
        return Err("expected a String.raw template".into());
    }
    let mut push = |piece: NodeId| -> Result<()> {
        let node = a.node(piece);
        let text = node
            .as_no_substitution_template_literal()
            .and_then(|p| p.raw_text)
            .or_else(|| node.as_template_head().and_then(|p| p.raw_text))
            .or_else(|| node.as_template_middle().and_then(|p| p.raw_text))
            .or_else(|| node.as_template_tail().and_then(|p| p.raw_text));
        let raw = required(a.text_str(required(text)?))?;
        let normalized = raw.replace("\r\n", "\n").replace('\r', "\n");
        if quoted
            .insert(node.end, normalized.encode_utf16().collect())
            .is_some()
        {
            return Err("duplicate raw template token".into());
        }
        Ok(())
    };
    let literal = required(tag.template)?;
    let Some(template) = a.node(literal).as_template_expression() else {
        return push(literal);
    };
    push(required(template.head)?)?;
    for &span in a.node_array(required(template.template_spans)?).nodes {
        let span = required(a.node(span).as_template_span())?;
        pending.push((required(span.expression)?, true));
        push(required(span.literal)?)?;
    }
    Ok(())
}

impl Tokens {
    pub fn collect(a: &NodeArena, statements: &[NodeId], source: &str) -> Result<Self> {
        let mut pending: Vec<_> = statements.iter().map(|&id| (id, false)).collect();
        let mut quoted = BTreeMap::new();
        let mut raw = false;
        let mut other_string = false;
        let mut big = BTreeMap::new();
        let mut numeric = BTreeMap::new();
        let mut annotations = Vec::new();
        let mut reductions = super::numeral::Reductions::default();
        while let Some((id, substitution)) = pending.pop() {
            let node = a.node(id);
            if node.kind == K::TaggedTemplateExpression {
                if substitution {
                    return Err("nested tagged templates are unsupported".into());
                }
                raw_tokens(a, id, &mut quoted, &mut pending)?;
                raw = true;
                continue;
            }
            other_string |= node
                .as_identifier()
                .is_some_and(|ident| ident.text() == "String");
            if substitution
                && matches!(
                    node.kind,
                    K::NoSubstitutionTemplateLiteral
                        | K::TemplateExpression
                        | K::ObjectLiteralExpression
                )
            {
                return Err(
                    "nested templates and object literals in substitutions are unsupported".into(),
                );
            }
            // Empty template parts are real occurrences. Keep the cooked
            // UTF-16 units in lexical order with any literals inside a hole.
            let text = node
                .as_string_literal()
                .map(|part| part.text)
                .or_else(|| {
                    node.as_no_substitution_template_literal()
                        .map(|part| part.text)
                })
                .or_else(|| node.as_template_head().map(|part| part.text))
                .or_else(|| node.as_template_middle().map(|part| part.text))
                .or_else(|| node.as_template_tail().map(|part| part.text));
            if let Some(text) = text {
                let units = a.text_js(text).to_utf16();
                if quoted.insert(node.end, units).is_some() {
                    return Err("duplicate string token".into());
                }
            } else if node.as_big_int_literal().is_some() {
                if big.insert(node.end, bigint(a, id)?).is_some() {
                    return Err("duplicate bigint token".into());
                }
            } else if node.as_numeric_literal().is_some() {
                let number = super::numeral::occurrence(a, id, source)?;
                reductions.number(id, number.1);
                if numeric.insert(node.end, number).is_some() {
                    return Err("duplicate number token".into());
                }
            } else {
                if matches!(
                    node.kind,
                    K::ParenthesizedExpression | K::PrefixUnaryExpression | K::BinaryExpression
                ) {
                    reductions.operator(id);
                }
                if let Some(ty) = node.as_variable_declaration().and_then(|decl| decl.r#type) {
                    annotations.push(ty);
                }
                for_each_child(a, node, |child| {
                    pending.push((child, substitution || node.kind == K::TemplateSpan));
                    false
                });
            }
        }
        if raw && other_string {
            return Err("String.raw requires an unshadowed String used only for tags".into());
        }
        Ok(Self {
            quoted: quoted.into(),
            big: big.into(),
            numeric: numeric.into(),
            equations: reductions.equations(a),
            annotations,
        })
    }
}

impl Lower<'_> {
    pub(super) fn quoted(&mut self, id: NodeId) -> Result<String> {
        let (index, units) = self.tokens.quoted.at(self.a.node(id).end)?;
        self.strings.insert(units.clone());
        Ok(format!(
            "(Source.literal source_strings {index} {units:?} (by decide +kernel))"
        ))
    }

    pub(super) fn big_literal(&mut self, id: NodeId) -> Result<String> {
        let (index, digits) = self.tokens.big.at(self.a.node(id).end)?;
        self.literals
            .entry(digits.clone())
            .or_default()
            .insert(self.declaration);
        Ok(format!(
            "(Source.bigLiteral source_integers {index} {digits} (by decide +kernel))"
        ))
    }
}
