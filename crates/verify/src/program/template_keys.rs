//! Type-level templates are finite Cartesian products. Preserve UTF-16
//! code units, including unpaired surrogates, while assembling each word.
use super::{generics::Bindings, required, Domains, NodeArena, NodeId, Result, Sort};
use std::collections::BTreeSet;

impl Domains {
    pub(super) fn template_keys(
        &mut self,
        a: &NodeArena,
        id: NodeId,
        slots: &Bindings,
    ) -> Result<Sort> {
        let template = required(a.node(id).as_template_literal_type())?;
        let head = required(a.node(required(template.head)?).as_template_head())?;
        let mut words = vec![a.text_js(head.text).to_utf16()];
        for &id in a.node_array(required(template.template_spans)?).nodes {
            let span = required(a.node(id).as_template_literal_type_span())?;
            let Sort::Labels(index) = self.resolve_with(a, required(span.r#type)?, slots)? else {
                return Err("expected a finite string domain in a template type".into());
            };
            let choices = &self.labels[index];
            let total = words.len().saturating_mul(choices.len());
            if total > 128 {
                return Err("too many combinations in a template type".into());
            }
            let tail = a.node(required(span.literal)?);
            let suffix = a
                .text_js(required(
                    tail.as_template_middle()
                        .map(|t| t.text)
                        .or_else(|| tail.as_template_tail().map(|t| t.text)),
                )?)
                .to_utf16();
            let mut next = Vec::with_capacity(total);
            for start in &words {
                for word in choices {
                    let mut result = Vec::with_capacity(start.len() + word.len() + suffix.len());
                    result.extend_from_slice(start);
                    result.extend_from_slice(word);
                    result.extend_from_slice(&suffix);
                    next.push(result);
                }
            }
            words = next;
        }
        self.label_sort(BTreeSet::from_iter(words))
    }
}
