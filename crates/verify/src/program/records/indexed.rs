//! Resolve only keys guaranteed by every variant. Field values retain
//! the exact string discriminants or the union of their primitive tags.
use super::{Field, Literal, Result, Sort};
use crate::program::Domains;
use std::collections::BTreeSet;

impl Domains {
    pub(in crate::program) fn keys_of(&mut self, object: Sort) -> Result<Sort> {
        let Sort::Record(index) = object else {
            return Err("expected a record after keyof".into());
        };
        let record = &self.records[index];
        let keys = record
            .properties
            .keys()
            .filter(|key| record.rows.iter().all(|r| r.contains_key(**key)))
            .map(|key| key.encode_utf16().collect())
            .collect();
        self.label_sort(keys)
    }

    pub(in crate::program) fn indexed(&mut self, object: Sort, index: Sort) -> Result<Sort> {
        if let (Sort::Array(element), Sort::Number) = (object, index) {
            return Ok(element.sort());
        }
        let (Sort::Record(schema), Sort::Labels(domain)) = (object, index) else {
            return Err("expected record keys or a numeric array index type".into());
        };
        let mut labels = BTreeSet::new();
        let mut mask = 0;
        for key in &self.labels[domain] {
            let name = String::from_utf16(key).map_err(|_| "invalid record field name")?;
            for row in &self.records[schema].rows {
                match row
                    .get(name.as_str())
                    .ok_or_else(|| format!("missing common field {name}"))?
                {
                    Field::Constant(Literal::Text(text)) => {
                        labels.insert(text.clone());
                    }
                    Field::Input(ty) => mask |= ty.mask()?,
                    Field::Constant(Literal::Bool(_)) => {
                        return Err("boolean literal index results are unsupported".into())
                    }
                }
            }
        }
        if !labels.is_empty() {
            if mask != 0 {
                return Err("mixed primitive and literal index results are unsupported".into());
            }
            return self.label_sort(labels);
        }
        match mask {
            0 => Err("empty indexed access type".into()),
            1 => Ok(Sort::Text),
            2 => Ok(Sort::Number),
            4 => Ok(Sort::Big),
            8 => Ok(Sort::Bool),
            other => Ok(Sort::Union(other)),
        }
    }
}
