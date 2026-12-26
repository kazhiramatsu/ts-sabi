//! Resolve finite required mapped properties and utility types to
//! ordinary closed views. Keep the key binder local to the RHS.
use super::{ident, required, Field, NodeArena, NodeId, Record, Result, Row, Sort, K};
use crate::program::{generics::Bindings, Domains};

impl Domains {
    fn mapped_fields(&mut self, keys: Sort, field: impl Fn(&str) -> Result<Field>) -> Result<Sort> {
        let Sort::Labels(id) = keys else {
            return Err("expected a finite union of property names".into());
        };
        let mut row = Row::new();
        for key in &self.labels[id] {
            let text = String::from_utf16(key).map_err(|_| "invalid mapped property")?;
            let escaped = tsc_types::EscapedName::escape(text.as_str().into());
            let name = tsc_syntax::unescape_leading_underscores(escaped.identifier_text());
            row.insert(name, field(name)?);
        }
        Ok(self.record_sort(Record::from_rows(vec![row])?))
    }

    fn uniform(&mut self, keys: Sort, field: Sort) -> Result<Sort> {
        if !matches!(field, Sort::Big | Sort::Number | Sort::Bool | Sort::Text) {
            return Err("expected a primitive mapped value".into());
        }
        self.mapped_fields(keys, |_| Ok(Field::Input(field)))
    }

    fn project_keys(&mut self, source: Sort, keys: Sort, omit: bool) -> Result<Sort> {
        let (Sort::Record(record), Sort::Labels(id)) = (source, keys) else {
            return Err("expected a record and a finite union of names".into());
        };
        let [row] = self.records[record].rows.as_slice() else {
            return Err("expected one record variant for a mapped projection".into());
        };
        if omit {
            let mut selected = row.clone();
            for key in &self.labels[id] {
                let name = String::from_utf16(key).map_err(|_| "invalid excluded property")?;
                selected.remove(name.as_str());
            }
            if selected.is_empty() {
                return Err("empty mapped record".into());
            }
            return Ok(self.record_sort(Record::from_rows(vec![selected])?));
        }
        let row = row.clone();
        self.mapped_fields(keys, |name| {
            row.get(name)
                .cloned()
                .ok_or_else(|| format!("missing projected field {name}"))
        })
    }

    pub(in crate::program) fn utility(
        &mut self,
        a: &NodeArena,
        name: &str,
        args: &[NodeId],
    ) -> Result<Sort> {
        match (name, args) {
            ("Required" | "Readonly", &[object]) => {
                let sort = self.resolve(a, object)?;
                if !matches!(sort, Sort::Record(_)) {
                    return Err(format!("{name} requires a record with required fields"));
                }
                Ok(sort)
            }
            ("Record" | "Pick" | "Omit", &[x, y]) => {
                let first = self.resolve(a, x)?;
                let second = self.resolve(a, y)?;
                if name == "Record" {
                    self.uniform(first, second)
                } else {
                    self.project_keys(first, second, name == "Omit")
                }
            }
            _ => Err(format!("invalid {name} type arguments")),
        }
    }

    pub(in crate::program) fn mapped(
        &mut self,
        a: &NodeArena,
        id: NodeId,
        slots: &Bindings,
    ) -> Result<Sort> {
        let m = required(a.node(id).as_mapped_type())?;
        if m.name_type.is_some()
            || m.question_token.is_some()
            || m.readonly_token
                .is_some_and(|tok| a.node(tok).kind != K::ReadonlyKeyword)
            || m.members
                .is_some_and(|members| !a.node_array(members).nodes.is_empty())
        {
            return Err("expected required mapped properties without renaming".into());
        }
        let p = required(a.node(required(m.type_parameter)?).as_type_parameter())?;
        let binder = ident(a, p.name)?;
        let keys = self.resolve_with(a, required(p.constraint)?, slots)?;
        let value = required(m.r#type)?;
        if let Some(access) = a.node(value).as_indexed_access_type() {
            let object = required(access.object_type)?;
            let tag = required(a.node(object).as_type_reference())?;
            let index = required(a.node(required(access.index_type)?).as_type_reference())?;
            if tag.type_arguments.is_some()
                || index.type_arguments.is_some()
                || ident(a, tag.type_name)? == binder
                || ident(a, index.type_name)? != binder
            {
                return Err("expected a direct projection by the current key".into());
            }
            let source = self.resolve_with(a, object, slots)?;
            return self.project_keys(source, keys, false);
        }
        if a.node(value)
            .as_type_reference()
            .is_some_and(|r| ident(a, r.type_name) == Ok(binder))
        {
            return Err("the mapped key cannot be treated as an outer type".into());
        }
        let field = self.resolve_with(a, value, slots)?;
        self.uniform(keys, field)
    }
}
