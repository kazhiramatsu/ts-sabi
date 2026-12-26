//! Closed views for stable, data-only object properties. Each variant
//! uses a Lean product with one component per nonconstant field. The
//! independent reader checks the full schema against the original source.
use super::{ident, required, Locals, Lower, NodeArena, NodeId, Result, Sort, K};
use std::collections::{BTreeMap, BTreeSet};
mod flow;
mod indexed;
mod mapped;
mod projection;
mod types;
pub(super) use projection::{projections, Conversion};

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Literal {
    Text(Vec<u16>),
    Bool(bool),
}

impl Literal {
    fn parse(a: &NodeArena, id: NodeId) -> Option<Self> {
        let node = a.node(id);
        match node.kind {
            K::StringLiteral => Some(Self::Text(
                a.text_js(node.as_string_literal()?.text).to_utf16(),
            )),
            K::TrueKeyword | K::FalseKeyword => Some(Self::Bool(node.kind == K::TrueKeyword)),
            _ => None,
        }
    }

    fn lean(&self) -> String {
        match self {
            Self::Text(units) => format!("{units:?}"),
            Self::Bool(b) => b.to_string(),
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
enum Field {
    Constant(Literal),
    Input(Sort),
}

impl Field {
    fn mask(&self) -> u8 {
        self.sort().mask().expect("scalar field")
    }

    fn result(&self, index: usize, declared: Sort) -> String {
        let value = match self {
            Self::Constant(lit) => lit.lean(),
            Self::Input(_) => format!("a{index}"),
        };
        if matches!(declared, Sort::Union(_)) {
            let tag = super::tags(self.mask()).next().expect("field tag");
            format!("(Value.{tag} {value})")
        } else {
            value
        }
    }

    fn sort(&self) -> Sort {
        match self {
            Field::Constant(Literal::Text(_)) => Sort::Text,
            Field::Constant(Literal::Bool(_)) => Sort::Bool,
            Field::Input(t) => *t,
        }
    }
}

type Row = BTreeMap<&'static str, Field>;

fn binders(row: &Row) -> String {
    row.values()
        .enumerate()
        .filter_map(|(j, field)| match field {
            Field::Input(sort) => Some(format!(" (a{j} : {})", sort.lean())),
            Field::Constant(_) => None,
        })
        .collect()
}

fn pattern(k: usize, row: &Row) -> String {
    let mut pattern = format!(".variant{k}");
    for (j, field) in row.values().enumerate() {
        if matches!(field, Field::Input(_)) {
            pattern.push_str(&format!(" a{j}"));
        }
    }
    pattern
}

#[derive(PartialEq, Eq)]
pub struct Record {
    rows: Vec<Row>,
    properties: BTreeMap<&'static str, Sort>,
    discriminant: Option<&'static str>,
}

impl Record {
    /// Whether each accessor is defined on every alternative of this view.
    pub fn total_fields(&self) -> impl Iterator<Item = bool> + '_ {
        self.properties
            .keys()
            .map(|name| self.rows.iter().all(|row| row.contains_key(name)))
    }

    /// A computed key ranges over the intersection of the row keys.
    /// The corresponding result carries all tags that those keys reach.
    pub fn index_mask(&self) -> Result<u8> {
        let mut mask = 0;
        for (&sort, present) in self.properties.values().zip(self.total_fields()) {
            if present {
                mask |= sort.mask()?;
            }
        }
        if mask == 0 {
            return Err("record has no common keys".into());
        }
        Ok(mask)
    }

    /// Supply reduction rules only for files using computed access. Each
    /// equation is independently checked against the schema by Lean.
    pub fn index_equations(&self, id: usize, text: &mut String) {
        let reader = format!("Source.Scalar.atKey layout{id} ");
        if !text.contains(&reader) {
            return;
        }
        for (k, row) in self.rows.iter().enumerate() {
            let pat = pattern(k, row);
            let args = binders(row);
            for (i, (&name, field)) in row.iter().enumerate() {
                let key = name.encode_utf16().collect::<Vec<_>>();
                let result = field.result(i, Sort::Union(field.mask()));
                text.push_str(&format!(
                    "@[local simp] theorem index_field{id}_{k}_{i}{args} :
    {reader}({pat} : Record{id}) {key:?} = Term.ret {result} := by rfl\n"
                ));
            }
        }
    }

    pub fn property(&self, name: &str) -> Result<(usize, Sort)> {
        self.properties
            .iter()
            .enumerate()
            .find_map(|(i, (&n, &s))| (name == n).then_some((i, s)))
            .ok_or_else(|| format!("unknown property {name}"))
    }

    // The schema and the reader are shared with the source interpreter.
    // The per-variant equations below separately certify each field lookup.
    pub fn declarations(&self, id: usize) -> String {
        let mut schema = String::new();
        for row in self.rows.iter().rev() {
            let fields = row
                .iter()
                .map(|(name, field)| {
                    let key = name.encode_utf16().collect::<Vec<_>>();
                    format!("({key:?}, {})", field.shape())
                })
                .collect::<Vec<_>>()
                .join(", ");
            schema = if schema.is_empty() {
                format!(".last [{fields}]")
            } else {
                format!(".more [{fields}] ({schema})")
            };
        }
        let mut text = format!(
            "def layout{id} : Source.Scalar.Schema := {schema}
theorem exclusive{id} : layout{id}.exclusive = true := by decide +kernel
abbrev Record{id} := layout{id}.Payload
theorem project_self{id} (x : Record{id}) : layout{id}.project layout{id} x = x :=
  layout{id}.project_self (by decide +kernel) exclusive{id} x
def Record{id}.Valid (x : Record{id}) : Prop := layout{id}.Valid x
@[local simp] theorem Record{id}.valid_ite (p : Prop) [Decidable p] (x y : Record{id}) :
    Record{id}.Valid (if p then x else y) ↔ (if p then Record{id}.Valid x else Record{id}.Valid y) :=
  by split <;> rfl
instance (x : Record{id}) : Decidable (Record{id}.Valid x) :=
  inferInstanceAs (Decidable (layout{id}.Valid x))\n"
        );
        let mut branches = String::new();
        let mut split =
            format!("theorem Record{id}.split {{motive : Record{id} → Prop}} (x : Record{id})");
        let mut patterns = Vec::new();
        for (k, row) in self.rows.iter().enumerate() {
            let pat = pattern(k, row);
            let args = binders(row);
            let mut payload = "()".to_owned();
            let mut checks = "True".to_owned();
            for (j, field) in row.values().enumerate().rev() {
                if let Field::Input(sort) = field {
                    payload = format!("(a{j}, {payload})");
                    if *sort == Sort::Number {
                        checks = format!("a{j}.Valid ∧ {checks}");
                    } else if *sort == Sort::Text {
                        checks = format!("JSText.Valid a{j} ∧ {checks}");
                    }
                }
            }
            if k + 1 < self.rows.len() {
                payload = format!("(Sum.inl {payload})");
            }
            for _ in 0..k {
                payload = format!("(Sum.inr {payload})");
            }
            text.push_str(&format!(
                "@[match_pattern] def Record{id}.variant{k}{args} : Record{id} := {payload}
@[local simp] theorem valid{id}_{k}{args} : Record{id}.Valid ({pat}) ↔ {checks} := by
  simp [Record{id}.Valid, Record{id}.variant{k}, layout{id}, Source.Scalar.Schema.Valid,
    Source.Scalar.Schema.view, Source.Scalar.Schema.inspect, Source.Scalar.Row.view]\n"
            ));
            let forall = if args.is_empty() {
                String::new()
            } else {
                format!("∀{args}, ")
            };
            split.push_str(&format!("\n    (case{k} : {forall}motive ({pat}))"));
            let values = pat.split_once(' ').map_or("", |(_, rest)| rest);
            branches.push_str(&format!("  | {pat} => exact case{k}"));
            if !values.is_empty() {
                branches.push(' ');
                branches.push_str(values);
            }
            branches.push('\n');
            patterns.push(pat);
        }
        text.push_str(&format!(
            "{split} : motive x := by\n  match x with\n{branches}"
        ));
        text.push_str(&format!(
            "@[local simp] def variant{id} : Record{id} → Nat\n"
        ));
        for (k, pat) in patterns.iter().enumerate() {
            text.push_str(&format!("  | {pat} => {k}\n"));
        }
        for (i, (&name, &sort)) in self.properties.iter().enumerate() {
            let key = name.encode_utf16().collect::<Vec<_>>();
            let project = match sort {
                Sort::Union(_) => "Term.ret".to_owned(),
                _ => format!("Term.as{sort:?}"),
            };
            let tags = super::tag_terms(sort.mask().expect("scalar property"));
            let (first, rest) = tags.split_once(", ").unwrap_or((&tags, ""));
            text.push_str(&format!(
                "theorem property_tags{id}_{i} (a : Atom) :
    a ∈ [{tags}] ↔ layout{id}.Reaches layout{id}.rows {key:?} a :=
  Source.Scalar.Schema.reaches_iff (d := ⟨{first}, [{rest}]⟩)
    (by decide +kernel) (fun _ h => h) (by decide +kernel) a
def read{id}_{i} : Record{id} → Term ({}) :=
  Source.Scalar.getField {project} layout{id} {key:?}
@[local simp] theorem read{id}_{i}_ite (p : Prop) [Decidable p] (x y : Record{id}) :
    read{id}_{i} (if p then x else y) = (if p then read{id}_{i} x else read{id}_{i} y) :=
  by split <;> rfl\n",
                sort.lean()
            ));
            for (k, (row, pat)) in self.rows.iter().zip(&patterns).enumerate() {
                let body = match row.iter().enumerate().find(|(_, (&n, _))| n == name) {
                    Some((j, (_, field))) => format!("Term.ret {}", field.result(j, sort)),
                    None => "Term.fail .projection".into(),
                };
                text.push_str(&format!(
                    "@[local simp] theorem field{id}_{i}_{k}{} :
    read{id}_{i} ({pat}) = {body} := by rfl\n",
                    binders(row)
                ));
            }
            let allowed: Vec<_> = self
                .rows
                .iter()
                .enumerate()
                .filter_map(|(k, row)| row.contains_key(name).then_some(k))
                .collect();
            text.push_str(&format!(
                "theorem readable{id}_{i} (x : Record{id}) :
  (read{id}_{i} x).eval.isSome = {allowed:?}.contains (variant{id} x) := by
  cases x using Record{id}.split <;> rfl\n"
            ));
        }
        if let Some(tag) = self.discriminant {
            let (index, sort) = self.property(tag).expect("known discriminant");
            for (k, row) in self.rows.iter().enumerate() {
                let literal = row[tag].result(0, sort);
                text.push_str(&format!(
                    "theorem discr{id}_{k} (x : Record{id}) :
  (read{id}_{index} x).eval = some {literal} ↔ variant{id} x = {k} := by
  cases x using Record{id}.split <;> simp <;> decide\n"
                ));
            }
        }
        text
    }

    pub fn samples(&self, id: usize) -> Vec<(String, String)> {
        self.samples_with_text(id, None)
    }

    /// A symbolic maximal string replaces every unconstrained string
    /// field in a single variant. Fixed discriminants stay unchanged.
    pub fn long_text(&self, id: usize, term: &str, display: &str) -> Option<(String, String)> {
        self.samples_with_text(id, Some((term, display)))
            .into_iter()
            .next()
    }

    fn samples_with_text(&self, id: usize, full: Option<(&str, &str)>) -> Vec<(String, String)> {
        let mut all = Vec::new();
        for (k, row) in self.rows.iter().enumerate() {
            if full.is_some() && !row.values().any(|f| matches!(f, Field::Input(Sort::Text))) {
                continue;
            }
            let inputs = row
                .values()
                .filter(|f| matches!(f, Field::Input(_)))
                .count();
            // Include records with unequal fields. A diagonal sample alone
            // can never exhibit a swapped-field bug.
            let count = match inputs {
                _ if full.is_some() => 1,
                0 => 1,
                1 => 4,
                n => 4 + 3 * n.min(8),
            };
            for sample in 0..count {
                let mut term = format!("(Record{id}.variant{k}");
                let mut fields = Vec::new();
                let mut field_index = 0;
                for (&name, field) in row {
                    let text = match field {
                        Field::Constant(Literal::Text(units)) => {
                            super::super::proof::display_text(units)
                        }
                        Field::Constant(Literal::Bool(b)) => b.to_string(),
                        Field::Input(sort) => {
                            let t = if sample < 4 {
                                sample
                            } else if (sample - 4) / 3 == field_index {
                                1 + (sample - 4) % 3
                            } else {
                                0
                            };
                            field_index += 1;
                            let (v, js) = match sort {
                                Sort::Big => {
                                    [("0", "0n"), ("1", "1n"), ("(-1)", "-1n"), ("2", "2n")][t]
                                }
                                Sort::Text => full.unwrap_or(
                                    [
                                        ("[]", "\"\""),
                                        ("[97]", "\"a\""),
                                        ("[98]", "\"b\""),
                                        ("[99]", "\"c\""),
                                    ][t],
                                ),
                                Sort::Bool => {
                                    if t % 2 == 0 {
                                        ("false", "false")
                                    } else {
                                        ("true", "true")
                                    }
                                }
                                Sort::Number => [
                                    ("JSNumber.nan", "NaN"),
                                    ("(JSNumber.ord 0)", "0"),
                                    ("(JSNumber.ord 4607182418800017408)", "1"),
                                    ("(JSNumber.ord (-4607182418800017408))", "-1"),
                                ][t],
                                _ => unreachable!(),
                            };
                            term.push(' ');
                            term.push_str(v);
                            js.to_owned()
                        }
                    };
                    fields.push(format!("{name}: {text}"));
                }
                term.push(')');
                all.push((term, format!("{{ {} }}", fields.join(", "))));
            }
            if full.is_some() {
                break;
            }
        }
        all
    }
}

fn initializers(a: &NodeArena, id: NodeId) -> Result<Vec<(&'static str, NodeId)>> {
    let object = required(a.node(id).as_object_literal_expression())?;
    let mut fields = Vec::new();
    let mut seen = BTreeSet::new();
    for &property in a.node_array(required(object.properties)?).nodes {
        let n = a.node(property);
        let (name, value) = if let Some(p) = n.as_property_assignment() {
            if p.modifiers.is_some() || p.question_token.is_some() || p.exclamation_token.is_some()
            {
                return Err("expected a plain property initializer".into());
            }
            (ident(a, p.name)?, required(p.initializer)?)
        } else if let Some(p) = n.as_shorthand_property_assignment() {
            if p.equals_token.is_some()
                || p.object_assignment_initializer.is_some()
                || p.modifiers.is_some()
                || p.question_token.is_some()
                || p.exclamation_token.is_some()
            {
                return Err("expected a shorthand identifier".into());
            }
            (ident(a, p.name)?, required(p.name)?)
        } else {
            return Err("expected data properties in the object literal".into());
        };
        if name == "__proto__" || !seen.insert(name) {
            return Err(format!("unsupported or duplicate object key {name}"));
        }
        fields.push((name, value));
    }
    Ok(fields)
}

impl Lower<'_> {
    // A declared target uniquely fixes the constructor. Do not infer a
    // wider object or ignore additional initializers, even unused ones.
    pub(super) fn targeted(
        &mut self,
        id: Option<NodeId>,
        env: &Locals,
        target: Sort,
    ) -> Result<String> {
        if matches!(target, Sort::Record(_) | Sort::Array(_)) {
            let id = required(id)?;
            let n = self.a.node(id);
            if let Some(paren) = n.as_parenthesized_expression() {
                return self.targeted(paren.expression, env, target);
            }
            if let Some(e) = n.as_conditional_expression() {
                let test = self.expr(e.condition, env)?.condition()?;
                let yes =
                    self.targeted(e.when_true, &self.refine(e.condition, env, true), target)?;
                let no =
                    self.targeted(e.when_false, &self.refine(e.condition, env, false), target)?;
                return Ok(format!("(Term.branch {test} {yes} {no})"));
            }
            match target {
                Sort::Record(record) if n.as_object_literal_expression().is_some() => {
                    return self.object(id, env, record);
                }
                Sort::Array(element) if n.as_array_literal_expression().is_some() => {
                    return Ok(self.array(id, env, Some(element))?.1);
                }
                _ => {}
            }
        }
        let term = self.expr(id, env)?;
        if let (Sort::Record(from), Sort::Record(to)) = (term.0, target) {
            if from != to {
                let active = ident(self.a, id)
                    .ok()
                    .and_then(|name| env.candidates.get(name))
                    .map(Vec::as_slice);
                let plan = self
                    .casts
                    .entry((from, to))
                    .or_insert_with(|| Conversion::new(&self.records[from], &self.records[to]));
                return plan.apply(from, to, &term.1, active);
            }
        }
        term.returned(target)
    }

    fn object(&mut self, id: NodeId, env: &Locals, record: usize) -> Result<String> {
        let fields = initializers(self.a, id)?
            .into_iter()
            .map(|(name, value)| {
                Ok((
                    name,
                    Literal::parse(self.a, value),
                    self.expr(Some(value), env)?,
                ))
            })
            .collect::<Result<Vec<_>>>()?;
        let mut matches = self.records[record]
            .rows
            .iter()
            .enumerate()
            .filter(|(_, row)| {
                row.len() == fields.len()
                    && fields
                        .iter()
                        .all(|(name, literal, term)| match row.get(name) {
                            Some(f @ Field::Input(_)) => {
                                term.0.mask().is_ok_and(|mask| mask & f.mask() != 0)
                            }
                            Some(Field::Constant(lit)) => literal.as_ref() == Some(lit),
                            None => false,
                        })
            });
        let (variant, row) = matches
            .next()
            .ok_or("object fields do not match a declared variant")?;
        if matches.next().is_some() {
            return Err("object initializer does not identify a unique variant".into());
        }
        let mut prefix = String::new();
        let mut bound = BTreeMap::new();
        // Evaluate in written order. Reorder only the already evaluated
        // payloads to match the canonical order of constructor parameters.
        for (name, _, value) in fields {
            if let Field::Input(sort) = row[name] {
                let term = value.returned(sort)?;
                let local = format!("field{}", bound.len());
                prefix.push_str(&format!("(Term.bind {term} (fun {local} => "));
                bound.insert(name, local);
            }
        }
        let args = bound.values().map(|v| format!(" {v}")).collect::<String>();
        Ok(format!(
            "{prefix}(Term.ret (Record{record}.variant{variant}{args})){}",
            "))".repeat(bound.len())
        ))
    }
}
