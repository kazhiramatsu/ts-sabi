//! Optional stronger goal. A postcondition must distinguish its intended
//! result from every other value of the declared type. The base verdict
//! and any evidence of an ambiguous specification remain separate.
use super::{direct, refutation::concrete, specification, Obligation, Program, Result, Sort};
use std::fmt::Write;

pub(super) fn ambiguity(
    code: &mut String,
    program: &Program,
    i: usize,
    keys: &str,
) -> Result<String> {
    if super::capacity::post_key(keys) {
        return super::capacity::post(code, program, i, keys, super::Goal::Unique);
    }
    let Obligation::Function {
        implementation,
        contract,
        params,
        result,
    } = &program.claims[i].1
    else {
        return Err("a predicate has a fixed Boolean result".into());
    };
    let raw = keys.split_whitespace().collect::<Vec<_>>();
    let [inputs @ .., a, b] = raw.as_slice() else {
        return Err("expected two alternative results".into());
    };
    if inputs.len() != params.len() {
        return Err("invalid input count in specification witness".into());
    }
    let mut arguments = String::new();
    let mut display = Vec::new();
    let mut data = Vec::new();
    for (&sort, key) in params.iter().zip(inputs) {
        let (v, js) = concrete(program, sort, key)?;
        write!(arguments, " {v}")?;
        data.push(format!("{} {v}", direct::box_value(sort)));
        display.push(js);
    }
    let data = data.join(", ");
    let (x, first) = concrete(program, *result, a)?;
    let (y, second) = concrete(program, *result, b)?;
    let boxed = direct::box_value(*result);
    let valid = format!(
        "{} _{} .nil",
        direct::constructor(*result),
        direct::concrete_domain(*result)
    );
    let domain = direct::concrete_inputs(params);
    writeln!(code,"theorem ambiguous{i} : Source.Scalar.Ambiguous sourceText declarations {implementation} {contract}
    [{data}] ({boxed} {x}) ({boxed} {y}) := by
  refine ⟨_, _, signature{i}.1, signature{i}.2, {domain}, {valid}, {valid}, ?_, ?_, ?_⟩")?;
    for v in [&x, &y] {
        writeln!(
            code,
            "  · apply (Source.Scalar.allows_iff (args := [{data}]) (x := {boxed} {v})
      (interpret{contract}{arguments} {v})).mpr
    decide +kernel"
        )?;
    }
    writeln!(code, "  · intro eq; cases eq")?;
    Ok(format!(
        "ambiguous specification ({}) accepts both {first} and {second}",
        display.join(", ")
    ))
}

pub(super) fn prove(code: &mut String, p: &Program, i: usize) -> Result<()> {
    let Obligation::Function {
        implementation,
        contract,
        params,
        result,
    } = &p.claims[i].1
    else {
        writeln!(
            code,
            "theorem unique{i} : spec{i} := bridge{i}.mp checked{i}"
        )?;
        return Ok(());
    };
    let mut args = String::new();
    let mut data = Vec::new();
    let mut binders = String::new();
    let mut split = String::new();
    for (name, sort) in params
        .iter()
        .enumerate()
        .map(|(j, t)| (format!("x{j}"), *t))
        .chain([("a".to_owned(), *result), ("b".to_owned(), *result)])
    {
        if name.starts_with('x') {
            write!(args, " {name}")?;
            data.push(format!("{} {name}", direct::box_value(sort)));
        }
        specification::bind(&mut binders, &mut split, p, &name, sort)?;
        if matches!(sort, Sort::Bool) && matches!(name.as_str(), "a" | "b") {
            writeln!(split, "  all_goals cases {name}")?;
        }
    }
    let inputs = data.join(", ");
    // The quotient and remainder may be specified by reconstruction,
    // bounds and sign alone. Nonlinear multiplication then needs a
    // divisibility argument, independent of the names of either field.
    let mut arithmetic = String::new();
    if matches!(result, Sort::Record(_) | Sort::Big) {
        let big = params
            .iter()
            .enumerate()
            .filter_map(|(j, t)| (*t == Sort::Big).then_some(j))
            .collect::<Vec<_>>();
        if let [j, k] = big.as_slice() {
            for (a, b) in [(j, k), (k, j)] {
                if *result == Sort::Big {
                    write!(arithmetic, " | (apply BigDivision.same_quotient x{a} x{b} <;> grind [BigDivision.QuotientLaw])")?;
                } else {
                    write!(
                        arithmetic,
                        " | (apply BigDivision.same_result x{a} x{b} <;> grind)"
                    )?;
                }
            }
        }
    }
    // Reconstruction can also constrain a single unknown, e.g. q * y + r = x.
    // Cancel only after proving the multiplier nonzero on that branch.
    if *result == Sort::Big {
        for (j, _) in params.iter().enumerate().filter(|(_, t)| **t == Sort::Big) {
            write!(arithmetic, " | (by_cases nz : x{j} = 0 <;> first | (apply (Int.mul_eq_mul_right_iff nz).mp <;> grind) | grind)")?;
        }
    }
    let mut attributes = if *result == Sort::Bool && super::uses(p, *contract, "Term.everyIndexed")
    {
        " Outcome.all_positions"
    } else {
        ""
    };
    let simplify = if p.folds.contains_key(contract) {
        format!("simp [f{contract}] at left right")
    } else if (*result == Sort::Big && params.iter().all(|t| *t == Sort::Big))
        || (matches!(result, Sort::Record(_)) && params.iter().any(|s| matches!(s, Sort::Array(_))))
    {
        "simp (config := {maxSteps := 40000}) at left right".to_string()
    } else {
        if *result == Sort::Number {
            // Object.is often solves the goal without a case split. For
            // strict equality, infinities and NaN expose the valid ranks.
            attributes = " JSNum.Valid Rounding.infinity";
            split.push_str("  all_goals try (simp_all (config := {contextual := true}) <;> grind)\n  all_goals cases a <;> cases b\n");
        }
        "simp_all (config := {contextual := true})".to_string()
    };
    let array = if let Sort::Array(item) = result {
        let ext = match item {
            crate::program::Element::Record(id) => format!("apply same_record{id} <;> "),
            _ => String::new(),
        };
        format!(
            "  all_goals try
    simp at left right
    apply Outcome.checked_ext
    · grind
    · intro i hi
      {ext}grind\n"
        )
    } else {
        String::new()
    };
    let boxed = direct::box_value(*result);
    writeln!(code,"section
attribute [local simp] JSNumber.same{attributes}
theorem unique{i} : Source.Scalar.SingleValued sourceText declarations {implementation} {contract} := by
  apply Source.Scalar.single_valued signature{i}.1
  intro{binders}
  apply Source.Scalar.compared (args := [{inputs}]) {boxed} (src{contract}{args})
    (fun v => interpret{contract}{args} v) a b
  intro left right
{split}{array}  all_goals {simplify} <;>
    (first | grind{arithmetic} | (repeat' (split <;> simp_all)) <;> grind)
end")?;
    Ok(())
}

pub(super) fn consequences(code: &mut String, audits: &mut Vec<String>) {
    code.push_str("theorem source_exact {i j : Nat} (pair : Coverage.Task.pair i j ∈ Source.tasks declarations) :
    Source.Scalar.ExactResult sourceText declarations i j :=
  source_unique.exact_result canonical pair
theorem source_post_iff {input output : Source.Scalar.Kind} {steps : List Source.Stage}
    {x y : Source.Scalar.Datum} (chain : Source.Pipeline sourceText declarations input steps output)
    (valid : Source.Scalar.Inputs [input] [x]) :
    Source.Pipeline.Post sourceText declarations steps x y ↔
      Source.Pipeline.run sourceText declarations steps x = some (.ok y) :=
  Source.Pipeline.post_iff_run source_unique canonical chain valid
theorem source_trace {input output : Source.Scalar.Kind} {steps : List Source.Stage}
    {x : Source.Scalar.Datum} (chain : Source.Pipeline sourceText declarations input steps output)
    (valid : Source.Scalar.Inputs [input] [x]) :
    ∃ vs y, vs.length = steps.length ∧ Source.Scalar.Inputs [output] [y] ∧
      Source.Pipeline.run sourceText declarations steps x = some (.ok y) ∧
      Source.Pipeline.collect sourceText declarations steps x = some (vs, y) ∧
      ∀ ws z, Source.Pipeline.Trace sourceText declarations steps x ws z ↔ vs = ws ∧ y = z :=
  Source.Pipeline.exact_trace source_unique canonical chain valid
theorem source_client_exact {output : Source.Scalar.Kind} {c : Source.Client}
    {events : Source.Client.History} {result : Source.Scalar.Datum}
    (typed : Source.Client.Typed programVersion output c) :
    Source.Client.Trace programVersion c events result ↔
      Source.Client.run programVersion c = some (events, result) :=
  typed.exact source_unique canonical
theorem source_property_iff {output : Source.Scalar.Kind} {c : Source.Client} {goal : Source.Client.Property}
    (typed : Source.Client.Typed programVersion output c) :
    Source.Client.Ensures programVersion output c goal ↔
      ∃ events result, Source.Client.run programVersion c = some (events, result) ∧ goal events result :=
  typed.ensures_exact source_unique canonical\n");
    audits.extend(
        [
            "source_exact",
            "source_post_iff",
            "source_trace",
            "source_client_exact",
            "source_property_iff",
        ]
        .map(str::to_owned),
    );
}
