//! Prove the result domain separately from the user-provided contract.
//! In particular a constant true contract cannot justify an invalid payload.
use super::numerals::{abstract_large, Goal};
use super::{direct::constructor, input_condition, Obligation, Program, Result, Sort};
use std::fmt::Write;

pub(super) fn split_labels(code: &mut String, count: usize, evidence: &str) -> Result<()> {
    let patterns = vec!["rfl"; count].join(" | ");
    writeln!(
        code,
        "  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at {evidence}
  all_goals rcases {evidence} with {patterns}"
    )?;
    Ok(())
}

pub(super) fn result(
    code: &mut String,
    program: &Program,
    i: usize,
    claim: &Obligation,
) -> Result<()> {
    let Obligation::Function {
        implementation: body,
        params,
        result,
        ..
    } = claim
    else {
        let Obligation::Guard(id) = claim else {
            unreachable!()
        };
        writeln!(
            code,
            "theorem range{i} : Source.ResultLaw sourceText declarations (.guard {id}) := trivial"
        )?;
        return Ok(());
    };
    let mut args = String::new();
    let mut binders = String::new();
    for (j, &sort) in params.iter().enumerate() {
        write!(args, " x{j}")?;
        write!(binders, " x{j}")?;
        if input_condition(program, sort, "").is_some() {
            write!(binders, " valid{j}")?;
        }
    }
    writeln!(
        code,
        "section
attribute [local simp] NativeArray.filter_bound NativeArray.slice_bound NativeArray.elements_bound JSNumber.valid_ite
theorem range{i} : Source.Scalar.Respects sourceText declarations {body} := by
  apply Source.Scalar.respects signature{i}.1"
    )?;
    if !binders.is_empty() {
        writeln!(code, "  intro{binders}")?;
        for (j, &sort) in params.iter().enumerate() {
            if let Some(cond) = input_condition(program, sort, &format!("x{j}")) {
                writeln!(code, "  change {cond} at valid{j}")?;
            }
        }
    }
    writeln!(
        code,
        "  apply Source.Scalar.produces (interpret{body}{args})
  intro success"
    )?;
    let tag = constructor(*result);
    let Some(condition) = input_condition(program, *result, &format!("(f{body}{args}).value"))
    else {
        writeln!(code, "  exact {tag} _ .nil\nend")?;
        return Ok(());
    };
    writeln!(
        code,
        "  refine {tag} _ ?_ .nil
  change {condition}"
    )?;
    if program.folds.contains_key(body) {
        // Both forms of the loop rule already preserve the state domain.
        let j = params.len() - 1;
        let Sort::Array(item) = params[j] else {
            unreachable!("checked fold signature")
        };
        let elements = if input_condition(program, item.sort(), "").is_some() {
            format!("valid{j}.2")
        } else {
            "(by simp)".to_owned()
        };
        if j == 0 {
            writeln!(code, "  exact (folded{i}.2 x0 {elements}).2")?;
        } else {
            writeln!(code, "  exact (folded{i} x0 x1 valid0 {elements}).2")?;
        }
        code.push_str("end\n");
        return Ok(());
    }
    if params.len() <= 3 && params.iter().all(|sort| *sort == Sort::Bool) {
        for j in 0..params.len() {
            writeln!(code, "  all_goals cases x{j}")?;
        }
        writeln!(code, "  all_goals decide +kernel\nend")?;
        return Ok(());
    }
    writeln!(code, "  change (f{body}{args}).ok = true at success")?;
    for (j, sort) in params.iter().enumerate() {
        match sort {
            Sort::Record(id) => writeln!(code, "  all_goals cases x{j} using Record{id}.split")?,
            Sort::Union(_) => writeln!(code, "  all_goals cases x{j}")?,
            // Specialize a computed key so its projection can reduce.
            Sort::Labels(id) if super::uses(program, *body, "Source.Scalar.atKey") => {
                split_labels(code, program.labels[*id].len(), &format!("valid{j}"))?;
            }
            _ => {}
        }
    }
    abstract_large(code, program, Goal::Range(*body))?;
    // Normalize the decision procedure inside a conditional as well as
    // its proposition. A suspended Term.ret in the instance can otherwise
    // prevent Lean from simplifying even if both arms are well formed.
    if super::uses(program, *body, "Term.mapIndexed") {
        code.push_str("  all_goals try (simp_all (config := {contextual := true}) [-JSNumber.Valid] <;> grind [JSNumber.valid_fromBig])\n");
    }
    code.push_str("  all_goals first
    | simp_all (config := {contextual := true}) [-JSNumber.Valid] <;> (first | decide +kernel | omega | grind)
    | simp_all <;> (first | decide +kernel | omega | grind)
    | simp_all <;> split <;> simp_all <;> (first | decide +kernel | omega | grind)
    | dsimp (config := {instances := true}) [-JSNumber.Valid] at *
      all_goals try simp_all (config := {contextual := true}) [-JSNumber.Valid]
      all_goals try simp_all
      all_goals first | decide +kernel | omega | grind | split <;> simp_all <;> grind
end\n");
    Ok(())
}

pub(super) fn verified(
    code: &mut String,
    audits: &mut Vec<String>,
    interpreted: &[usize],
    complete: bool,
) -> Result<()> {
    let tasks = if complete {
        "(Source.tasks declarations)"
    } else {
        "directTasks"
    };
    writeln!(
        code,
        "theorem result_types : Source.ResultLaws sourceText declarations {tasks} := by"
    )?;
    if complete {
        writeln!(code, "  rw [pairing]")?;
    }
    code.push_str("  exact ⟨");
    for i in interpreted {
        write!(code, "range{i}, ")?;
    }
    code.push_str("trivial⟩\n");
    audits.push("result_types".to_owned());
    if complete {
        code.push_str("theorem source_typed : Source.TypedProgram sourceText :=
  Source.typed_program source_correct canonical result_types
theorem source_typed_results {i j : Nat} (pair : Coverage.Task.pair i j ∈ Source.tasks declarations) :
    Source.Scalar.TypedTotal sourceText declarations i j :=
  source_typed.results canonical pair
theorem source_native {i j : Nat} {ps : List Source.Scalar.Kind} {k : Source.Scalar.Kind}
    {args : List Source.Scalar.Datum} (pair : Coverage.Task.pair i j ∈ Source.tasks declarations)
    (sig : Source.Scalar.signatureOf sourceText declarations i = some (ps, k))
    (valid : Source.Scalar.Inputs ps args) :
    ∃ v, Source.Scalar.Returns sourceText declarations i j args v ∧
      (∀ d ∈ args ++ [v], d.Native) ∧
      ∀ w, Source.Scalar.invoke sourceText declarations i args = some (.ok w) → v = w :=
  (source_typed_results pair).native sig valid
theorem source_composition {input output : Source.Scalar.Kind} {steps : List Source.Stage}
    {x : Source.Scalar.Datum} (chain : Source.Pipeline sourceText declarations input steps output)
    (valid : Source.Scalar.Inputs [input] [x]) :
    ∃ y, Source.Pipeline.run sourceText declarations steps x = some (.ok y) ∧
      Source.Scalar.Inputs [output] [y] ∧ Source.Pipeline.Post sourceText declarations steps x y :=
  Source.Pipeline.correct source_typed canonical chain valid
def programVersion : Source.Comparison.Version := ⟨sourceText, declarations⟩
theorem source_clients {output : Source.Scalar.Kind} {c : Source.Client}
    (typed : Source.Client.Typed programVersion output c) :
    ∃ events result, Source.Client.run programVersion c = some (events, result) ∧
      Source.Scalar.Inputs [output] [result] ∧ Source.Client.Trace programVersion c events result :=
  typed.total ⟨source_typed, canonical⟩
theorem source_native_clients {output : Source.Scalar.Kind} {c : Source.Client}
    (typed : Source.Client.Typed programVersion output c) :
    Source.Client.Ensures programVersion output c Source.Client.Native :=
  typed.native ⟨source_typed, canonical⟩
theorem source_property {output : Source.Scalar.Kind} {c : Source.Client} {goal : Source.Client.Property}
    (proof : Source.Client.Ensures programVersion output c goal) :
    ∃ events result, Source.Client.run programVersion c = some (events, result) ∧
      Source.Scalar.Inputs [output] [result] ∧ goal events result :=
  proof.sound ⟨source_typed, canonical⟩\n");
        audits.extend([
            "source_typed".to_owned(),
            "source_typed_results".to_owned(),
            "source_native".to_owned(),
            "source_native_clients".to_owned(),
            "source_composition".to_owned(),
            "source_clients".to_owned(),
            "source_property".to_owned(),
        ]);
    } else {
        code.push_str("theorem subset_typed_results {i j : Nat} (pair : Coverage.Task.pair i j ∈ directTasks) :
    Source.Scalar.TypedTotal sourceText declarations i j :=
  Source.Scalar.TypedTotal.iff.mpr ⟨subset_results pair, Source.result_laws_iff.mp result_types _ pair⟩\n");
        audits.push("subset_typed_results".to_owned());
    }
    Ok(())
}
