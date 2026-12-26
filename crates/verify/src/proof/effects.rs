//! Whole-file contracts over arbitrary bigint stores. A Lean search proposes
//! an AST and a few possible rejections. Neither is part of the certificate.
pub(crate) mod heap;
mod plan;

use super::{audited_all, encode_text, guard_tactic, lean, library, Model, Result, ROOT};
use crate::program::stateful::Surface;
use std::fmt::Write;
use std::fs;
use std::path::Path;

pub(crate) struct Report {
    pub type_instances: Option<Vec<usize>>,
    pub generic_inputs: Option<Vec<bool>>,
    pub predicate_inputs: Option<Vec<bool>>,
    pub normal_returns: Option<Vec<bool>>,
    pub certificate: String,
    pub messages: Vec<String>,
    pub failures: usize,
}

struct Job {
    implementation: usize,
    post: usize,
    on_error: Option<usize>,
}

fn jobs(surface: &Surface) -> Result<Vec<Job>> {
    let mut tasks = Vec::new();
    let mut used = vec![false; surface.functions.len()];
    for (i, &(name, arity)) in surface.functions.iter().enumerate() {
        if name.ends_with("_ensures") || name.ends_with("_throws") {
            continue;
        }
        let width = arity + 2 * surface.cells.len();
        let mut lookup = |suffix: &str, expected: usize| -> Result<Option<usize>> {
            let contract = format!("{name}{suffix}");
            let Some(index) = surface.functions.iter().position(|f| f.0 == contract) else {
                return Ok(None);
            };
            if surface.functions[index].1 != expected {
                return Err(format!("{contract}: expected {expected} bigint parameters").into());
            }
            used[index] = true;
            Ok(Some(index))
        };
        let post =
            lookup("_ensures", width + 1)?.ok_or_else(|| format!("missing {name}_ensures"))?;
        let on_error = lookup("_throws", width)?;
        used[i] = true;
        tasks.push(Job {
            implementation: i,
            post,
            on_error,
        });
    }
    if let Some(i) = used.iter().position(|&b| !b) {
        return Err(format!("unpaired specification {}", surface.functions[i].0).into());
    }
    if tasks.is_empty() {
        return Err("expected an implementation and its postcondition".into());
    }
    Ok(tasks)
}

pub(crate) fn contract_count(surface: &Surface) -> Result<usize> {
    Ok(jobs(surface)?.len())
}

fn probe(work: &Path, code: &str, format: Model, module: &str, run: &str) -> Result<String> {
    let mut probe = code.to_owned();
    match format {
        Model::FreshModules | Model::Batch => probe.insert_str(0, &format!("import {module}\n")),
        Model::Standalone => {
            for file in ["EcmaSearch", module] {
                let source = fs::read_to_string(ROOT.join(format!("proofs/{file}.lean")))?;
                for line in source.lines().skip_while(|l| l.starts_with("import ")) {
                    writeln!(probe, "{line}")?;
                }
            }
        }
    }
    probe.push_str(run);
    let path = work.join("EffectProbe.lean");
    fs::write(&path, probe)?;
    crate::lean_probe(work, &path)
}

fn search(
    work: &Path,
    code: &str,
    format: Model,
    surface: &Surface,
    tasks: &[Job],
) -> Result<(plan::Plan, Vec<Option<plan::Witness>>)> {
    let output = probe(
        work,
        code,
        format,
        "EffectSearch",
        "#eval show IO Unit from do
  let script := ECMA.Effect.readTS sourceText
  ECMA.Effect.suggest script
  if let some m := script then ECMA.Effect.witness m\n",
    )?;
    let (first, rest) = output.split_once('\n').ok_or("missing stateful proposal")?;
    let plan = plan::parse(first)?;
    if plan.globals != surface.cells
        || !plan
            .names
            .iter()
            .map(String::as_str)
            .zip(plan.arities.iter().copied())
            .eq(surface.functions.iter().copied())
    {
        return Err("stateful declarations disagree with the compiler's parse".into());
    }
    let arities = tasks
        .iter()
        .map(|job| plan.arities[job.implementation])
        .collect::<Vec<_>>();
    let witnesses = plan::witnesses(rest, &arities, plan.globals.len())?;
    Ok((plan, witnesses))
}

const SIMPLIFY: &str = "Bool.beq_eq_decide_eq, All, invoke, judge, execute, evaluate, bindParams, environment, snapshot,
    request, passed, put, record, stop, Script.names,
    ECMA.Eval.expr, ECMA.Eval.right, ECMA.Eval.seq, ECMA.short, ECMA.truthy,
    ECMA.binary, ECMA.unary, ECMA.bigOp, ECMA.strict, ECMA.parameters, List.lookup";

fn law(code: &mut String, i: usize, arity: usize) -> Result<()> {
    let intro = (0..arity).map(|j| format!(" x{j}")).collect::<String>();
    writeln!(
        code,
        "theorem state_law{i} : Law stateScript.names stateTask{i} := by
  apply verified
  intro s{intro}
  simp [stateTask{i}, stateScript, {SIMPLIFY}] <;>
    (repeat' (split_guard <;> simp [*, stateTask{i}, stateScript, {SIMPLIFY}])) <;> grind"
    )?;
    Ok(())
}

fn rejection(code: &mut String, i: usize, w: &plan::Witness) -> Result<()> {
    writeln!(code, "def state_before{i} : Store := fromSnapshot stateScript.names {:?}
theorem state_witness{i} : judge stateScript.names stateTask{i} state_before{i} {:?} = some false := by rfl'
theorem state_failed{i} : ¬ Law stateScript.names stateTask{i} :=
  refuted (by rfl') state_witness{i}", w.before, w.args)?;
    Ok(())
}

fn header(
    code: &mut String,
    names: &mut Vec<String>,
    plan: &plan::Plan,
    tasks: &[Job],
) -> Result<()> {
    writeln!(
        code,
        "
section
open ECMA.Effect
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false
def stateScript : Script := {}
theorem state_source : readTS sourceText = some stateScript := by rfl'
theorem state_emission : readJS emittedText = some stateScript := by rfl'
theorem state_corresponds : Corresponds sourceText emittedText stateScript :=
  ⟨state_source, state_emission⟩
theorem state_scope : WellScoped stateScript := state_corresponds.scoped
theorem state_covered : Covered stateScript := by decide +kernel
theorem state_runs (x : ECMA.Ident) (s : Store) (args : List Int) (out : Finish) :
    Runs (readTS sourceText) x s args out ↔ Runs (readJS emittedText) x s args out :=
  state_corresponds.runs x s args out",
        plan.script
    )?;
    for id in [
        "source",
        "emission",
        "corresponds",
        "scope",
        "covered",
        "runs",
    ] {
        names.push(format!("state_{id}"));
    }
    let mut terms = Vec::new();
    for (i, task) in tasks.iter().enumerate() {
        let index = |j| format!("stateScript.decls[{j}]'(by decide)");
        let fail = task
            .on_error
            .map_or_else(|| "none".into(), |j| format!("some ({})", index(j)));
        writeln!(
            code,
            "def stateTask{i} : Task := ⟨{}, {}, {fail}⟩",
            index(task.implementation),
            index(task.post)
        )?;
        terms.push(format!("stateTask{i}"));
    }
    writeln!(
        code,
        "theorem state_tasks : stateScript.tasks = [{}] := by rfl'",
        terms.join(", ")
    )?;
    names.push("state_tasks".into());
    Ok(())
}

fn conclude(
    code: &mut String,
    names: &mut Vec<String>,
    count: usize,
    bad: Option<usize>,
) -> Result<()> {
    if let Some(i) = bad {
        writeln!(
            code,
            "theorem state_refuted : ¬ ProgramCorrect sourceText emittedText :=
  state_corresponds.refuted (t := stateTask{i}) (by rw [state_tasks]; simp) state_failed{i}"
        )?;
        names.push("state_refuted".into());
    } else {
        writeln!(
            code,
            "theorem state_correct : Correct stateScript := by
  refine ⟨state_covered, ?_⟩
  intro t ht
  rw [state_tasks] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with {}",
            vec!["rfl"; count].join(" | ")
        )?;
        for i in 0..count {
            writeln!(code, "  · exact state_law{i}")?;
        }
        code.push_str("theorem state_program : ProgramCorrect sourceText emittedText :=
  state_corresponds.correct.mpr state_correct
theorem state_each {d : Decl} (member : d ∈ stateScript.decls) :
    ∃ t ∈ stateScript.tasks, d ∈ t.parts ∧ Task.Valid stateScript.names t ∧
      Law stateScript.names t ∧ ∀ u ∈ stateScript.tasks, d ∈ u.parts → t = u :=
  state_correct.each member
theorem state_call {t : Task} (member : t ∈ stateScript.tasks)
    (s : Store) (args : List Int) (arity : args.length = t.fn.params.length) :
    ∃ out, Runs (readTS sourceText) t.fn.name s args out ∧ Runs (readJS emittedText) t.fn.name s args out ∧
      Accepted stateScript.names t s args out ∧ out.store = replay s out.writes ∧
      ∀ x ∉ stateScript.names, out.store x = s x :=
  state_corresponds.call state_correct member s arity
theorem state_clients {c : ECMA.Effect.Client} (s : Store) (ready : Ready stateScript c) :
    ∃ es final, runFile (readTS sourceText) s c = some (es, final) ∧
      runFile (readJS emittedText) s c = some (es, final) ∧ Certified stateScript s c es final ∧
      ∀ e ∈ es, Runs (readTS sourceText) e.call.name e.before e.call.args e.out ∧
        Runs (readJS emittedText) e.call.name e.before e.call.args e.out :=
  state_corresponds.clients state_correct s ready\n");
        for id in ["correct", "program", "each", "call", "clients"] {
            names.push(format!("state_{id}"));
        }
    }
    code.push_str("end\n");
    Ok(())
}

pub(crate) fn verify(
    work: &Path,
    source: &str,
    js: &str,
    surface: &Surface,
    format: Model,
) -> Result<Report> {
    let tasks = jobs(surface)?;
    let mut code = library::operation(format, library::STATE)?;
    code.push_str("\nopen Primitive\nset_option linter.unusedVariables false\n");
    encode_text(&mut code, "sourceText", source)?;
    encode_text(&mut code, "emittedText", js)?;
    let (plan, witnesses) = search(work, &code, format, surface, &tasks)?;
    guard_tactic(&mut code, format)?;
    let mut names = Vec::new();
    let mut messages = Vec::new();
    header(&mut code, &mut names, &plan, &tasks)?;
    let mut failed = Vec::new();
    for (i, task) in tasks.iter().enumerate() {
        let (name, arity) = surface.functions[task.implementation];
        if let Some(w) = &witnesses[i] {
            rejection(&mut code, i, w)?;
            names.extend([format!("state_witness{i}"), format!("state_failed{i}")]);
            let state = surface
                .cells
                .iter()
                .zip(&w.before)
                .map(|(key, n)| format!("{key}={n}n"))
                .collect::<Vec<_>>()
                .join(", ");
            let args = w
                .args
                .iter()
                .map(|n| format!("{n}n"))
                .collect::<Vec<_>>()
                .join(", ");
            messages.push(format!("{name}: refuted with {{{state}}}, {name}({args})"));
            failed.push(i);
        } else {
            law(&mut code, i, arity)?;
            names.push(format!("state_law{i}"));
            messages.push(format!("{name}: proved for every initial state and input"));
        }
    }
    conclude(&mut code, &mut names, tasks.len(), failed.first().copied())?;
    certify(work, code, &names, messages, failed.len())
}

pub(super) fn certify(
    work: &Path,
    mut code: String,
    names: &[String],
    messages: Vec<String>,
    failures: usize,
) -> Result<Report> {
    for name in names {
        writeln!(code, "#print axioms {name}")?;
    }
    let path = work.join("StatefulCertificate.lean");
    fs::write(&path, &code)?;
    let output = lean(work, &path, &[])?;
    if !audited_all(&output, names) {
        return Err("stateful certificate dependency audit failed".into());
    }
    Ok(Report {
        type_instances: None,
        generic_inputs: None,
        predicate_inputs: None,
        normal_returns: None,
        certificate: code,
        messages,
        failures,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn associate_every_implementation_and_specification_once() {
        let surface = |functions| Surface {
            cells: vec!["a", "b"],
            functions,
        };
        let good = surface(vec![
            ("update", 1),
            ("update_throws", 5),
            ("update_ensures", 6),
            ("read", 0),
            ("read_ensures", 5),
        ]);
        let tasks = jobs(&good).unwrap();
        assert_eq!(tasks.len(), 2);
        assert_eq!(
            (tasks[0].implementation, tasks[0].post, tasks[0].on_error),
            (0, 2, Some(1))
        );
        assert_eq!(tasks[1].on_error, None);
        for invalid in [
            vec![],
            vec![("update", 1)],
            vec![("update_ensures", 6)],
            vec![("update", 1), ("update_throws", 5)],
            vec![("update", 1), ("update_ensures", 5)],
            vec![("update", 1), ("update_ensures", 6), ("update_throws", 6)],
            vec![("update", 1), ("update_ensures", 6), ("other_throws", 5)],
            vec![("update", 1), ("update_ensures", 6), ("read", 0)],
        ] {
            assert!(jobs(&surface(invalid)).is_err());
        }
    }
}
