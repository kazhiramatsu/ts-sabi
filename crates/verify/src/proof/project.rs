//! Bind the linked analysis to exact, individually reparsed source files.
use super::{encode_text, Result};
use crate::project::Project;
use std::fmt::Write;

fn scalars(s: &str) -> Vec<u32> {
    s.chars().map(u32::from).collect()
}

pub(super) fn correspondence(
    code: &mut String,
    audits: &mut Vec<String>,
    project: &Project,
) -> Result<()> {
    let mut modules = String::new();
    for (i, unit) in project.modules.iter().enumerate() {
        encode_text(code, &format!("moduleText{i}"), &unit.text)?;
        writeln!(
            modules,
            "  ⟨{:?}, moduleText{i}, {}⟩,",
            scalars(&unit.name),
            unit.text[..unit.offset].chars().count()
        )?;
    }
    writeln!(code, "def projectEntry : List Nat := {:?}
def projectModules : List Source.Project.Module := [
{modules}]
theorem project_linked : Source.Project.Linked projectModules projectEntry := by decide +kernel
theorem project_assembled : Source.Project.assemble projectModules = sourceText := by decide +kernel
theorem project_locations : Source.Project.declarations projectModules = declarations := by decide +kernel
theorem project_library : Source.Project.library projectModules = some functions := by decide +kernel
theorem project_checked : Source.Project.Checked projectModules projectEntry sourceText declarations :=
  ⟨project_linked, project_assembled, by decide +kernel, canonical, project_locations, by decide +kernel,
    ⟨functions, project_library, source_library, by decide +kernel⟩, by decide +kernel,
    Source.Project.accessible_calls source_calls (by decide +kernel)⟩", scalars(&project.entry))?;
    code.push_str("theorem project_invocation (i : Nat) (args : List Source.Scalar.Datum) :
    Source.Project.invoke projectModules i args = Source.Scalar.invoke sourceText declarations i args :=
  project_checked.invoke_eq i args
theorem project_reachable {m : Source.Project.Module} (mem : m ∈ projectModules) :
    Source.Project.Reachable projectModules projectEntry m := project_linked.reachable mem
theorem project_acyclic (m : Source.Project.Module) :
    ¬ Relation.TransGen (Source.Project.Edge projectModules) m m := project_linked.acyclic m
theorem project_qualified {m : Source.Project.Module} {base file : List Nat}
    (member : m ∈ projectModules)
    (binding : m.preamble.bind Source.Project.namespaceBinding = some (base,file)) :
    ∃ names, m.imports = some [⟨file,names⟩] ∧
      m.body = Source.Project.Access.erase base m.rawBody ∧
      Source.Project.Access.Checked base m.rawBody names ∧
      ∀ name ∈ names,
        (∃ before after, Source.programLex m.rawBody = some (before ++
          .word base :: .punct 46 :: .word name :: .punct 40 :: after)) ∧
        ∃ d ∈ projectModules, d.name = file ∧ name ∈ d.exports ∧
          Source.Project.rank projectModules d < Source.Project.rank projectModules m ∧
          ∀ other ∈ projectModules, other.name = file → other = d :=
  project_linked.qualified member binding
theorem project_visible {inner outer : Calls.Frame}
    (call : Source.SourceCall sourceText declarations inner outer) :
    ∃ m ∈ projectModules, ∃ d ∈ projectModules, ∃ f ∈ m.headers, ∃ g ∈ d.headers,
      (Source.Project.origins projectModules)[outer.id]? = some (m, f) ∧
      (Source.Project.origins projectModules)[inner.id]? = some (d, g) ∧
      (m = d ∨ Source.Project.Imported m d g.name ∧ g.name ∈ d.exports ∧
        Source.Project.rank projectModules d < Source.Project.rank projectModules m) :=
  project_checked.visible call\n");
    for name in [
        "linked",
        "assembled",
        "locations",
        "library",
        "checked",
        "invocation",
        "reachable",
        "acyclic",
        "qualified",
        "visible",
    ] {
        audits.push(format!("project_{name}"));
    }
    Ok(())
}

pub(super) fn consequences(
    code: &mut String,
    audits: &mut Vec<String>,
    correct: bool,
    exact: bool,
) {
    if !correct {
        code.push_str("theorem project_refuted : ¬ Source.Project.ProgramCorrect projectModules projectEntry :=
  fun h => source_refuted (project_checked.correct_iff.mp h)\n");
        audits.push("project_refuted".into());
        return;
    }
    code.push_str(
        "theorem project_correct : Source.Project.ProgramCorrect projectModules projectEntry :=
  project_checked.correct_iff.mpr source_correct
theorem project_typed : Source.Project.TypedProgram projectModules projectEntry :=
  project_checked.typed source_typed\n",
    );
    audits.extend(["project_correct".into(), "project_typed".into()]);
    code.push_str(
        "theorem project_each {m : Source.Project.Module} {d : Coverage.Decl}
    (member : m ∈ projectModules) (declared : d ∈ m.declarations) :
    ∃ i t, Source.Project.DeclarationLaw projectModules m (Source.header d) i t :=
  project_correct.each_declaration member declared
theorem project_guard {m : Source.Project.Module} {h : Source.Header}
    (member : m ∈ projectModules) (declared : h ∈ m.headers) (pred : h.predicate = true) :
    ∃ i, Source.Project.DeclarationLaw projectModules m h i (.guard i) ∧
      ∃ p, Source.Project.predicateAt projectModules i = some p ∧ Primitive.ValidGuard p :=
  project_correct.guard member declared pred
theorem project_implementation {m : Source.Project.Module} {h : Source.Header}
    (member : m ∈ projectModules) (declared : h ∈ m.headers)
    (ordinary : h.predicate = false) (base : Coverage.suffix.isSuffixOf h.name = false) :
    ∃ i j, Source.Project.DeclarationLaw projectModules m h i (.pair i j) ∧
      (∃ s ∈ m.headers, s.name = h.name ++ Coverage.suffix ∧
        Source.Project.DeclarationLaw projectModules m s j (.pair i j)) ∧
      ∃ ps k, Source.Project.signatureOf projectModules i = some (ps, k) ∧
        Source.Project.signatureOf projectModules j = some (ps ++ [k], .bool) ∧
        (∃ args, Source.Scalar.Inputs ps args) ∧
        ∀ args, Source.Scalar.Inputs ps args → ∃ v, Source.Scalar.Inputs [k] [v] ∧
          Source.Project.Returns projectModules i j args v ∧
          ∀ w, Source.Project.invoke projectModules i args = some (.ok w) → v = w :=
  project_typed.implementation member declared ordinary base\n",
    );
    audits.extend([
        "project_each".into(),
        "project_guard".into(),
        "project_implementation".into(),
    ]);
    code.push_str("theorem project_public {c : Source.Client} {events : Source.Client.History}
    {result : Source.Scalar.Datum} :
    Source.Project.runPublic projectModules projectEntry c = some (events, result) ↔
      Source.Client.run programVersion c = some (events, result) ∧
      Source.Project.Public projectModules projectEntry events :=
  project_checked.public_iff
theorem project_property {output : Source.Scalar.Kind} {c : Source.Client} {goal : Source.Client.Property}
    (proof : Source.Client.Ensures programVersion output c
      fun vs x => Source.Project.Public projectModules projectEntry vs ∧ goal vs x) :
    ∃ vs x, Source.Project.runPublic projectModules projectEntry c = some (vs, x) ∧
      Source.Scalar.Inputs [output] [x] ∧ goal vs x :=
  project_checked.public_property source_typed proof\n");
    audits.extend(["project_public".into(), "project_property".into()]);
    if exact {
        code.push_str("theorem project_decision {i j : Nat} {ps : List Source.Scalar.Kind}
    {k : Source.Scalar.Kind} {args : List Source.Scalar.Datum}
    (pair : Coverage.Task.pair i j ∈ Source.tasks (Source.Project.declarations projectModules))
    (sig : Source.Project.signatureOf projectModules i = some (ps, k))
    (valid : Source.Scalar.Inputs ps args) :
    ∃ v, Source.Scalar.Inputs [k] [v] ∧ Source.Project.Returns projectModules i j args v ∧
      ∀ w, Source.Scalar.Inputs [k] [w] → ∀ b,
        (Source.Project.invoke projectModules j (args ++ [w]) = some (.ok (.bool b)) ↔ (b = true ↔ v = w)) :=
  project_checked.exact_decision source_unique source_total pair sig valid\n");
        audits.push("project_decision".into());
    }
}

pub(super) fn output_modules(
    code: &mut String,
    outputs: &[crate::project::output::Output],
) -> Result<()> {
    let mut modules = String::new();
    for (i, unit) in outputs.iter().enumerate() {
        encode_text(code, &format!("outputText{i}"), &unit.text)?;
        writeln!(
            modules,
            "  ⟨{:?}, outputText{i}, {}⟩,",
            scalars(&unit.name),
            unit.text[..unit.offset].chars().count()
        )?;
    }
    writeln!(
        code,
        "def emittedModules : List Source.Project.Module := [
{modules}]"
    )?;
    Ok(())
}

pub(super) fn emission(
    code: &mut String,
    audits: &mut Vec<String>,
    outputs: &[crate::project::output::Output],
) -> Result<()> {
    output_modules(code, outputs)?;
    writeln!(code, "theorem project_emission : Source.Project.Emission projectModules emittedModules := by decide +kernel
theorem emitted_invocation (i : Nat) (args : List Source.Scalar.Datum) :
    Source.Project.invokeEmitted projectModules emittedModules i args = Source.Project.invoke projectModules i args :=
  project_emission.invoke_eq i args
theorem emitted_entry :
    ∃ o ∈ emittedModules, o.name = projectEntry ∧
      ∀ m ∈ projectModules, m.name = projectEntry → m.Emits o ∧ Source.JavaScript.exportNames o.body = m.exports :=
  project_emission.entry_exports project_linked
theorem emitted_qualified {{o : Source.Project.Module}} {{base file : List Nat}}
    (member : o ∈ emittedModules)
    (binding : o.preamble.bind Source.Project.namespaceBinding = some (base,file)) :
    ∃ names, o.imports = some [⟨file,names⟩] ∧
      o.body = Source.Project.Access.erase base o.rawBody ∧
      Source.Project.Access.Checked base o.rawBody names ∧
      ∀ name ∈ names,
        (∃ before after, Source.programLex o.rawBody = some (before ++
          .word base :: .punct 46 :: .word name :: .punct 40 :: after)) ∧
        ∃ dep ∈ emittedModules, dep.name = file ∧ name ∈ Source.JavaScript.exportNames dep.body ∧
          ∀ other ∈ emittedModules, other.name = file → other = dep :=
  project_emission.qualified project_linked member binding
theorem emitted_visible {{inner outer : Calls.Frame}}
    (call : Source.SourceCall sourceText declarations inner outer) :
    ∃ o ∈ emittedModules, ∃ p ∈ emittedModules,
      ∃ f ∈ (Source.JavaScript.bindings o.body).getD [], ∃ g ∈ (Source.JavaScript.bindings p.body).getD [],
        (Source.Project.emittedOrigins emittedModules)[outer.id]? = some (o, f) ∧
        (Source.Project.emittedOrigins emittedModules)[inner.id]? = some (p, g) ∧
        (o = p ∨ Source.Project.Imported o p g.name ∧ g.name ∈ Source.JavaScript.exportNames p.body ∧
          Source.Project.rank emittedModules p < Source.Project.rank emittedModules o) :=
  project_emission.visible project_checked call")?;
    audits.extend([
        "project_emission".into(),
        "emitted_invocation".into(),
        "emitted_entry".into(),
        "emitted_qualified".into(),
        "emitted_visible".into(),
    ]);
    Ok(())
}

pub(super) fn emitted_results(
    code: &mut String,
    audits: &mut Vec<String>,
    correct: bool,
    exact: bool,
) {
    if !correct {
        code.push_str(
            "theorem emitted_refuted :
    ¬ Source.Project.EmittedCorrect projectModules emittedModules projectEntry :=
  fun h => project_refuted (project_emission.correct_iff.mp h)\n",
        );
        audits.push("emitted_refuted".into());
        return;
    }
    code.push_str(
        "theorem emitted_typed :
    Source.Project.EmittedTyped projectModules emittedModules projectEntry :=
  project_emission.typed_iff.mpr project_typed\n",
    );
    audits.push("emitted_typed".into());
    code.push_str(
        "theorem emitted_each {o : Source.Project.Module} {f : Source.JavaScript.Definition}
    (ho : o ∈ emittedModules) (hf : f ∈ (Source.JavaScript.definitions o.body).getD []) :
    ∃ m ∈ projectModules, m.Emits o ∧ ∃ e ∈ (Source.entries m.body).getD [],
      Source.JavaScript.expected e = f.binding ∧
      ∃ i t, Source.Project.DeclarationLaw projectModules m e.head i t ∧
        (Source.Project.emittedOrigins emittedModules)[i]? = some (o, f.binding) ∧
        Source.Project.EmittedLaw projectModules emittedModules t ∧
        ∀ j ∈ Coverage.slots t, ∃ g ∈ m.headers,
          Source.Project.DeclarationLaw projectModules m g j t ∧
          Source.Project.EmittedAt emittedModules m o g j :=
  Source.Project.EmittedCorrect.each_definition emitted_typed.1 ho hf\n",
    );
    audits.push("emitted_each".into());
    code.push_str("theorem emitted_run (c : Source.Client) :
    Source.Project.runEmitted projectModules emittedModules projectEntry c =
      Source.Project.runPublic projectModules projectEntry c :=
  project_emission.run_eq projectEntry c
theorem emitted_property {output : Source.Scalar.Kind} {c : Source.Client} {goal : Source.Client.Property}
    (proof : Source.Client.Ensures programVersion output c
      fun vs x => Source.Project.Public projectModules projectEntry vs ∧ goal vs x) :
    ∃ vs x, Source.Project.runEmitted projectModules emittedModules projectEntry c = some (vs, x) ∧
      Source.Scalar.Inputs [output] [x] ∧ goal vs x :=
  project_emission.public_property project_checked emitted_typed proof\n");
    audits.extend(["emitted_run".into(), "emitted_property".into()]);
    if exact {
        code.push_str("theorem emitted_decision {i j : Nat} {ps : List Source.Scalar.Kind}
    {k : Source.Scalar.Kind} {args : List Source.Scalar.Datum}
    (pair : Coverage.Task.pair i j ∈ Source.tasks (Source.Project.declarations projectModules))
    (sig : Source.Project.signatureOf projectModules i = some (ps, k))
    (valid : Source.Scalar.Inputs ps args) :
    ∃ v, Source.Scalar.Inputs [k] [v] ∧ Source.Project.ReturnsEmitted projectModules emittedModules i j args v ∧
      ∀ w, Source.Scalar.Inputs [k] [w] → ∀ b,
        (Source.Project.invokeEmitted projectModules emittedModules j (args ++ [w]) = some (.ok (.bool b)) ↔ (b = true ↔ v = w)) :=
  project_emission.exact_decision project_checked source_unique source_total pair sig valid\n");
        audits.push("emitted_decision".into());
        code.push_str("theorem emitted_public_exact {output : Source.Scalar.Kind} {c : Source.Client}
    {events : Source.Client.History} {result : Source.Scalar.Datum}
    (typed : Source.Client.Typed programVersion output c) :
    Source.Project.runEmitted projectModules emittedModules projectEntry c = some (events, result) ↔
      Source.Client.Trace programVersion c events result ∧ Source.Project.Public projectModules projectEntry events :=
  project_emission.public_exact project_checked source_unique typed\n");
        audits.push("emitted_public_exact".into());
    }
}
