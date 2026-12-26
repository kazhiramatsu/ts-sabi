//! Verify fixed operational properties or explicit postconditions. Rust
//! checks the declaration shape. Both complete texts are independently
//! decoded in the final theorem.
use super::{effects, encode_text, library, Model};
use crate::{javascript, program, Result};
use std::{fmt::Write, path::Path};
use tsc_syntax::SyntaxKind as K;

mod arrays;
mod blocks;
mod collections;
mod group;
mod higher;
mod inspect;
mod observations;
mod queue;
mod ranges;
mod regexp;
mod resources;
mod returns;
mod settlement;
mod sparse;
mod types;
mod umd;
pub(crate) use umd::Declaration;

pub(crate) fn commonjs_names(
    a: &tsc_syntax::NodeArena,
    items: &[tsc_syntax::NodeId],
) -> Result<Vec<String>> {
    group::namespace_names(a, items, true)
}

pub(crate) fn namespace_project_names(
    a: &tsc_syntax::NodeArena,
    items: &[tsc_syntax::NodeId],
) -> Result<Vec<String>> {
    if items.is_empty() {
        return Ok(Vec::new()); // A module can consist entirely of namespace re-exports.
    }
    if items
        .iter()
        .flat_map(|&id| inspect::descendants(a, id))
        .any(|id| {
            matches!(
                a.node(id).kind,
                K::ImportKeyword
                    | K::ImportType
                    | K::ImportDeclaration
                    | K::ImportEqualsDeclaration
                    | K::ExportDeclaration
                    | K::ExportAssignment
            )
        })
    {
        return Err("expected all static imports and namespace re-exports first".into());
    }
    group::scoped_names(a, items)
}

fn project_inputs(
    input: &crate::project::ContractProject,
    outputs: &[crate::project::output::Output],
    format: Model,
) -> Result<String> {
    let feature = input.feature;
    if outputs.len() != input.modules.len()
        || outputs
            .iter()
            .zip(&input.modules)
            .any(|(js, ts)| js.name != ts.name)
    {
        return Err("project emission inventory differs from source".into());
    }
    let mut code = library::operation(format, feature.model())?;
    let mut source = String::new();
    let mut emitted = String::new();
    for (i, (ts, js)) in input.modules.iter().zip(outputs).enumerate() {
        encode_text(&mut code, &format!("moduleSource_{i}"), &ts.text)?;
        encode_text(&mut code, &format!("moduleEmission_{i}"), &js.text)?;
        let name: Vec<u32> = ts.name.chars().map(u32::from).collect();
        writeln!(source, "  ({name:?}, moduleSource_{i}),")?;
        writeln!(emitted, "  ({name:?}, moduleEmission_{i}),")?;
    }
    let ns = feature.scope();
    writeln!(code, "def sourceText : {ns}.Sources := [\n{source}]")?;
    writeln!(code, "def emittedText : {ns}.Sources := [\n{emitted}]")?;
    Ok(code)
}

pub(crate) fn verify_contract_project(
    work: &Path,
    input: &crate::project::ContractProject,
    outputs: &[crate::project::output::Output],
    format: Model,
) -> Result<effects::Report> {
    let code = project_inputs(input, outputs, format)?;
    group::verify(input.feature, work, code, &input.names, &[])
}

#[test]
fn namespace_project_binds_the_exact_ordered_pairs() -> Result<()> {
    use crate::project::{output::Output, ContractProject};
    let mut p = ContractProject::load(
        &crate::ROOT.join("proofs/namespace/project/shop.ts"),
        Feature::NamespaceProject,
    )?;
    // Check the certificate input encoding in isolation. The two readers
    // and the compiler comparison are exercised by the project harness.
    let mut js: Vec<_> = p
        .modules
        .iter()
        .map(|m| Output {
            name: m.name.clone(),
            text: format!("// {}", m.name),
            offset: 0,
        })
        .collect();
    let encode = |p: &ContractProject, js: &[Output]| project_inputs(p, js, Model::FreshModules);
    let original = encode(&p, &js)?;
    let dir = tempfile::tempdir()?;
    let cert = dir.path().join("inputs.lean");
    crate::certificate(&original, Some(&cert), None)?;
    let replay = |s: &str| crate::certificate(s, None, Some(&cert));
    for i in 0..js.len() {
        p.modules[i].text.push(' ');
        assert!(replay(&encode(&p, &js)?).is_err());
        p.modules[i].text.pop();
        js[i].text.push(' ');
        assert!(replay(&encode(&p, &js)?).is_err());
        js[i].text.pop();
    }
    replay(&encode(&p, &js)?)?;
    assert!(encode(&p, &js[1..]).is_err());
    js.swap(0, 1);
    assert!(encode(&p, &js).is_err());
    Ok(())
}

pub(crate) struct Texts<'a> {
    pub source: &'a str,
    pub js: &'a str,
    pub declaration: Option<&'a Declaration>,
}

mod catalog;
pub(crate) use catalog::Feature;

// Pair decoding in a proposal is executable input to #eval, never a
// theorem. The certificate below independently proves parsing, the entire
// export list, execution and the verdict before the result is accepted.
struct Proposal<'a> {
    model: &'a str,
    work: &'a Path,
    feature: Feature,
}

impl Proposal<'_> {
    fn run(&self, body: &str) -> Result<String> {
        let path = self.work.join("Probe.lean");
        let ns = self.feature.scope();
        let prefix = self.feature.label();
        let (reader, inputs) = self.feature.reader();
        let model = self.model;
        std::fs::write(
            &path,
            format!(
                r#"{model}
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

#eval do
  let some {prefix}_file := {ns}.{reader} {inputs} | return ← IO.println "unsupported"
{body}
"#
            ),
        )?;
        let raw = crate::lean_probe(self.work, &path)?;
        if raw.trim() == "unsupported" {
            if self.feature.type_only() {
                return Err(format!("unsupported {prefix} source or type argument domain").into());
            }
            return Err(format!("unsupported {prefix} input or the emitted body differs").into());
        }
        Ok(raw)
    }
}

impl Feature {
    // Shared scalar postcondition tactics. Other modes have specialized readers.
    fn postcondition(self) -> Option<&'static str> {
        match self {
            Self::Decorators => Some(
                "Plan.answer, Plan.assigned, Plan.read, Plan.initial, Plan.log, Program.plan, Accessor.start,
      Accessor.get, Accessor.set, Method.adjust, transform, adjust, scope, xName, vName, logName,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval",
            ),
            Self::Construct => Some(
                "Program.answer, ECMA.Closures.Construct.Model.raw, ECMA.Closures.Construct.Model.scope,
      ECMA.Closures.Construct.Model.frame, ECMA.Closures.Construct.Model.hits,
      ECMA.Closures.Construct.Model.xName, ECMA.Closures.Construct.Model.vName,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Condition.eval,
      ECMA.AsyncFunctions.Comparison.eval",
            ),
            Self::Closure => Some(
                "File.execute, File.accepts, File.enter, Factory.install, Script.run, ECMA.Closures.Term.run,
      Machine.invoke, Machine.make, Machine.call, Lambda.definition, Operator.eval,
      Context.get, Context.eval, Context.args, Context.receiver, Context.locals, Context.update,
      Context.assign, Context.numbers, Context.number, Context.parameters, Context.declare,
      Registry.lookup, Registry.define, Registry.install, Registry.bind,
      Callable.route, Invocation.enter, Invocation.scope, Scope.find, Scope.thisValue,
      Store.add, Store.put, Store.write, Store.read, ECMA.Objects.Val.big, ECMA.Objects.Val.undef,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval,
      ECMA.AsyncFunctions.Arithmetic.names, ECMA.AsyncFunctions.Arithmetic.eval, _root_.guard, Pure.pure, Except.pure",
            ),
            Self::Consume => Some(
                "Source.Item.named, File.policy, File.scope, File.init, File.fallback,
      ECMA.AsyncGenerators.Consumer.output, ECMA.AsyncGenerators.Consumer.evaluate,
      Statement.eval, closing, closedResult, Result.failed, recover,
      ECMA.Generators.Code.body, ECMA.Generators.Operand.eval, ECMA.Generators.Arithmetic.eval,
      ECMA.Generators.Body.done, ECMA.Generators.Body.ret, ECMA.Generators.Body.raise,
      ECMA.Generators.Body.yield, ECMA.Generators.Body.tryFinally,
      ECMA.Generators.Body.followedBy, ECMA.Generators.Body.branch, ECMA.Generators.Body.restore,
      ECMA.Generators.Body.bindExit, ECMA.Generators.Exit.reply,
      ECMA.Objects.Val.big, ECMA.Objects.Val.undef, ECMA.Objects.Val.truth,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Condition.eval,
      ECMA.AsyncFunctions.Comparison.eval",
            ),
            Self::AsyncYields => Some(
                "Source.Item.named, erase, strip, ECMA.Generators.Yields.summary,
      ECMA.Generators.Yields.Summary.emit, ECMA.Generators.Yields.Summary.thenDo,
      ECMA.Generators.Yields.Summary.protect, ECMA.Generators.Arithmetic.eval,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Condition.eval,
      ECMA.AsyncFunctions.Comparison.eval",
            ),
            Self::Yields => Some(
                "Source.Item.named, summary, Summary.emit, Summary.thenDo, Summary.protect,
      ECMA.Generators.Arithmetic.eval, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval",
            ),
            Self::ForOf => Some(
                "ECMA.ForOf.Reader.lower, ECMA.ForOf.Reader.write, Body.safe, Body.frame, Body.resume, Good,
      result, Reducer.step, Expression.eval, ECMA.Loops.Block.requires, ECMA.Loops.Update.apply,
      ECMA.Loops.Layout.env, ECMA.Loops.route, ECMA.Loops.catches, ECMA.Loops.Completion.catchBreak,
      ECMA.AsyncFunctions.Arithmetic.eval, ECMA.AsyncFunctions.Comparison.eval,
      ECMA.AsyncFunctions.Condition.eval",
            ),
            Self::Loop => Some(
                "File.initial, File.advance,
      File.keep, File.holds, File.valid, File.args, Loop.entryVC, Loop.stepVC, Loop.roundVC,
      Loop.setup, Loop.rank, Loop.update, Loop.resultOf, Block.requires, Update.apply,
      Layout.env, Layout.handler, Cases.selection, Cases.select, Cases.fallback, Cases.requires,
      route, catches, Completion.catchBreak, Completion.cleanup,
      Next.good, Decreases, distance, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Comparison.eval, ECMA.AsyncFunctions.Condition.eval",
            ),
            Self::Destructure => Some(
                "ECMA.Destructure.terms, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Comparison.eval, ECMA.AsyncFunctions.Condition.eval",
            ),
            Self::Async => Some(
                "Arithmetic.eval, Comparison.eval, Condition.eval, Operand.eval, Code.eval,
      Exit.thenDo, Exit.recover",
            ),
            Self::Disposable => Some(
                "File.rejected, Program.reply, Program.before, Program.captured, Program.afterDefer,
      Program.afterAdopt, Program.afterUse, Program.adoptFault, Program.useFault, bound,
      valueName, ECMA.AsyncUsing.Handler.eval, ECMA.AsyncUsing.combined, ECMA.AsyncUsing.newest,
      ECMA.AsyncUsing.older, ECMA.AsyncIteration.input, ECMA.AsyncIteration.locals,
      ECMA.AsyncIteration.catching, ECMA.AsyncIteration.xName, ECMA.AsyncIteration.logName,
      ECMA.AsyncIteration.eName, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval",
            ),
            Self::AsyncUsing => Some(
                "File.rejected, Program.reply, Program.finish, Program.reason, Program.caught,
      Program.suppressed, Program.closed, Program.disposed, Program.visited, Program.pulled,
      Program.acquired, Program.seed, Program.decided, Transfer.eval, Handler.eval, combined,
      newest, older, ECMA.AsyncIteration.input, ECMA.AsyncIteration.locals,
      ECMA.AsyncIteration.catching, ECMA.AsyncIteration.xName, ECMA.AsyncIteration.logName,
      ECMA.AsyncIteration.eName, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval",
            ),
            Self::AsyncIteration => Some(
                "File.rejected, Program.reply, Program.after, Program.caught, Program.resolveClose,
      Program.closed, Program.visited, Program.pulled, Program.acquired, Program.seed,
      Program.decided, Program.choice, Transfer.eval, input, locals, visiting, catching,
      xName, yName, logName, eName, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval",
            ),
            Self::Deferred => Some(
                "File.judge, File.output, File.required,
      ECMA.Promises.Deferred.File.output, ECMA.Promises.Deferred.File.required,
      ECMA.Promises.Deferred.File.commands, ECMA.Promises.Deferred.File.early, ECMA.Promises.Deferred.File.late,
      ECMA.Promises.Deferred.reactionOrder, ECMA.Promises.Deferred.History.arrayOrder,
      ECMA.Promises.Deferred.History.replay, ECMA.Promises.Deferred.history,
      ECMA.Promises.Deferred.Statement.eval, ECMA.Promises.Deferred.Request.eval,
      ECMA.Promises.Deferred.Payload.eval, ECMA.Promises.Deferred.environment,
      ECMA.Promises.Deferred.Contract.eval, ECMA.Promises.Deferred.History.add, ECMA.Promises.Deferred.expected,
      ECMA.PromiseRace.predicted, ECMA.PromiseRace.projected, ECMA.PromiseRace.answer, ECMA.PromiseRace.fulfilled, ECMA.PromiseRace.rejected,
      ECMA.PromiseChains.Sequence.eval, ECMA.PromiseChains.Stage.eval, ECMA.PromiseChains.Cleanup.eval,
      ECMA.PromiseChains.Cleanup.restore_empty, ECMA.PromiseChains.Cleanup.restore_success,
      ECMA.PromiseChains.Cleanup.restore_failure, ECMA.PromiseChains.Cleanup.restore_branch,
      ECMA.PromiseChains.Link.eval_success, ECMA.PromiseChains.Link.eval_failure, ECMA.PromiseChains.Link.eval_branch,
      ECMA.PromiseChains.Link.ok, ECMA.PromiseChains.Link.err, ECMA.PromiseChains.Callback.apply,
      ECMA.PromiseChains.ActionCode.eval, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval",
            ),
            Self::Adoption => Some(
                "File.result, File.rejected, File.locals, evaluate, Stage.eval, Stage.future, Stage.link,
      Handler.registration, Handler.future, Future.output, ECMA.PromiseChains.Link.eval,
      ECMA.PromiseChains.Link.ok, ECMA.PromiseChains.Link.err, ECMA.PromiseChains.Callback.apply,
      ECMA.PromiseChains.Seed.eval, ECMA.PromiseChains.Result.argument,
      ECMA.PromiseChains.ActionCode.eval, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval",
            ),
            Self::Thenable => Some(
                "File.rejected, Exit.rejecting, Program.value, Program.finalLog, Program.resume,
      Program.during, Program.before, locals, xName, logName, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval",
            ),
            Self::Promise | Self::AsyncChain => Some(
                "ECMA.PromiseChains.Seed.eval, ECMA.PromiseChains.Sequence.eval, ECMA.PromiseChains.Stage.eval, ECMA.PromiseChains.Cleanup.eval, ECMA.PromiseChains.Cleanup.restore_empty,
      ECMA.PromiseChains.Cleanup.restore_success, ECMA.PromiseChains.Cleanup.restore_failure, ECMA.PromiseChains.Cleanup.restore_branch,
      ECMA.PromiseChains.Link.eval_success, ECMA.PromiseChains.Link.eval_failure, ECMA.PromiseChains.Link.eval_branch,
      ECMA.PromiseChains.Link.ok, ECMA.PromiseChains.Link.err, ECMA.PromiseChains.Callback.apply, ECMA.PromiseChains.ActionCode.eval, ECMA.AsyncFunctions.Arithmetic.eval,
      ECMA.AsyncFunctions.Condition.eval, ECMA.AsyncFunctions.Comparison.eval",
            ),
            _ => None,
        }
    }

    fn reader(self) -> (&'static str, &'static str) {
        match self {
            Self::With => ("readScript", "sourceText"),
            Self::TypeLevel | Self::Variance => ("read", "sourceText"),
            _ if self.source_function() => ("readTS", "sourceText"),
            Self::Umd | Self::ImportTypes => {
                ("readTriple", "declarationText sourceText emittedText")
            }
            _ => ("readPair", "sourceText emittedText"),
        }
    }

    pub(crate) fn contract_project(self) -> bool {
        matches!(self, Self::CommonJsProject | Self::NamespaceProject)
    }

    pub(crate) fn project_flag(flag: &str) -> Option<Self> {
        match flag {
            "--commonjs" => Some(Self::CommonJsProject),
            "--namespace" => Some(Self::NamespaceProject),
            _ => None,
        }
    }

    pub(crate) fn target(self) -> crate::ModuleTarget {
        match self {
            Self::NamespaceProject => crate::ModuleTarget::NamespaceProject,
            Self::ImportTypes => crate::ModuleTarget::ImportTypes,
            Self::CommonJs | Self::CommonJsProject => crate::ModuleTarget::CommonJs,
            Self::Umd => crate::ModuleTarget::Script,
            _ => crate::ModuleTarget::Es,
        }
    }

    pub(crate) fn language(self) -> crate::Language {
        if self == Self::With {
            crate::Language::Js
        } else if matches!(self, Self::Jsx | Self::JsxContracts) {
            crate::Language::Tsx
        } else {
            crate::Language::Ts
        }
    }

    pub(crate) fn resolve(self, source: &str) -> Result<(Self, Vec<String>)> {
        if matches!(self, Self::Generic | Self::GenericType) {
            return types::generics(&program::parse_checked(source)?, self.type_only());
        }
        if self == Self::Jsx {
            // A component postcondition cannot be silently discarded. The
            // renderer-only reader rejects any private Boolean declaration.
            if let Ok(names) = Self::JsxContracts.inspect(source) {
                return Ok((Self::JsxContracts, names));
            }
        }
        Ok((self, self.inspect(source)?))
    }

    fn check_declaration(self, declaration: Option<&Declaration>) -> Result<()> {
        if self.needs_declaration().then_some(self) != declaration.map(|d| d.feature) {
            return Err("expected a matching declaration for --umd or --import-types".into());
        }
        Ok(())
    }

    pub(crate) fn emit(
        self,
        work: &Path,
        source: &str,
        declaration: Option<&Declaration>,
    ) -> Result<(Self, Vec<String>, String)> {
        if self.type_only() {
            return Err("a type-level proof does not emit JavaScript".into());
        }
        let (feature, name) = self.resolve(source)?;
        feature.check_declaration(declaration)?;
        let js = if let Some(decl) = declaration {
            decl.emit(work, source)?
        } else {
            javascript::emit_language(work, source, self.language(), self.target())?
        };
        Ok((feature, name, js))
    }

    fn bind(self, texts: Texts<'_>, format: Model) -> Result<String> {
        let Texts {
            source,
            js,
            declaration,
        } = texts;
        self.check_declaration(declaration)?;
        let mut code = library::operation(format, self.model())?;
        if let Some(decl) = declaration {
            encode_text(&mut code, "declarationText", decl.text())?;
        }
        encode_text(&mut code, "sourceText", source)?;
        if self == Self::With {
            if source != js {
                return Err("script bytes do not match the verified snapshot".into());
            }
        } else {
            encode_text(&mut code, "emittedText", js)?;
        }
        Ok(code)
    }

    pub(crate) fn verify(
        self,
        work: &Path,
        texts: Texts<'_>,
        exports: Vec<String>,
        format: Model,
    ) -> Result<effects::Report> {
        if self.type_only() {
            return Err("a type-level proof requires only TypeScript input".into());
        }
        let source = texts.source;
        let code = self.bind(texts, format)?;
        if matches!(
            self,
            Self::With
                | Self::Namespace
                | Self::CommonJs
                | Self::Generic
                | Self::GenericPair
                | Self::GenericModule
                | Self::GenericCall
                | Self::Overload
                | Self::Asserts
                | Self::JsxContracts
                | Self::Umd
                | Self::ImportTypes
        ) {
            return group::verify(self, work, code, &exports, &[]);
        }
        let ns = self.scope();
        let prefix = self.label();
        let name = exports.join(", ");
        let ids = exports
            .iter()
            .map(|s| s.chars().map(u32::from).collect::<Vec<_>>())
            .collect::<Vec<_>>();
        let bindings = match ids.as_slice() {
            _ if self == Self::Prototype => {
                format!("{prefix}_file.all.map {ns}.Decl.name = {ids:?}")
            }
            [id] => format!("{prefix}_file.name = {id:?}"),
            _ => return Err("expected one export".into()),
        };
        let witness = if self.postcondition().is_some() {
            find_violation(self, work, &code, source)?
        } else {
            None
        };
        let mut model = code;
        let proposal = Proposal {
            model: &model,
            work,
            feature: self,
        };
        let mut code = String::new();
        writeln!(
            code,
            "
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

theorem {prefix}_read : ({ns}.readPair sourceText emittedText).isSome = true := by rfl'

def {prefix}_file := ({ns}.readPair sourceText emittedText).get {prefix}_read

theorem {prefix}_pair : {ns}.Corresponds sourceText emittedText {prefix}_file :=
  {ns}.readPair_iff.mp (Option.some_get {prefix}_read).symm

theorem {prefix}_export : {bindings} := by rfl'"
        )?;
        let mut names = ["read", "pair", "export", "program"]
            .map(|key| format!("{prefix}_{key}"))
            .to_vec();
        let (message, bad) = if matches!(self, Self::Collections | Self::CollectionSpec) {
            collections::verify(self, &proposal, &name, &mut code, &mut names)?
        } else if self == Self::RegExpPosition {
            regexp::position(&proposal, &name, &mut code, &mut names)?
        } else if self == Self::RegExpIndex {
            regexp::index(source, &name, &mut code, &mut names)?
        } else if self == Self::RegExp {
            regexp::verify(&proposal, &name, &mut code, &mut names)?
        } else if self == Self::Resources {
            resources::verify(&proposal, source, &name, &mut code, &mut names)?
        } else if self == Self::Blocks {
            blocks::verify(&proposal, source, &name, &mut code, &mut names)?
        } else if self == Self::AsyncSpec {
            settlement::verify(&proposal, source, &name, &mut code, &mut names)?
        } else if self == Self::AsyncQueue {
            queue::verify(&proposal, source, &name, &mut code, &mut names)?
        } else if matches!(self, Self::Returns | Self::AsyncReturns) {
            returns::verify(self, &proposal, source, &name, &mut code, &mut names)?
        } else if matches!(self, Self::ArraySparse | Self::ArrayForEach) {
            sparse::verify(self, &proposal, source, &name, &mut code, &mut names)?
        } else if self == Self::ArrayRange {
            ranges::verify(&proposal, &name, &mut code, &mut names)?
        } else if self == Self::ArrayRead {
            arrays::verify(&proposal, &name, &mut code, &mut names)?
        } else if matches!(
            self,
            Self::AsyncArrayFold
                | Self::AsyncArrayFind
                | Self::ArrayMethods
                | Self::ArraySearch
                | Self::ArrayIndexed
                | Self::ArraySort
                | Self::ArraySplice
                | Self::ArrayStack
        ) {
            higher::verify(self, &proposal, source, &name, &mut code, &mut names)?
        } else if matches!(
            self,
            Self::ClassSpec
                | Self::Computed
                | Self::Setter
                | Self::Script
                | Self::Visibility
                | Self::Receiver
                | Self::Factory
                | Self::Constructor
                | Self::Local
                | Self::Enum
                | Self::Jsx
                | Self::Fluent
                | Self::Graph
                | Self::ProxySpec
                | Self::AssignSpec
                | Self::PrototypeSpec
                | Self::StaticSpec
        ) {
            observations::verify(self, &proposal, &name, &mut code, &mut names)?
        } else if let Some(witness) = witness {
            let x = &witness.input;
            let reason = witness.reason;
            let result = witness.completion;
            let accessor = if witness.thrown { "thrown" } else { "output" };
            writeln!(
                code,
                "\ntheorem {prefix}_output : {prefix}_file.{accessor} ({x}) = {result} := by rfl'"
            )?;
            names.push(format!("{prefix}_output"));
            if let Some(defect) = witness.defect {
                let (binder, heap, init) = if self == Self::Yields {
                    (" (h : ECMA.Objects.Heap)", " h", " (fun _ => {})")
                } else {
                    ("", "", "")
                };
                writeln!(
                    code,
                    "
theorem {prefix}_witness : {ns}.diagnose sourceText emittedText ({x}) = some {defect} := by rfl'

theorem {prefix}_execution{binder} :
    ∃ f t, {ns}.Counterexample sourceText emittedText ({x}) {defect}{heap} f t :=
  ({ns}.refute {prefix}_witness{heap}).2

theorem {prefix}_program : ¬ {ns}.ProgramCorrect sourceText emittedText :=
  ({ns}.refute {prefix}_witness{init}).1"
                )?;
                names.push(format!("{prefix}_execution"));
            } else if witness.thrown {
                writeln!(
                    code,
                    "
theorem {prefix}_witness : {ns}.raised sourceText emittedText ({x}) = {result} := by rfl'

theorem {prefix}_program : ¬ {ns}.ProgramCorrect sourceText emittedText :=
  {ns}.raised_at ({x}) _ {prefix}_witness"
                )?;
            } else {
                writeln!(
                    code,
                    "
theorem {prefix}_witness : {ns}.check sourceText emittedText ({x}) = some false := by rfl'

theorem {prefix}_program : ¬ {ns}.ProgramCorrect sourceText emittedText :=
  {ns}.failed_at ({x}) {prefix}_witness"
                )?;
            }
            if self == Self::Deferred {
                writeln!(
                    code,
                    "
theorem {prefix}_terminal : {ns}.terminal sourceText emittedText ({x}) = some ({result}) := by rfl'

theorem {prefix}_execution :
    ∃ f, {ns}.Corresponds sourceText emittedText f ∧
      {ns}.Witness sourceText emittedText f ({x}) ({result}) ∧
      ({result} : {ns}.Answer) ≠ f.required ({x}) :=
  {ns}.wrong_result {prefix}_witness {prefix}_terminal"
                )?;
                names.extend([format!("{prefix}_terminal"), format!("{prefix}_execution")]);
                if result == ".pending" {
                    writeln!(
                        code,
                        "
theorem {prefix}_pending :
    ∃ f, {ns}.Corresponds sourceText emittedText f ∧ {ns}.PendingForever f ({x}) :=
  ({ns}.pending_result {prefix}_terminal).2"
                    )?;
                    names.push(format!("{prefix}_pending"));
                }
            }
            if matches!(self, Self::Construct | Self::Decorators) {
                writeln!(
                    code,
                    "
theorem {prefix}_terminal : {ns}.terminal sourceText emittedText ({x}) = some ({result}) := by rfl'

theorem {prefix}_execution :
    ∃ f, {ns}.Corresponds sourceText emittedText f ∧
      {ns}.Execution sourceText emittedText f ({x}) ({result}) ∧ f.Asserts ({x}) ({result}) false :=
  {ns}.wrong_result {prefix}_witness {prefix}_terminal"
                )?;
                names.extend([format!("{prefix}_terminal"), format!("{prefix}_execution")]);
            }
            if let Some(rejected) = witness.rejected {
                let status_arg = if matches!(
                    self,
                    Self::Adoption | Self::AsyncIteration | Self::AsyncUsing | Self::Disposable
                ) {
                    format!(" ({x})")
                } else {
                    String::new()
                };
                writeln!(
                    code,
                    "
theorem {prefix}_terminal : {ns}.terminal sourceText emittedText ({x}) = some ({result}) := by rfl'

theorem {prefix}_status : {ns}.rejected sourceText emittedText{status_arg} = some {rejected} := by rfl'

theorem {prefix}_execution :
    ∃ f, {ns}.Corresponds sourceText emittedText f ∧
      {ns}.Execution sourceText emittedText f ({x}) {rejected} ({result}) ∧
      f.Asserts ({x}) ({result}) {rejected} false :=
  {ns}.wrong_status {prefix}_witness {prefix}_terminal {prefix}_status"
                )?;
                names.extend([
                    format!("{prefix}_terminal"),
                    format!("{prefix}_status"),
                    format!("{prefix}_execution"),
                ]);
            }
            if self == Self::Closure {
                writeln!(
                    code,
                    "
theorem {prefix}_execution :
    ∃ f m result, {ns}.Corresponds sourceText emittedText f ∧
      {ns}.Execution sourceText emittedText f ({x}) (m,result) ∧ f.Violated ({x}) result :=
  {ns}.counterexample {prefix}_witness"
                )?;
                names.push(format!("{prefix}_execution"));
            }
            if self == Self::Consume {
                writeln!(
                    code,
                    "
theorem {prefix}_execution :
    ∃ f ns t result, {ns}.Corresponds sourceText emittedText f ∧
      {ns}.Execution sourceText emittedText f ({x}) ns t ∧
      {ns}.Settled t result ∧ f.Violated ({x}) result :=
  {ns}.counterexample {prefix}_witness"
                )?;
                names.push(format!("{prefix}_execution"));
            }
            names.push(format!("{prefix}_witness"));
            (
                format!("{name}: counterexample ({}), {reason}", witness.display),
                1,
            )
        } else if let Some(tactics) = self.postcondition() {
            let seed = if self == Self::ForOf {
                "\n  · rfl'"
            } else {
                ""
            };
            let definitions = match self {
                Self::Loop | Self::ForOf | Self::Deferred => "",
                Self::Yields | Self::AsyncYields | Self::Closure | Self::Construct | Self::Decorators | Self::Thenable | Self::Adoption | Self::AsyncIteration | Self::AsyncUsing | Self::Disposable => "File.judge, File.output, File.args,",
                Self::AsyncChain => "File.judge, File.output, File.locals, File.args,
      Control.eval, Control.restore, Control.recover_success, Control.recover_failure, Control.recover_branch,",
                _ => "File.judge, File.output, File.locals, File.args,",
            };
            writeln!(
                code,
                "
open {ns}
set_option linter.unusedSimpArgs false in
theorem {prefix}_program : {ns}.ProgramCorrect sourceText emittedText := by
  apply {ns}.verify
  · rfl'{seed}
  all_goals
    intros
    simp [Source.letters, Numeral.digit, {definitions}
      {tactics}, ECMA.Effect.put] <;> grind"
            )?;
            (format!("{name}: {}", self.note()), 0)
        } else {
            writeln!(code,"\ntheorem {prefix}_program : {ns}.ProgramCorrect sourceText emittedText :=\n  {prefix}_pair.correct")?;
            (format!("{name}: {}", self.note()), 0)
        };
        model.push_str(&code);
        effects::certify(work, model, &names, vec![message], bad).map_err(|e| {
            format!(
                "unsupported {} input, differing emitted body or unproved execution guarantee: {e}",
                self.label()
            )
            .into()
        })
    }
}

// Only signed decimal literals can cross from the search into the certificate.
// Lean checks both the exact completion and the failing contract independently.
fn natural(s: &str) -> bool {
    s == "0" || (!s.is_empty() && !s.starts_with('0') && s.bytes().all(|c| c.is_ascii_digit()))
}

fn integer(s: &str) -> bool {
    natural(s) || s.strip_prefix('-').is_some_and(|n| n != "0" && natural(n))
}

// Keep the probe cheap. The size of a literal and the quantified input domain
// are independent of the host's word size.
fn literals(source: &str) -> Vec<&str> {
    let mut xs = vec!["0", "1", "2", "3", "8"];
    for t in tsc_syntax::scan_byte_tokens(source, tsc_syntax::LanguageVariant::Standard) {
        if t.kind != K::BigIntLiteral {
            continue;
        }
        if let Some(n) = source
            .get(t.start as usize..t.end as usize)
            .and_then(|s| s.strip_suffix('n'))
            .filter(|n| natural(n))
        {
            if !xs.contains(&n) {
                xs.push(n);
            }
        }
        if xs.len() == 32 {
            break;
        }
    }
    xs
}

#[derive(Debug)]
struct Witness {
    input: String,
    display: String,
    completion: String,
    reason: String,
    thrown: bool,
    rejected: Option<bool>,
    defect: Option<String>,
}

fn parse_witness(feature: Feature, answer: &str) -> Result<Option<Witness>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    match fields.as_slice() {
        ["unsupported"] => {
            return Err("unsupported contract input or the emitted body differs".into())
        }
        ["none"] => return Ok(None),
        ["array", rest @ ..] if feature == Feature::ForOf => {
            let [y, xs @ ..] = rest else {
                return Err("missing for-of observation".into());
            };
            if xs.len() > 3 || !xs.iter().all(|x| integer(x)) || (*y != "missing" && !integer(y)) {
                return Err("invalid for-of witness".into());
            }
            let (completion, reason) = if *y == "missing" {
                ("none".to_owned(), "missing bigint result".to_owned())
            } else {
                (
                    format!("some ({y})"),
                    format!("returned {y}n, postcondition false"),
                )
            };
            let args = xs.iter().map(|x| format!("{x}n")).collect::<Vec<_>>();
            return Ok(Some(Witness {
                input: format!("[{}]", xs.join(", ")),
                display: format!("[{}]", args.join(", ")),
                completion,
                reason,
                thrown: false,
                rejected: None,
                defect: None,
            }));
        }
        [x, ..] if integer(x) => (),
        _ => return Err("invalid witness response".into()),
    }
    let mut defect = None;
    let mut rejected = None;
    let (completion, reason) = match (feature, &fields[1..]) {
        (Feature::Yields | Feature::AsyncYields, ["values", bad, values @ ..])
            if values.iter().all(|n| integer(n))
                && ((*bad == "empty" && values.is_empty())
                    || (integer(bad) && values.contains(bad))) =>
        {
            let reason = if values.is_empty() {
                defect = Some(".empty".into());
                "no legal request history yields a value".to_owned()
            } else {
                let shown = values
                    .iter()
                    .map(|x| format!("{x}n"))
                    .collect::<Vec<_>>()
                    .join(", ");
                defect = Some(format!("(.invalid ({bad}))"));
                format!("yielded [{shown}], yield condition false for {bad}n")
            };
            (format!("[{}]", values.join(", ")), reason)
        }
        (Feature::Async, ["normal"]) => (".normal".to_owned(), "missing bigint result".to_owned()),
        (
            Feature::Async | Feature::AsyncChain | Feature::Promise,
            [tag @ ("returned" | "raised" | "success" | "failure"), y],
        ) if integer(y) && (feature == Feature::Async) == matches!(*tag, "returned" | "raised") => {
            let reason = if matches!(*tag, "raised" | "failure") {
                format!("rejected with {y}n")
            } else {
                format!("fulfilled with {y}n, postcondition false")
            };
            (format!(".{tag} ({y})"), reason)
        }
        (
            Feature::Thenable
            | Feature::Adoption
            | Feature::AsyncIteration
            | Feature::AsyncUsing
            | Feature::Disposable,
            [tag @ ("fulfilled" | "rejected"), y],
        ) if integer(y) => {
            rejected = Some(*tag == "rejected");
            (format!("({y})"), format!("{tag} with {y}n, contract false"))
        }
        (Feature::Deferred, ["pending"]) => {
            (".pending".into(), "promise remains pending forever".into())
        }
        (Feature::Deferred, ["winner", y]) if integer(y) => (
            format!(".winner ({y})"),
            format!("fulfilled with {y}n, contract false"),
        ),
        (Feature::Deferred, ["rejection", y]) if integer(y) => (
            format!(".rejection ({y})"),
            format!("rejected with {y}n, contract false"),
        ),
        (Feature::Deferred, ["values", a, b]) if integer(a) && integer(b) => (
            format!(".values ({a}) ({b})"),
            format!("fulfilled with [{a}n, {b}n], contract false"),
        ),
        (Feature::Deferred, ["aggregate", a, b]) if integer(a) && integer(b) => (
            format!(".aggregate ({a}) ({b})"),
            format!("rejected with AggregateError [{a}n, {b}n], contract false"),
        ),
        (
            Feature::Deferred,
            ["snapshots", s @ ("fulfilled" | "rejected"), a, t @ ("fulfilled" | "rejected"), b],
        ) if integer(a) && integer(b) => (
            format!(".snapshots (.{s} ({a})) (.{t} ({b}))"),
            format!("settled [{s} {a}n, {t} {b}n], contract false"),
        ),
        (Feature::Consume, ["fulfilled", y]) if integer(y) => (
            format!("some (.ok ({y}))"),
            format!("fulfilled with {y}n, postcondition false"),
        ),
        (Feature::Consume, ["rejected", y]) if integer(y) => (
            format!("some (.error (.thrown (.prim (.big ({y})))))"),
            format!("rejected with {y}n"),
        ),
        (Feature::Consume, ["rejected", "undefined"]) => (
            "some (.error (.thrown (.prim .undef)))".to_owned(),
            "rejected with undefined".to_owned(),
        ),
        (Feature::Loop, ["thrown", y]) if integer(y) => {
            (format!("some ({y})"), format!("threw {y}n"))
        }
        (Feature::Construct | Feature::Decorators, ["result", y]) if integer(y) => (
            format!("({y})"),
            format!("returned {y}n, postcondition false"),
        ),
        (Feature::Closure, ["result", y]) if integer(y) => (
            format!("some (.ok (.prim (.big ({y}))))"),
            format!("returned {y}n, postcondition false"),
        ),
        (Feature::Loop, ["result", y]) if integer(y) => (
            format!("some ({y})"),
            format!("returned {y}n, postcondition false"),
        ),
        (Feature::Destructure, ["result", y]) if integer(y) => (
            format!("({y})"),
            format!("returned {y}n, postcondition false"),
        ),
        _ => return Err("invalid witness completion".into()),
    };
    Ok(Some(Witness {
        input: fields[0].to_owned(),
        display: format!("{}n", fields[0]),
        completion,
        thrown: fields[1] == "thrown",
        rejected,
        defect,
        reason,
    }))
}

fn find_violation(
    feature: Feature,
    work: &Path,
    model: &str,
    source: &str,
) -> Result<Option<Witness>> {
    let ns = feature.scope();
    let values = literals(source).join(", ");
    let path = work.join("Probe.lean");
    if feature == Feature::ForOf {
        std::fs::write(
            &path,
            format!(
                r#"{model}
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
#eval match {ns}.readPair sourceText emittedText with
  | none => IO.println "unsupported"
  | some f => do
    let xs : List Int := [{values}]
    let vs := (xs.flatMap fun n => [n, -n, n+1, -(n+1), n-1, 1-n]).eraseDups
    let small := vs.take 12
    let candidates := [[]] ++ vs.map (fun x => [x]) ++
      (small.flatMap fun a => small.map fun b => [a,b]) ++
      (vs.flatMap fun x => [[x,1], [0,x], [1,x,2]])
    match candidates.find? (fun x => !(f.judge x)) with
    | none => IO.println "none"
    | some x =>
      let y := ((f.output x).map toString).getD "missing"
      IO.println ("array " ++ y ++ " " ++ String.intercalate " " (x.map toString))
"#
            ),
        )?;
        return parse_witness(feature, &crate::lean_probe(work, &path)?);
    }
    let fails = if feature == Feature::Closure {
        "f.judge x == some false"
    } else if feature == Feature::Loop {
        "f.judge x == some false || (f.thrown x).isSome"
    } else {
        "!(f.judge x)"
    };
    let describe = match feature {
        Feature::Construct | Feature::Decorators => r#""result " ++ toString (f.output x)"#,
        Feature::Closure => {
            r#"match f.output x with
        | some (.ok (.prim (.big n))) => "result " ++ toString n
        | _ => "unsupported""#
        }
        Feature::Consume => {
            r#"match f.output x with
        | some (.ok n) => "fulfilled " ++ toString n
        | some (.error (.thrown (.prim (.big n)))) => "rejected " ++ toString n
        | some (.error (.thrown (.prim .undef))) => "rejected undefined"
        | _ => "unsupported""#
        }
        Feature::Async => {
            r#"match f.output x with
        | .normal => "normal"
        | .raised n => "raised " ++ toString n
        | .returned n => "returned " ++ toString n"#
        }
        Feature::Adoption | Feature::AsyncIteration | Feature::AsyncUsing | Feature::Disposable => {
            r#"(if f.rejected x then "rejected " else "fulfilled ") ++ toString (f.output x)"#
        }
        Feature::Deferred => {
            r#"match f.output x with
        | .pending => "pending"
        | .winner y => "winner " ++ toString y
        | .rejection y => "rejection " ++ toString y
        | .values a b => "values " ++ toString a ++ " " ++ toString b
        | .aggregate a b => "aggregate " ++ toString a ++ " " ++ toString b
        | .snapshots a b =>
          let status : ECMA.Promises.Deferred.Reply → String
            | .fulfilled y => "fulfilled " ++ toString y
            | .rejected y => "rejected " ++ toString y
          "snapshots " ++ status a ++ " " ++ status b"#
        }
        Feature::Thenable => {
            r#"(if f.rejected then "rejected " else "fulfilled ") ++ toString (f.output x)"#
        }
        Feature::Promise | Feature::AsyncChain => {
            r#"match f.output x with
        | .failure n => "failure " ++ toString n
        | .success n => "success " ++ toString n"#
        }
        Feature::Loop => {
            r#"match f.output x with
        | some n => "result " ++ toString n
        | none => match f.thrown x with
          | some n => "thrown " ++ toString n
          | none => "unknown""#
        }
        Feature::Yields | Feature::AsyncYields => {
            r#"match ECMA.Generators.Yields.defect (f.output x) (fun y => f.post.eval (f.args x y)) with
        | some .empty => "values empty"
        | some (.invalid n) => "values " ++ toString n ++ " " ++ String.intercalate " " ((f.output x).map toString)
        | none => "unknown""#
        }
        Feature::Destructure => r#""result " ++ toString (f.output x)"#,
        _ => return Err("no witness search for this feature".into()),
    };
    std::fs::write(
        &path,
        format!(
            r#"{model}
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
#eval match {ns}.readPair sourceText emittedText with
  | none => IO.println "unsupported"
  | some f => do
    let xs : List Int := [{values}]
    let candidates := (xs.flatMap fun n => [n, -n, n+1, -(n+1), n-1, 1-n]).eraseDups
    match candidates.find? (fun x => {fails}) with
    | none => IO.println "none"
    | some x =>
      let completion := {describe}
      IO.println (toString x ++ " " ++ completion)
"#
        ),
    )?;
    parse_witness(feature, &crate::lean_probe(work, &path)?)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn import_types_replay_is_sensitive_to_every_snapshot() -> Result<()> {
        let feature = Feature::ImportTypes;
        let tmp = tempfile::tempdir()?;
        let sibling = tmp.path().join("types.d.ts");
        let cert = tmp.path().join("proof.lean");
        let bind = |ts: &str, decl: &str, js: &str| {
            std::fs::write(&sibling, decl)?;
            let declaration = Declaration::read(feature, &tmp.path().join("input.ts"), &sibling)?;
            feature.bind(
                Texts {
                    source: ts,
                    js,
                    declaration: Some(&declaration),
                },
                Model::FreshModules,
            )
        };
        let decl = "export type Money = bigint;";
        let original = bind("ts", decl, "js")?;
        crate::certificate(&original, Some(&cert), None)?;
        for changed in [
            bind("ts ", decl, "js")?,
            bind("ts", &format!("{decl}\n"), "js")?,
            bind("ts", "export type Money = string;", "js")?,
            bind("ts", decl, "js\r\n")?,
        ] {
            assert!(crate::certificate(&changed, None, Some(&cert)).is_err());
        }
        Ok(())
    }

    #[test]
    fn deferred_diagnostics_preserve_order_and_validate_payloads() -> Result<()> {
        let answer = |text| parse_witness(Feature::Deferred, text);
        assert_eq!(
            answer("-1 snapshots rejected -2 fulfilled 0")?
                .unwrap()
                .completion,
            ".snapshots (.rejected (-2)) (.fulfilled (0))"
        );
        assert_eq!(
            answer("0 aggregate 2 -1")?.unwrap().completion,
            ".aggregate (2) (-1)"
        );
        for broken in [
            "0 snapshots 0 1",
            "0 snapshots rejected 0 bad 2",
            "0 aggregate 1",
            "0 aggregate 1 +2",
            "0 winner 01",
            "0 pending 1",
            "0 values -0 3",
            "0 rejection 0 1",
            "0 winner -0",
        ] {
            assert!(answer(broken).is_err(), "{broken}");
        }
        Ok(())
    }

    #[test]
    fn generator_diagnostics_must_be_observed_or_empty() -> Result<()> {
        for f in [Feature::Yields, Feature::AsyncYields] {
            let bad = parse_witness(f, "-2 values 4 -2 -1 4")?.unwrap();
            assert_eq!(bad.defect.as_deref(), Some("(.invalid (4))"));
            let empty = parse_witness(f, "0 values empty")?.unwrap();
            assert_eq!(empty.completion, "[]");
            for text in [
                "2 values",
                "0 values 3",
                "0 values empty 1",
                "0 values 1 2",
                "0 values -0 -0",
                "0 values bad bad",
            ] {
                assert!(parse_witness(f, text).is_err(), "{text}");
            }
        }
        Ok(())
    }

    #[test]
    fn for_of_witness_is_a_checked_list_of_integers() -> Result<()> {
        let w = parse_witness(Feature::ForOf, "array -3 0 1 -4")?.unwrap();
        assert_eq!(w.display, "[0n, 1n, -4n]");
        assert_eq!(w.input, "[0, 1, -4]");
        assert_eq!(w.completion, "some (-3)");
        assert_eq!(
            parse_witness(Feature::ForOf, "array 1")?.unwrap().input,
            "[]"
        );
        for bad in [
            "array",
            "array 01",
            "array 0 1 2 3 4",
            "array 0 1 -0",
            "array 3 1]",
            "array 3 2 #eval",
            "0 result 0",
        ] {
            assert!(parse_witness(Feature::ForOf, bad).is_err(), "{bad}");
        }
        Ok(())
    }

    #[test]
    fn witness_values_are_decimal_and_unbounded() -> Result<()> {
        let wide = "340282366920938463463374607431768211456";
        let source = format!("const cutoff = -{wide}n;");
        assert!(literals(&source).contains(&wide));
        let w = parse_witness(Feature::Promise, &format!("-{wide} failure {wide}"))?.unwrap();
        assert_eq!(w.input, format!("-{wide}"));
        assert_eq!(w.completion, format!(".failure ({wide})"));
        for text in [
            "",
            "none 0",
            "unsupported",
            "0",
            "01 raised 0",
            "-0 raised 1",
            "-1 success 2",
            "0 raised -1)",
            "1 raised 1\n#eval 42",
            "+2 raised 0",
            "3 returned 00",
            "0 returned 0xdead",
            "2 normal 3",
        ] {
            assert!(parse_witness(Feature::Async, text).is_err(), "{text}");
        }
        assert!(parse_witness(Feature::Promise, "0 returned 0").is_err());
        let thrown = parse_witness(Feature::Loop, "-1 thrown 7")?.unwrap();
        assert!(thrown.thrown);
        assert_eq!(thrown.completion, "some (7)");
        assert!(parse_witness(Feature::Loop, "0 thrown 1)").is_err());
        assert!(parse_witness(Feature::Async, "0 thrown 1").is_err());
        Ok(())
    }
}
