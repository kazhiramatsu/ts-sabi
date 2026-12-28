//! End-to-end evidence and latency measurements for a closed, versioned corpus.
//! Only the opt-in Node lane executes JavaScript, using fixed local fixtures.
pub(crate) mod batch;
mod cases;
mod catalog;
pub(crate) mod lean_time;
mod profile;
mod report;
mod syntax;
mod witnesses;

use crate::{
    proof::{library::Groups, operations::Feature},
    Result, ROOT, USAGE,
};
use cases::{micros, Observed, Run};
use catalog::Expected;
use std::{
    collections::BTreeSet,
    ffi::OsString,
    path::{Path, PathBuf},
    process::ExitCode,
    time::Instant,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
enum Stage {
    Syntax,
    Types,
    #[default]
    Verify,
    Node,
}

#[derive(Debug, Clone, Copy)]
enum Goal {
    Semantics,
    Proved,
    Refuted(&'static str),
    Functions {
        count: usize,
        violations: &'static [(usize, &'static str)],
    },
}

#[derive(Debug, Clone, Copy)]
enum Suite {
    Contract(usize, Expected),
    Effect {
        heap: bool,
        count: usize,
        bad: usize,
    },
    Project(catalog::ProjectGoal),
    Operation(Feature, Goal),
    Unsupported(&'static str),
    Probe,
    Node(&'static str, usize, usize),
}

impl Suite {
    // Count explicit contracts only. Operational laws, rejection checks
    // and lexical probes have their own denominators.
    fn contracts(self) -> usize {
        match self {
            Self::Contract(n, _) | Self::Effect { count: n, .. } => n,
            Self::Project(goal) => goal.claims,
            Self::Operation(_, Goal::Proved | Goal::Refuted(_)) => 1,
            Self::Operation(_, Goal::Functions { count, .. }) => count,
            _ => 0,
        }
    }

    fn uses_lean(self) -> bool {
        matches!(
            self,
            Self::Contract(..) | Self::Effect { .. } | Self::Project(_) | Self::Operation(..)
        )
    }
    fn label(self) -> &'static str {
        match self {
            Self::Contract(..) => "contract",
            Self::Effect { heap: true, .. } => "heap",
            Self::Effect { heap: false, .. } => "state",
            Self::Project(_) => "project",
            Self::Operation(f, _) => f.label(),
            Self::Unsupported(_) => "unsupported-pure",
            Self::Probe => "syntax",
            Self::Node(..) => "node",
        }
    }
}

#[derive(Debug)]
struct Case {
    id: String,
    path: String,
    suite: Suite,
}

impl Case {
    fn module(id: &str, suite: Suite) -> Self {
        let ext = match suite {
            Suite::Operation(f, _) => match f.language() {
                crate::Language::Tsx => "tsx",
                crate::Language::Js => "js",
                crate::Language::Ts => "ts",
            },
            _ => "ts",
        };
        Self {
            id: id.to_owned(),
            path: format!("{id}.{ext}"),
            suite,
        }
    }
}

fn registry(stage: Stage) -> Vec<Case> {
    if stage == Stage::Node {
        return catalog::EXECUTABLE
            .iter()
            .map(|&(name, entry, n, partial)| Case {
                id: name.into(),
                path: format!("differential/{name}.mjs"),
                suite: Suite::Node(entry, n, partial),
            })
            .collect();
    }
    let mut cases = Vec::new();
    for &(name, count, expected) in catalog::CONTRACTS {
        cases.push(Case::module(name, Suite::Contract(count, expected)));
    }
    for &(name, count, bad) in catalog::EFFECTS {
        cases.push(Case::module(
            name,
            Suite::Effect {
                heap: name.starts_with("objects/"),
                count,
                bad,
            },
        ));
    }
    for &goal in catalog::PROJECTS {
        cases.push(Case::module(
            &format!("project/{}", goal.name),
            Suite::Project(goal),
        ));
    }
    for (name, feature) in [
        ("harness/contracts/generator", Feature::Generator),
        ("harness/contracts/asyncGenerator", Feature::AsyncGenerator),
        ("async/generator", Feature::Generator),
        ("async/delegate", Feature::Delegate),
        ("async/async-generator", Feature::AsyncGenerator),
        ("async/forAwait", Feature::ForAwait),
        ("async/all", Feature::Combinator),
        ("async/allSettled", Feature::Combinator),
        ("async/any", Feature::Combinator),
        ("async/race", Feature::Combinator),
        ("async/raceEmpty", Feature::Combinator),
        ("objects/assign", Feature::Assign),
        ("objects/collection", Feature::Collections),
        ("objects/define", Feature::Define),
        ("objects/delete", Feature::Delete),
        ("objects/deleteReflect", Feature::Delete),
        ("objects/defineAccessor", Feature::Define),
        ("objects/forIn", Feature::ForIn),
        ("objects/class", Feature::Class),
        ("objects/proxy", Feature::Proxy),
        ("objects/prototype", Feature::Prototype),
    ] {
        cases.push(Case::module(
            name,
            Suite::Operation(feature, Goal::Semantics),
        ));
    }
    let minus_one =
        Goal::Refuted("use: counterexample (0n), fulfilled with -1n, postcondition false");
    for (name, feature, expected) in [
        ("objects/assignSpec", Feature::AssignSpec, Goal::Proved),
        ("objects/assignSpecFault", Feature::AssignSpec, Goal::Refuted("merge: counterexample (#0 {x: 0n, y: 1n}, #1 {x: 2n, y: 3n}, #0 {x: 0n, y: 1n}), returned #0 {x: 2n, y: 3n}, postcondition false")),
        ("async/consume", Feature::Consume, Goal::Proved),
        ("async/consumeFirst", Feature::Consume, Goal::Proved),
        ("async/consumeBroken", Feature::Consume, Goal::Refuted("sum: counterexample (0n), fulfilled with 1n, postcondition false")),
        ("async/consumeReject", Feature::Consume, Goal::Refuted("first: counterexample (0n), rejected with 2n")),
        ("arrays/pipelineFixed", Feature::ArrayMethods, Goal::Proved),
        ("arrays/pipelineQuadratic", Feature::ArrayMethods, Goal::Proved),
        ("arrays/pipelinePairFault", Feature::ArrayMethods, Goal::Refuted("secondStep: counterexample ([1n, 1n]), returned 3n, postcondition false")),
        ("arrays/pipelineQuadraticFault", Feature::ArrayMethods, Goal::Refuted("forgottenRoot: counterexample ([123456789n]), returned 1n, postcondition false")),
        ("arrays/pipeline", Feature::ArrayMethods, Goal::Proved),
        ("arrays/pipelineChain", Feature::ArrayMethods, Goal::Proved),
        ("arrays/pipelineSeed", Feature::ArrayMethods, Goal::Proved),
        ("arrays/pipelineFault", Feature::ArrayMethods, Goal::Refuted("wrong: counterexample ([0n], 1n), returned 1n, postcondition false")),
        ("arrays/pipelineSeedFault", Feature::ArrayMethods, Goal::Refuted("offByOne: counterexample ([]), returned 1n, postcondition false")),
        ("arrays/arrayQuadratic", Feature::ArraySearch, Goal::Proved),
        ("arrays/arrayParity", Feature::ArraySearch, Goal::Proved),
        ("arrays/arraySquareFault", Feature::ArraySearch, Goal::Refuted("hiddenSquare: counterexample ([123456789n]), returned true, postcondition false")),
        ("arrays/arrayResidueFault", Feature::ArraySearch, Goal::Refuted("hiddenResidue: counterexample ([101n], 5100n), returned true, postcondition false")),
        ("arrays/arraySome", Feature::ArraySearch, Goal::Proved),
        ("arrays/arrayEvery", Feature::ArraySearch, Goal::Proved),
        ("arrays/arrayFind", Feature::ArraySearch, Goal::Proved),
        ("arrays/arrayLastMatch", Feature::ArraySearch, Goal::Proved),
        ("arrays/arrayQueryFault", Feature::ArraySearch, Goal::Refuted("mismatch: counterexample ([0n], 0n), returned true, postcondition false")),
        ("arrays/arrayEmptyFault", Feature::ArraySearch, Goal::Refuted("emptyCase: counterexample ([]), returned true, postcondition false")),
        ("objects/prototypeSpec", Feature::PrototypeSpec, Goal::Proved),
        ("objects/prototypeSpecFault", Feature::PrototypeSpec, Goal::Refuted("adopt: counterexample (parent same, extensible false, own false, inherited false, branded false), accepted true, repeated true, matched false, returned false, postcondition false")),
        ("arrays/indexedMap", Feature::ArrayIndexed, Goal::Proved),
        ("arrays/indexedChain", Feature::ArrayIndexed, Goal::Proved),
        ("arrays/indexedBranch", Feature::ArrayIndexed, Goal::Proved),
        ("arrays/indexedFault", Feature::ArrayIndexed, Goal::Refuted("omitIndex: counterexample ([0n, 0n], 0n), returned [0n, 0n], postcondition false")),
        ("arrays/indexedOrderFault", Feature::ArrayIndexed, Goal::Refuted("offset: counterexample ([0n, 0n]), returned [0n, 2n], postcondition false")),
        ("objects/staticSpec", Feature::StaticSpec, Goal::Proved),
        ("objects/staticSpecFault", Feature::StaticSpec, Goal::Refuted("tick: counterexample (1n) then (0n), initial 9n, base 5n, before 10n, after 10n, returned 15n, baseBrand false, ownBrand true, postcondition false")),
        ("closures/local", Feature::Closure, Goal::Proved),
        ("closures/factory", Feature::Closure, Goal::Proved),
        ("closures/lexical", Feature::Closure, Goal::Proved),
        ("closures/factoryBroken", Feature::Closure, Goal::Refuted("use: counterexample (0n), returned 33n, postcondition false")),
        ("arrays/sparseWrite", Feature::ArraySparse, Goal::Proved),
        ("arrays/sparseResize", Feature::ArraySparse, Goal::Proved),
        ("arrays/sparseDelete", Feature::ArraySparse, Goal::Proved),
        ("arrays/sparseBoundary", Feature::ArraySparse, Goal::Proved),
        ("arrays/sparseFault", Feature::ArraySparse, Goal::Refuted("missing: counterexample ([], 0n, 3), length 4, own true, value undefined, postcondition false")),
        ("arrays/sparseLengthFault", Feature::ArraySparse, Goal::Refuted("deleteLength: counterexample ([], 0n, -0), length 2, own false, value undefined, postcondition false")),
        ("objects/localLiteral", Feature::Local, Goal::Proved),
        ("objects/localAssign", Feature::Local, Goal::Proved),
        ("objects/localPrototype", Feature::Local, Goal::Proved),
        ("objects/graphSpec", Feature::Graph, Goal::Proved),
        ("objects/graphArray", Feature::Graph, Goal::Proved),
        ("objects/graphCopy", Feature::Graph, Goal::Proved),
        ("objects/graphVector", Feature::Graph, Goal::Proved),
        ("objects/graphIdentity", Feature::Graph, Goal::Proved),
        ("objects/graphFault", Feature::Graph, Goal::Refuted("shallow: counterexample (1n), returned 2n, postcondition false")),
        ("objects/graphBindings", Feature::Graph, Goal::Proved),
        ("objects/graphBindingLiteral", Feature::Graph, Goal::Proved),
        ("objects/graphBindingArray", Feature::Graph, Goal::Proved),
        ("objects/graphBindingFault", Feature::Graph, Goal::Refuted("capture: counterexample (1n), returned 1n, postcondition false")),
        ("objects/graphSpread", Feature::Graph, Goal::Proved),
        ("objects/graphArraySpread", Feature::Graph, Goal::Proved),
        ("objects/graphRest", Feature::Graph, Goal::Proved),
        ("objects/graphSpreadIndices", Feature::Graph, Goal::Proved),
        ("objects/graphSpreadFault", Feature::Graph, Goal::Refuted("shared: counterexample (1n), returned 2n, postcondition false")),
        ("objects/graphArrayRest", Feature::Graph, Goal::Proved),
        ("objects/graphArrayRestFault", Feature::Graph, Goal::Refuted("detach: counterexample (1n), returned 2n, postcondition false")),
        ("objects/graphBound", Feature::Graph, Goal::Refuted("limit: counterexample (1000000000000000000000000000000n), returned 1000000000000000000000000000001n, postcondition false")),
        ("objects/localProxy", Feature::Local, Goal::Proved),
        ("objects/localAccessor", Feature::Local, Goal::Proved),
        ("objects/localInheritance", Feature::Local, Goal::Proved),
        ("objects/localConstant", Feature::Local, Goal::Proved),
        ("objects/localFault", Feature::Local, Goal::Refuted("increase: counterexample (12n), returned 13n, postcondition false")),
        ("async/returns", Feature::Returns, Goal::Proved),
        ("async/returnsFinally", Feature::Returns, Goal::Proved),
        ("async/returnsBroken", Feature::Returns, Goal::Refuted("use: counterexample (0n), next(1n), returned 0n, postcondition false")),
        ("async/asyncReturns", Feature::AsyncReturns, Goal::Proved),
        ("async/asyncReturnsFinally", Feature::AsyncReturns, Goal::Proved),
        ("async/asyncReturnsBroken", Feature::AsyncReturns, Goal::Refuted("use: counterexample (0n), next(1n), returned 0n, postcondition false")),
        ("arrays/forEachFill", Feature::ArrayForEach, Goal::Proved),
        ("arrays/forEachSnapshot", Feature::ArrayForEach, Goal::Proved),
        ("arrays/forEachShrink", Feature::ArrayForEach, Goal::Proved),
        ("arrays/forEachEmpty", Feature::ArrayForEach, Goal::Proved),
        ("arrays/forEachFault", Feature::ArrayForEach, Goal::Refuted("lateWrite: counterexample ([], 1n, 2), length 2, own false, value undefined, postcondition false")),
        ("arrays/forEachHoleFault", Feature::ArrayForEach, Goal::Refuted("skipHole: counterexample ([], 1n, 0), length 2, own true, value 1n, postcondition false")),
        ("harness/contracts/accessor", Feature::Local, Goal::Proved),
        ("harness/contracts/assign", Feature::Local, Goal::Proved),
        ("harness/contracts/await", Feature::Async, Goal::Proved),
        ("harness/contracts/destructuring", Feature::Destructure, Goal::Proved),
        ("harness/contracts/inheritance", Feature::Local, Goal::Proved),
        ("harness/contracts/promise", Feature::Promise, Goal::Proved),
        ("harness/contracts/prototype", Feature::Local, Goal::Proved),
        ("harness/contracts/proxy", Feature::Local, Goal::Proved),
        ("objects/constructorSpec", Feature::Constructor, Goal::Proved),
        ("objects/constructorEarly", Feature::Constructor, Goal::Proved),
        ("objects/constructorFault", Feature::Constructor, Goal::Refuted("score: counterexample (0n), threw TypeError, seed 0n, base 1n, step absent, delta absent, postcondition false")),
        ("async/gap", Feature::AsyncSpec, Goal::Proved),
        ("async/gapBroken", Feature::AsyncSpec, Goal::Refuted("gap: counterexample (0n, 1n), rejected with -1n, rejection contract violated")),
        ("async/combine", Feature::AsyncSpec, Goal::Proved),
        ("async/zero", Feature::AsyncSpec, Goal::Proved),
        ("async/gapResultFault", Feature::AsyncSpec, Goal::Refuted("shift: counterexample (0n, 1n), fulfilled with 1n, postcondition false")),
        ("blocks/finally", Feature::Blocks, Goal::Proved),
        ("blocks/restore", Feature::Blocks, Goal::Proved),
        ("blocks/override", Feature::Blocks, Goal::Proved),
        ("blocks/throw", Feature::Blocks, Goal::Proved),
        ("blocks/nested", Feature::Blocks, Goal::Proved),
        ("blocks/fault", Feature::Blocks, Goal::Refuted("wrong: counterexample (0n), returned 1n, postcondition false")),
        ("blocks/error", Feature::Blocks, Goal::Refuted("broken: counterexample (0n), threw RangeError, unexpected completion")),
        ("blocks/specError", Feature::Blocks, Goal::Refuted("partial: counterexample (0n), returned 0n, postcondition threw RangeError")),
        ("blocks/unhandled", Feature::Blocks, Goal::Refuted("bubble: counterexample (1n), threw -42n, unexpected completion")),
        ("objects/computedSpec", Feature::Computed, Goal::Proved),
        ("objects/computedHidden", Feature::Computed, Goal::Proved),
        ("objects/computedFault", Feature::Computed, Goal::Refuted("collect: counterexample (0n), returned 1033n, total 1025n, left 6n, right 2n, calls [2,get,value,right,left,get], postcondition false")),
        ("closures/construct", Feature::Construct, Goal::Proved),
        ("closures/boundConstruct", Feature::Construct, Goal::Proved),
        ("closures/constructBroken", Feature::Construct, Goal::Refuted("use: counterexample (1n), returned 7n, postcondition false")),
        ("closures/arrowConstruct", Feature::Construct, Goal::Proved),
        ("arrays/sortAscending", Feature::ArraySort, Goal::Proved),
        ("arrays/sortDescending", Feature::ArraySort, Goal::Proved),
        ("arrays/sortSquared", Feature::ArraySort, Goal::Proved),
        ("arrays/sortCapture", Feature::ArraySort, Goal::Proved),
        ("arrays/sortDirectionFault", Feature::ArraySort, Goal::Refuted("wrongDirection: counterexample ([0n, 1n]), returned [0n, 1n], postcondition false")),
        ("arrays/sortTiesFault", Feature::ArraySort, Goal::Refuted("wrongTies: counterexample ([1n, -1n]), returned [1n, -1n], postcondition false")),
        ("arrays/stackReplace", Feature::ArrayStack, Goal::Proved),
        ("arrays/stackUpdate", Feature::ArrayStack, Goal::Proved),
        ("arrays/stackDouble", Feature::ArrayStack, Goal::Proved),
        ("arrays/stackDefaultFault", Feature::ArrayStack, Goal::Refuted("wrongEmpty: counterexample ([], 0n), returned [0n], postcondition false")),
        ("arrays/stackUpdateFault", Feature::ArrayStack, Goal::Refuted("wrongLast: counterexample ([1n], 0n), returned [1n], postcondition false")),
        ("objects/factorySpec", Feature::Factory, Goal::Proved),
        ("objects/factoryLocal", Feature::Factory, Goal::Proved),
        ("objects/factoryShared", Feature::Factory, Goal::Proved),
        ("objects/factoryFault", Feature::Factory, Goal::Refuted("make: counterexample (0n) then (0n), value 1n, same true, owns true, reverseSame true, reverseOwns true, postcondition false")),
        ("async/resources", Feature::Resources, Goal::Proved),
        ("async/suppressed", Feature::Resources, Goal::Proved),
        ("async/resourcesBroken", Feature::Resources, Goal::Refuted("use: counterexample (0n), fulfilled with 321n, postcondition false")),
        ("async/resourcesUncaught", Feature::Resources, Goal::Refuted("release: counterexample (0n), rejected with 1n")),
        ("objects/receiverSpec", Feature::Receiver, Goal::Proved),
        ("objects/receiverDefault", Feature::Receiver, Goal::Proved),
        ("objects/receiverHidden", Feature::Receiver, Goal::Proved),
        ("objects/receiverFault", Feature::Receiver, Goal::Refuted("peek: counterexample (0n, false), value undefined, target 1n, same true, owns false, postcondition false")),
        ("arrays/spliceReplace", Feature::ArraySplice, Goal::Proved),
        ("arrays/splicePair", Feature::ArraySplice, Goal::Proved),
        ("arrays/spliceDelete", Feature::ArraySplice, Goal::Proved),
        ("arrays/spliceIdentity", Feature::ArraySplice, Goal::Proved),
        ("arrays/spliceValueFault", Feature::ArraySplice, Goal::Refuted("badValue: counterexample ([], 0n), returned [0n], postcondition false")),
        ("arrays/spliceStartFault", Feature::ArraySplice, Goal::Refuted("badStart: counterexample any input array of length 1, returned length 0, expected length 1, postcondition false")),
        ("arrays/spliceCountFault", Feature::ArraySplice, Goal::Refuted("badCount: counterexample any input array of length 2, returned length 0, expected length 1, postcondition false")),
        ("arrays/spliceBoundaryFault", Feature::ArraySplice, Goal::Refuted("trimLast: counterexample any input array of length 4294967295, returned length 4294967294, expected length 4294967295, postcondition false")),
        ("objects/setterSpec", Feature::Setter, Goal::Proved),
        ("objects/setterDefault", Feature::Setter, Goal::Proved),
        ("objects/setterFalse", Feature::Setter, Goal::Proved),
        ("objects/setterFault", Feature::Setter, Goal::Refuted("write: counterexample (0n, false, false), assigned undefined, accepted false, threw false, value 2n, attempts 1n, postcondition false")),
        ("decorators/basic", Feature::Decorators, Goal::Proved),
        ("decorators/stacked", Feature::Decorators, Goal::Proved),
        ("decorators/broken", Feature::Decorators, Goal::Refuted("use: counterexample (1n), returned 137n, postcondition false")),
        ("arrays/rangeDouble", Feature::ArrayRange, Goal::Proved),
        ("arrays/rangeEnds", Feature::ArrayRange, Goal::Proved),
        ("arrays/rangeShift", Feature::ArrayRange, Goal::Proved),
        ("arrays/rangePaint", Feature::ArrayRange, Goal::Proved),
        ("arrays/rangeOrderFault", Feature::ArrayRange, Goal::Refuted("wrongOrder: counterexample zero array of length 2 with [0] = 1n, capture 0n, index 1 returned 0n, expected 1n, postcondition false")),
        ("arrays/rangeReverseFault", Feature::ArrayRange, Goal::Refuted("wrongReverse: counterexample zero array of length 2 with [1] = 1n, index 0 returned 1n, expected 0n, postcondition false")),
        ("arrays/rangeBoundaryFault", Feature::ArrayRange, Goal::Refuted("wrongBoundary: counterexample zero array of length 4294967295 with [4294967294] = 1n, capture 0n, index 4294967294 returned 0n, expected 1n, postcondition false")),
        ("objects/visibilitySpec", Feature::Visibility, Goal::Proved),
        ("objects/visibilityFixed", Feature::Visibility, Goal::Proved),
        ("objects/visibilityInherited", Feature::Visibility, Goal::Proved),
        ("objects/visibilityFault", Feature::Visibility, Goal::Refuted("inspect: counterexample (0n, false, false), stopped undefined, before false, removed false, after false, own false, extensible true, value undefined, postcondition false")),
        ("async/thenable", Feature::Thenable, Goal::Proved),
        ("async/thenableGetter", Feature::Thenable, Goal::Proved),
        ("async/thenableReject", Feature::Thenable, Goal::Proved),
        ("async/thenableBroken", Feature::Thenable, Goal::Refuted("use: counterexample (0n), fulfilled with 3142n, contract false")),
        ("async/thenableStatusBroken", Feature::Thenable, Goal::Refuted("use: counterexample (0n), rejected with 3142n, contract false")),
        ("arrays/rangePolynomial", Feature::ArrayRange, Goal::Proved),
        ("arrays/rangePolynomialFault", Feature::ArrayRange, Goal::Refuted("missedRoot: counterexample zero array of length 123456790 with [0] = 0n, capture 5n, index 123456789 returned 2520n, expected 0n, postcondition false")),
        ("arrays/splicePolynomial", Feature::ArraySplice, Goal::Proved),
        ("arrays/spliceInsertFault", Feature::ArraySplice, Goal::Refuted("oneMissing: counterexample any input array of length 0, returned length 1, expected length 2, postcondition false")),
        ("arrays/splicePolynomialFault", Feature::ArraySplice, Goal::Refuted("badPolynomial: counterexample ([], 5n), returned [2520n], postcondition false")),
        ("arrays/stackPolynomial", Feature::ArrayStack, Goal::Proved),
        ("arrays/stackPolynomialFault", Feature::ArrayStack, Goal::Refuted("hiddenProduct: counterexample ([2n], 9n), returned [110880n], postcondition false")),
        ("async/adoption", Feature::Adoption, Goal::Proved),
        ("async/adoptionReject", Feature::Adoption, Goal::Proved),
        ("async/adoptionThrow", Feature::Adoption, Goal::Proved),
        ("async/adoptionBroken", Feature::Adoption, Goal::Refuted("use: counterexample (1n), fulfilled with 2n, contract false")),
        ("async/adoptionStatusBroken", Feature::Adoption, Goal::Refuted("use: counterexample (-1n), rejected with -1n, contract false")),
        ("objects/scriptSpec", Feature::Script, Goal::Proved),
        ("objects/scriptPartial", Feature::Script, Goal::Proved),
        ("objects/scriptFinally", Feature::Script, Goal::Proved),
        ("objects/scriptReadonly", Feature::Script, Goal::Proved),
        ("objects/scriptOverride", Feature::Script, Goal::Proved),
        ("objects/scriptDrop", Feature::Script, Goal::Proved),
        ("objects/scriptFault", Feature::Script, Goal::Refuted("wrong: counterexample (1n), threw 2n, state = 2n, postcondition false")),
        ("arrays/indexedPolynomial", Feature::ArrayIndexed, Goal::Proved),
        ("arrays/indexedBoundaries", Feature::ArrayIndexed, Goal::Proved),
        ("arrays/indexedPolynomialFault", Feature::ArrayIndexed, Goal::Refuted("missedFourth: counterexample ([1n, 1n, 1n, 1n], 1n), returned [1n, 1n, 1n, 7n], postcondition false")),
        ("arrays/indexedBoundaryFault", Feature::ArrayIndexed, Goal::Refuted("wrongLast: counterexample array of length 4294967295 filled with 0n, capture 1n, index 4294967294 returned 1n, expected 0n, postcondition false")),
        ("async/stack", Feature::Disposable, Goal::Proved),
        ("async/stackSync", Feature::Disposable, Goal::Proved),
        ("async/stackFallback", Feature::Disposable, Goal::Proved),
        ("async/stackReject", Feature::Disposable, Goal::Proved),
        ("async/stackBroken", Feature::Disposable, Goal::Refuted("use: counterexample (0n), fulfilled with 333n, contract false")),
        ("async/stackStatusBroken", Feature::Disposable, Goal::Refuted("use: counterexample (0n), rejected with 333n, contract false")),
        ("async/usingIteration", Feature::AsyncUsing, Goal::Proved),
        ("async/usingIterationFallback", Feature::AsyncUsing, Goal::Proved),
        ("async/usingIterationSync", Feature::AsyncUsing, Goal::Proved),
        ("async/usingIterationBroken", Feature::AsyncUsing, Goal::Refuted("use: counterexample (0n), fulfilled with 12462n, contract false")),
        ("async/usingIterationStatusBroken", Feature::AsyncUsing, Goal::Refuted("use: counterexample (0n), rejected with 12356n, contract false")),
        ("async/iteration", Feature::AsyncIteration, Goal::Proved),
        ("async/iterationReject", Feature::AsyncIteration, Goal::Proved),
        ("async/iterationPull", Feature::AsyncIteration, Goal::Proved),
        ("async/iterationClose", Feature::AsyncIteration, Goal::Proved),
        ("async/iterationBroken", Feature::AsyncIteration, Goal::Refuted("use: counterexample (0n), rejected with 1235n, contract false")),
        ("async/iterationStatusBroken", Feature::AsyncIteration, Goal::Refuted("use: counterexample (0n), rejected with 1235n, contract false")),
        ("regex/binaryWord", Feature::RegExp, Goal::Proved),
        ("regex/decimalToken", Feature::RegExp, Goal::Proved),
        ("regex/oneUnit", Feature::RegExp, Goal::Proved),
        ("regex/lacksPair", Feature::RegExp, Goal::Proved),
        ("regex/dotFault", Feature::RegExp, Goal::Refuted("dotFault: counterexample (\"\\n\"), returned false, expected true, postcondition false")),
        ("regex/surrogateFault", Feature::RegExp, Goal::Refuted("surrogateFault: counterexample (\"\\ud83d\"), returned false, expected true, postcondition false")),
        ("regex/emptyFault", Feature::RegExp, Goal::Refuted("emptyFault: counterexample (\"\"), returned true, expected false, postcondition false")),
        ("regex/suffixFault", Feature::RegExp, Goal::Refuted("suffixFault: counterexample (\"\\0ab\"), returned false, expected true, postcondition false")),
        ("objects/graphMerge", Feature::Graph, Goal::Proved),
        ("objects/graphMergeArray", Feature::Graph, Goal::Proved),
        ("objects/graphMergeFault", Feature::Graph, Goal::Refuted("overwrite: counterexample (1n), returned 1n, postcondition false")),
        ("async/arrayFold", Feature::AsyncArrayFold, Goal::Proved),
        ("async/arrayFoldBroken", Feature::AsyncArrayFold, Goal::Refuted("arrayFoldBroken: counterexample ([1n, 1n]), returned 3n, postcondition false")),
        ("regex/emojiPoint", Feature::RegExp, Goal::Proved),
        ("regex/emojiRange", Feature::RegExp, Goal::Proved),
        ("regex/lineToken", Feature::RegExp, Goal::Proved),
        ("regex/singlePoint", Feature::RegExp, Goal::Proved),
        ("regex/pointFault", Feature::RegExp, Goal::Refuted(r#"pointFault: counterexample ("𐀀"), returned true, expected false, postcondition false"#)),
        ("regex/loneFault", Feature::RegExp, Goal::Refuted(r#"loneFault: counterexample ("𐀀"), returned false, expected true, postcondition false"#)),
        ("regex/lineFault", Feature::RegExp, Goal::Refuted(r#"lineFault: counterexample ("\na"), returned true, expected false, postcondition false"#)),
        ("objects/graphLiteral", Feature::Graph, Goal::Proved),
        ("objects/graphLiteralPattern", Feature::Graph, Goal::Proved),
        ("objects/graphLiteralFault", Feature::Graph, Goal::Refuted("detach: counterexample (1n), returned 1n, postcondition false")),
        ("objects/graphValue", Feature::Graph, Goal::Proved),
        ("objects/graphValueAssign", Feature::Graph, Goal::Proved),
        ("objects/graphValueFault", Feature::Graph, Goal::Refuted("capture: counterexample (1n), returned 1n, postcondition false")),
        ("async/arrayFind", Feature::AsyncArrayFind, Goal::Proved),
        ("async/arrayBreak", Feature::AsyncArrayFind, Goal::Proved),
        ("async/arrayFindBroken", Feature::AsyncArrayFind, Goal::Refuted("arrayFindBroken: counterexample ([0n, 1n]), returned 1n, postcondition false")),
        ("regex/capturePosition", Feature::RegExpPosition, Goal::Proved),
        ("regex/startPosition", Feature::RegExpPosition, Goal::Proved),
        ("regex/astralPosition", Feature::RegExpPosition, Goal::Proved),
        ("regex/negativePosition", Feature::RegExpPosition, Goal::Proved),
        ("regex/emptyPosition", Feature::RegExpPosition, Goal::Proved),
        ("regex/positionFault", Feature::RegExpPosition, Goal::Refuted("positionFault: counterexample (\"ab\"), returned -1, expected a match, postcondition false")),
        ("regex/startPositionFault", Feature::RegExpPosition, Goal::Refuted("startPositionFault: counterexample (\"\\na\"), returned 1, expected position 0, postcondition false")),
        ("regex/astralPositionFault", Feature::RegExpPosition, Goal::Refuted("astralPositionFault: counterexample (\"😀x\"), returned 2, expected no match, postcondition false")),
        ("regex/surrogatePositionFault", Feature::RegExpPosition, Goal::Refuted("surrogatePositionFault: counterexample (\"\\ud800\\u0078\"), returned 1, expected no match, postcondition false")),
        ("regex/samePosition", Feature::RegExpPosition, Goal::Proved),
        ("regex/extraPosition", Feature::RegExpPosition, Goal::Proved),
        ("regex/orderPosition", Feature::RegExpPosition, Goal::Proved),
        ("regex/unequalPosition", Feature::RegExpPosition, Goal::Proved),
        ("regex/orderPositionFault", Feature::RegExpPosition, Goal::Refuted("orderPositionFault: counterexample (\"ab\"), returned 0, expected position 1, postcondition false")),
        ("regex/behindPositionFault", Feature::RegExpPosition, Goal::Refuted("behindPositionFault: counterexample (\"ab\"), returned 1, expected position 0, postcondition false")),
        ("regex/onlyPositionFault", Feature::RegExpPosition, Goal::Refuted("onlyPositionFault: counterexample (\"a\"), returned -1, expected position 0, postcondition false")),
        ("regex/multilinePositionFault", Feature::RegExpPosition, Goal::Refuted("multilinePositionFault: counterexample (\"\\0a\"), returned -1, expected position 1, postcondition false")),
        ("regex/caseToken", Feature::RegExp, Goal::Proved),
        ("regex/caseUnicode", Feature::RegExp, Goal::Proved),
        ("regex/caseBoundary", Feature::RegExp, Goal::Proved),
        ("regex/caseLongFault", Feature::RegExp, Goal::Refuted("caseLongFault: counterexample (\"ſ\"), returned false, expected true, postcondition false")),
        ("regex/caseKelvinFault", Feature::RegExp, Goal::Refuted("caseKelvinFault: counterexample (\"K\"), returned true, expected false, postcondition false")),
        ("regex/caseGlobal", Feature::RegExpIndex, Goal::Proved),
        ("regex/casePosition", Feature::RegExpPosition, Goal::Proved),
        ("regex/casePositionFault", Feature::RegExpPosition, Goal::Refuted("casePositionFault: counterexample (\"ſ\"), returned 0, expected no match, postcondition false")),
        ("regex/repeatGlobal", Feature::RegExpIndex, Goal::Proved),
        ("regex/greedyGlobal", Feature::RegExpIndex, Goal::Proved),
        ("regex/stickyPair", Feature::RegExpIndex, Goal::Proved),
        ("regex/globalIndexFault", Feature::RegExpIndex, Goal::Refuted("globalIndexFault: counterexample (\"\", 0), returned 0, postcondition false")),
        ("regex/stickyBoundFault", Feature::RegExpIndex, Goal::Refuted("stickyBoundFault: counterexample (\"\", 0), returned 0, postcondition false")),
        ("objects/graphFresh", Feature::Graph, Goal::Proved),
        ("objects/graphFreshAssign", Feature::Graph, Goal::Proved),
        ("objects/graphFreshIndices", Feature::Graph, Goal::Proved),
        ("objects/graphFreshFault", Feature::Graph, Goal::Refuted("independent: counterexample (1n), returned 1n, postcondition false")),
        ("objects/graphFreshAssignFault", Feature::Graph, Goal::Refuted("same: counterexample (1n), returned 3n, postcondition false")),
        ("objects/graphPattern", Feature::Graph, Goal::Proved),
        ("objects/graphPatternArray", Feature::Graph, Goal::Proved),
        ("objects/graphPatternRest", Feature::Graph, Goal::Proved),
        ("objects/graphPatternFault", Feature::Graph, Goal::Refuted("forward: counterexample (1n), returned 1n, postcondition false")),
        ("regex/nextWord", Feature::RegExpIndex, Goal::Proved),
        ("regex/hasWord", Feature::RegExp, Goal::Proved),
        ("regex/wordToken", Feature::RegExp, Goal::Proved),
        ("regex/insideWord", Feature::RegExp, Goal::Proved),
        ("regex/lineWord", Feature::RegExp, Goal::Proved),
        ("regex/wordFault", Feature::RegExp, Goal::Refuted("wordFault: counterexample (\"0cat\"), returned false, expected true, postcondition false")),
        ("regex/innerPairFault", Feature::RegExp, Goal::Refuted("innerPairFault: counterexample (\"0𐀀0\"), returned false, expected true, postcondition false")),
        ("objects/graphRange", Feature::Graph, Goal::Proved),
        ("objects/graphRangeFill", Feature::Graph, Goal::Proved),
        ("objects/graphRangeNegative", Feature::Graph, Goal::Proved),
        ("objects/graphRangeFault", Feature::Graph, Goal::Refuted("move: counterexample (1n), returned 3n, postcondition false")),
        ("objects/graphRangeFillFault", Feature::Graph, Goal::Refuted("repeat: counterexample (1n), returned 2n, postcondition false")),
        ("async/deferredSettled", Feature::Deferred, Goal::Proved),
        ("async/deferredAny", Feature::Deferred, Goal::Proved),
        ("async/deferredRejects", Feature::Deferred, Goal::Proved),
        ("async/deferredBroken", Feature::Deferred, Goal::Refuted("deferredBroken: counterexample (0n), fulfilled with 1n, contract false")),
        ("async/deferredPending", Feature::Deferred, Goal::Refuted("deferredPending: counterexample (0n), promise remains pending forever")),
        ("regex/positiveAhead", Feature::RegExp, Goal::Proved),
        ("regex/negativeAhead", Feature::RegExp, Goal::Proved),
        ("regex/nestedAhead", Feature::RegExp, Goal::Proved),
        ("regex/bothAhead", Feature::RegExp, Goal::Proved),
        ("regex/aheadFault", Feature::RegExp, Goal::Refuted("aheadFault: counterexample (\"ab\"), returned false, expected true, postcondition false")),
        ("regex/overlapFault", Feature::RegExp, Goal::Refuted("overlapFault: counterexample (\"ac\"), returned false, expected true, postcondition false")),
        ("objects/graphArrayCopy", Feature::Graph, Goal::Proved),
        ("objects/graphArrayWith", Feature::Graph, Goal::Proved),
        ("objects/graphArrayChain", Feature::Graph, Goal::Proved),
        ("objects/graphArrayCopyFault", Feature::Graph, Goal::Refuted("shallow: counterexample (1n), returned 3n, postcondition false")),
        ("async/deferredEarly", Feature::Deferred, Goal::Proved),
        ("async/deferredMixed", Feature::Deferred, Goal::Proved),
        ("async/deferredEarlyBroken", Feature::Deferred, Goal::Refuted("deferredEarlyBroken: counterexample (0n), fulfilled with -1n, contract false")),
        ("regex/globalAhead", Feature::RegExpIndex, Goal::Proved),
        ("regex/stickyAhead", Feature::RegExpIndex, Goal::Proved),
        ("regex/endAhead", Feature::RegExpIndex, Goal::Proved),
        ("regex/indexAheadFault", Feature::RegExpIndex, Goal::Refuted("indexAheadFault: counterexample (\"\", 0), returned 0, postcondition false")),
        ("objects/graphJoin", Feature::Graph, Goal::Proved),
        ("objects/graphJoinFlat", Feature::Graph, Goal::Proved),
        ("objects/graphJoinZero", Feature::Graph, Goal::Proved),
        ("objects/graphJoinChain", Feature::Graph, Goal::Proved),
        ("objects/graphJoinFault", Feature::Graph, Goal::Refuted("repeated: counterexample (1n), returned 2n, postcondition false")),
        ("async/deferredRace", Feature::Deferred, Goal::Proved),
        ("async/deferredRaceReject", Feature::Deferred, Goal::Proved),
        ("async/deferredAll", Feature::Deferred, Goal::Proved),
        ("async/deferredAllReject", Feature::Deferred, Goal::Proved),
        ("async/deferredRaceBroken", Feature::Deferred, Goal::Refuted("deferredRaceBroken: counterexample (0n), rejected with 1n, contract false")),
        ("async/deferredAllBroken", Feature::Deferred, Goal::Refuted("deferredAllBroken: counterexample (0n), fulfilled with [-1n, 1n], contract false")),
        ("async/deferredAllPending", Feature::Deferred, Goal::Refuted("deferredAllPending: counterexample (0n), promise remains pending forever")),
        ("objects/graphPatch", Feature::Graph, Goal::Proved),
        ("objects/graphPatchMutating", Feature::Graph, Goal::Proved),
        ("objects/graphPatchChain", Feature::Graph, Goal::Proved),
        ("objects/graphPatchFault", Feature::Graph, Goal::Refuted("retain: counterexample (1n), returned 2n, postcondition false")),
        ("regex/positiveBehind", Feature::RegExp, Goal::Proved),
        ("regex/negativeBehind", Feature::RegExp, Goal::Proved),
        ("regex/crossBehind", Feature::RegExp, Goal::Proved),
        ("regex/lineBehind", Feature::RegExp, Goal::Proved),
        ("regex/behindFault", Feature::RegExp, Goal::Refuted("behindFault: counterexample (\"ab\"), returned false, expected true, postcondition false")),
        ("regex/astralBehindFault", Feature::RegExp, Goal::Refuted("astralBehindFault: counterexample (\"𐀀x\"), returned true, expected false, postcondition false")),
        ("regex/stickyBehind", Feature::RegExpIndex, Goal::Proved),
        ("regex/globalBehind", Feature::RegExpIndex, Goal::Proved),
        ("regex/astralBehind", Feature::RegExpIndex, Goal::Proved),
        ("regex/indexBehindFault", Feature::RegExpIndex, Goal::Refuted("indexBehindFault: counterexample (\"\", 0), returned 0, postcondition false")),
        ("objects/graphMap", Feature::Graph, Goal::Proved),
        ("objects/graphMapAlias", Feature::Graph, Goal::Proved),
        ("objects/graphMapFlat", Feature::Graph, Goal::Proved),
        ("objects/graphMapChain", Feature::Graph, Goal::Proved),
        ("objects/graphMapFault", Feature::Graph, Goal::Refuted("duplicate: counterexample (1n), returned 2n, postcondition false")),
        ("async/deferredRaceChain", Feature::Deferred, Goal::Proved),
        ("async/deferredRaceFinally", Feature::Deferred, Goal::Proved),
        ("async/deferredRaceChainBroken", Feature::Deferred, Goal::Refuted("deferredRaceChainBroken: counterexample (0n), rejected with 1n, contract false")),
        ("async/deferredRaceChainPending", Feature::Deferred, Goal::Refuted("deferredRaceChainPending: counterexample (0n), promise remains pending forever")),
        ("async/queuedNext", Feature::AsyncQueue, Goal::Proved),
        ("async/queuedReturn", Feature::AsyncQueue, Goal::Proved),
        ("async/queuedThrow", Feature::AsyncQueue, Goal::Proved),
        ("async/queuedBroken", Feature::AsyncQueue, Goal::Refuted("queuedBroken: counterexample (0n), response[1] yielded 1n, expected returned 2n")),
        ("objects/graphEach", Feature::Graph, Goal::Proved),
        ("objects/graphEachLive", Feature::Graph, Goal::Proved),
        ("objects/graphEachRedirect", Feature::Graph, Goal::Proved),
        ("objects/graphEachChain", Feature::Graph, Goal::Proved),
        ("objects/graphEachFault", Feature::Graph, Goal::Refuted("sumLive: counterexample (1n), returned 3n, postcondition false")),
        ("objects/graphFold", Feature::Graph, Goal::Proved),
        ("objects/graphFoldRight", Feature::Graph, Goal::Proved),
        ("objects/graphFoldAlias", Feature::Graph, Goal::Proved),
        ("objects/graphFoldEmpty", Feature::Graph, Goal::Proved),
        ("objects/graphFoldFault", Feature::Graph, Goal::Refuted("weighted: counterexample (1n), returned 17n, postcondition false")),
        ("objects/graphFilter", Feature::Graph, Goal::Proved),
        ("objects/graphFilterNumbers", Feature::Graph, Goal::Proved),
        ("objects/graphFilterChain", Feature::Graph, Goal::Proved),
        ("objects/graphFilterEach", Feature::Graph, Goal::Proved),
        ("objects/graphFilterFault", Feature::Graph, Goal::Refuted("identicalFields: counterexample (1n), returned 1n, postcondition false")),
        ("objects/fluentSpec", Feature::Fluent, Goal::Proved),
        ("objects/fluentDirect", Feature::Fluent, Goal::Proved),
        ("objects/fluentFault", Feature::Fluent, Goal::Refuted("once: counterexample (1n), returned 3n, postcondition false")),
        ("async/queuedArithmetic", Feature::AsyncQueue, Goal::Proved),
        ("jsx/render", Feature::Jsx, Goal::Proved),
        ("jsx/broken", Feature::Jsx, Goal::Refuted("broken: counterexample (0n), returned 50n, postcondition false")),
        ("objects/enumSpec", Feature::Enum, Goal::Proved),
        ("objects/enumStrings", Feature::Enum, Goal::Proved),
        ("objects/enumSigned", Feature::Enum, Goal::Proved),
        ("objects/enumFault", Feature::Enum, Goal::Refuted("wrong: counterexample (1n), returned 2n, postcondition false")),
        ("jsx/unicode", Feature::Jsx, Goal::Proved),
        ("objects/enumConst", Feature::Enum, Goal::Proved),
        ("objects/enumConstSigned", Feature::Enum, Goal::Proved),
        ("objects/enumConstFault", Feature::Enum, Goal::Refuted("fee: counterexample (0n), returned 6n, postcondition false")),
        ("namespace/money", Feature::Namespace, Goal::Functions { count: 3, violations: &[] }),
        ("namespace/nested", Feature::Namespace, Goal::Functions { count: 5, violations: &[] }),
        ("namespace/dotted", Feature::Namespace, Goal::Functions { count: 2, violations: &[] }),
        ("namespace/privateFault", Feature::Namespace, Goal::Functions { count: 3, violations: &[(0, "Ledger.hidden: counterexample (0n, 1n), returned -1n, expected 0n")] }),
        ("namespace/mainFault", Feature::Namespace, Goal::Functions { count: 2, violations: &[(1, "main: counterexample (), returned 40n, expected 42n")] }),
        ("namespace/gridFault", Feature::Namespace, Goal::Functions { count: 2, violations: &[(1, "compare: counterexample (2n, 3n), returned 12n, expected 0n")] }),
        ("namespace/manyFaults", Feature::Namespace, Goal::Functions { count: 3, violations: &[(0, "Money.add: counterexample (0n, 0n), returned 1n, expected 0n"), (2, "main: counterexample (), returned 43n, expected 42n")] }),
        ("jsx/presence", Feature::Jsx, Goal::Proved),
        ("jsx/components", Feature::Jsx, Goal::Proved),
        ("jsx/nested", Feature::Jsx, Goal::Proved),
        ("jsx/componentsBroken", Feature::Jsx, Goal::Refuted("componentsBroken: counterexample (0n), returned 5n, postcondition false")),
        ("guards/typeGuards", Feature::TypeGuards, Goal::Functions { count: 11, violations: &[] }),
        ("guards/typeGuardsFault", Feature::TypeGuards, Goal::Functions { count: 8, violations: &[(0, "includesNull: counterexample (null), returned true, expected false"), (1, "missesFunctions: counterexample (() => {}), returned false, expected true"), (2, "missesEmpty: counterexample (\"\"), returned false, expected true"), (3, "missesNaN: counterexample (NaN), returned false, expected true"), (4, "missesNegativeZero: counterexample (-0), returned false, expected true"), (5, "missesInfinity: counterexample (Infinity), returned false, expected true"), (6, "includesZero: counterexample (0), returned true, expected false")] }),
        ("objects/assertNeverInput", Feature::AssertsType, Goal::Functions { count: 1, violations: &[] }),
        ("objects/assertAlwaysThrows", Feature::AssertsType, Goal::Functions { count: 2, violations: &[] }),
        ("objects/assertTruthyFault", Feature::AssertsType, Goal::Functions { count: 1, violations: &[(0, "assertPresent: counterexample (\"\"), returned normally, assertion false")] }),
        ("objects/assertObject", Feature::Asserts, Goal::Functions { count: 1, violations: &[] }),
        ("objects/assertTruthy", Feature::Asserts, Goal::Functions { count: 1, violations: &[] }),
        ("objects/assertGuard", Feature::Asserts, Goal::Functions { count: 2, violations: &[] }),
        ("objects/assertFault", Feature::Asserts, Goal::Functions { count: 1, violations: &[(0, "assertObject: counterexample (null), returned normally, assertion false")] }),
        ("objects/assertGuardFault", Feature::Asserts, Goal::Functions { count: 2, violations: &[(0, "isAmount: counterexample (0), returned false, expected true")] }),
        ("objects/assertBothFault", Feature::Asserts, Goal::Functions { count: 2, violations: &[(0, "isText: counterexample (0), returned true, expected false"), (1, "assertText: counterexample (0), returned normally, assertion false")] }),
        ("namespace/moneyMerge", Feature::Namespace, Goal::Functions { count: 3, violations: &[] }),
        ("namespace/nestedMerge", Feature::Namespace, Goal::Functions { count: 3, violations: &[] }),
        ("namespace/forwardMerge", Feature::Namespace, Goal::Functions { count: 4, violations: &[] }),
        ("namespace/classMerge", Feature::Namespace, Goal::Functions { count: 3, violations: &[] }),
        ("namespace/classMergeFault", Feature::Namespace, Goal::Functions { count: 3, violations: &[(0, "Rates.Discount.applyTo: counterexample (0n), returned -1n, expected -2n")] }),
        ("jsx/member", Feature::Jsx, Goal::Proved),
        ("jsx/flags", Feature::Jsx, Goal::Proved),
        ("jsx/attribute", Feature::Jsx, Goal::Proved),
        ("jsx/memberBroken", Feature::Jsx, Goal::Refuted("memberBroken: counterexample (0n), returned 5n, postcondition false")),
        ("commonjs/money", Feature::CommonJs, Goal::Functions { count: 2, violations: &[] }),
        ("commonjs/answer", Feature::CommonJs, Goal::Functions { count: 1, violations: &[] }),
        ("commonjs/member", Feature::CommonJs, Goal::Functions { count: 2, violations: &[] }),
        ("commonjs/subpath", Feature::CommonJs, Goal::Functions { count: 1, violations: &[] }),
        ("commonjs/classApi", Feature::CommonJs, Goal::Functions { count: 2, violations: &[] }),
        ("commonjs/hiddenFault", Feature::CommonJs, Goal::Functions { count: 3, violations: &[(0, "Ledger.hidden: counterexample (0n, 1n), returned -1n, expected 0n")] }),
        ("commonjs/tripleFault", Feature::CommonJs, Goal::Functions { count: 1, violations: &[(0, "triple: counterexample (1n), returned 2n, expected 3n")] }),
        ("jsx/contracts", Feature::JsxContracts, Goal::Functions { count: 3, violations: &[] }),
        ("jsx/contractsBroken", Feature::JsxContracts, Goal::Functions { count: 3, violations: &[(0, "Score: counterexample (1n), returned 5n, expected 6n")] }),
        ("jsx/contractsMixed", Feature::JsxContracts, Goal::Functions { count: 3, violations: &[(0, "Score: counterexample (1n), returned 5n, expected 6n"), (2, "render: counterexample (0n), returned 13n, expected 14n")] }),
        ("jsx/contractsUnusedBroken", Feature::JsxContracts, Goal::Functions { count: 3, violations: &[(1, "Shift: counterexample (0n), returned -5n, expected -1n")] }),
        ("umd/toolkit", Feature::Umd, Goal::Functions { count: 3, violations: &[] }),
        ("umd/equals", Feature::Umd, Goal::Functions { count: 2, violations: &[] }),
        ("umd/fault", Feature::Umd, Goal::Functions { count: 2, violations: &[(0, "quote: counterexample (1n), returned 3n, expected 2n")] }),
        ("imports/invoice", Feature::ImportTypes, Goal::Functions { count: 2, violations: &[] }),
        ("imports/fault", Feature::ImportTypes, Goal::Functions { count: 1, violations: &[(0, "price: counterexample (1n), returned 3n, expected 2n")] }),
        ("commonjs/project/app", Feature::CommonJsProject, Goal::Functions { count: 5, violations: &[] }),
        ("commonjs/project/bill", Feature::CommonJsProject, Goal::Functions { count: 3, violations: &[(0, "rates.ts.Billing.Tax.offset: counterexample (0n), returned -1n, expected 0n"), (2, "bill.ts.bill: counterexample (0n), returned 2n, expected 3n")] }),
        ("namespace/project/shop", Feature::NamespaceProject, Goal::Functions { count: 6, violations: &[] }),
        ("namespace/project/invoice", Feature::NamespaceProject, Goal::Functions { count: 3, violations: &[(0, "adjustments.ts.offset: counterexample (0n), returned -1n, expected 0n"), (2, "invoice.ts.total: counterexample (0n), returned 2n, expected 3n")] }),
        ("overloads/shadow", Feature::OverloadType, Goal::Functions { count: 5, violations: &[(2, "pick.3: counterexample (0), returned 0, outside the declared result type"), (3, "pick.4: counterexample (() => {}), returned () => {}, outside the declared result type")] }),
        ("overloads/route", Feature::Overload, Goal::Functions { count: 6, violations: &[] }),
        ("overloads/overlap", Feature::Overload, Goal::Functions { count: 5, violations: &[] }),
        ("overloads/fault", Feature::Overload, Goal::Functions { count: 7, violations: &[(0, "faulty.1: counterexample (\"\"), returned false, outside the declared result type"), (1, "faulty.2: counterexample (0n), returned \"zero\", outside the declared result type"), (2, "faulty.3: counterexample (() => {}), returned null, outside the declared result type"), (3, "faulty.4: counterexample (null), returned -7n, outside the declared result type")] }),
        ("jsx/componentBody", Feature::Jsx, Goal::Proved),
        ("jsx/bodyContracts", Feature::JsxContracts, Goal::Functions { count: 3, violations: &[] }),
        ("jsx/bodyContractsBroken", Feature::JsxContracts, Goal::Functions { count: 3, violations: &[(1, "Shift: counterexample (0n), returned -8n, expected -5n"), (2, "render: counterexample (0n), returned 10n, expected 13n")] }),
        ("scripts/inherited", Feature::With, Goal::Functions { count: 1, violations: &[] }),
        ("scripts/blocked", Feature::With, Goal::Functions { count: 1, violations: &[] }),
        ("scripts/absent", Feature::With, Goal::Functions { count: 1, violations: &[] }),
        ("scripts/wrongOuter", Feature::With, Goal::Functions { count: 1, violations: &[(0, "wrongOuter: counterexample (1n), returned 2n, expected 1n")] }),
        ("jsx/reducer", Feature::Jsx, Goal::Proved),
        ("jsx/reducerContracts", Feature::JsxContracts, Goal::Functions { count: 3, violations: &[] }),
        ("generics/emptyDomain", Feature::GenericModuleType, Goal::Functions { count: 5, violations: &[] }),
        ("generics/emptyForward", Feature::GenericCall, Goal::Functions { count: 3, violations: &[] }),
        ("generics/generic", Feature::Generic, Goal::Functions { count: 4, violations: &[] }),
        ("generics/genericFault", Feature::Generic, Goal::Functions { count: 5, violations: &[(0, "overwrite: counterexample (0n), type parameter = singleton(0n), returned 1n, outside the declared result type"), (1, "replace: counterexample (\"b\"), type parameter = singleton(\"b\"), returned \"a\", outside the declared result type"), (2, "forge: counterexample ({}), type parameter = singleton({}), returned 0n, outside the declared result type"), (3, "forget: counterexample (undefined), type parameter = never, returned undefined, outside the declared result type")] }),
        ("generics/returnType", Feature::GenericType, Goal::Functions { count: 3, violations: &[] }),
        ("generics/falseType", Feature::GenericType, Goal::Functions { count: 2, violations: &[(0, "changed: counterexample (0n), type parameter = singleton(0n), returned 1n, outside the declared result type")] }),
        ("types/sequenceUtilities", Feature::TypeLevel, Goal::Functions { count: 13, violations: &[] }),
        ("types/sequenceUtilitiesFault", Feature::TypeLevel, Goal::Functions { count: 5, violations: &[(0, "check_frozen: inferred readonly 1[], expected 1[], readonly 1[] is not assignable to 1[]"), (1, "check_required: inferred 1, expected 1 | undefined, undefined is not assignable to 1"), (2, "check_tuple: inferred 1 | undefined, expected 1, undefined is not assignable to 1"), (4, "Values<never>: inferred undefined, expected never, undefined is not assignable to never")] }),
        ("types/sequenceUtilitiesShadow", Feature::TypeLevel, Goal::Functions { count: 4, violations: &[] }),
        ("types/sequenceIndex", Feature::TypeLevel, Goal::Functions { count: 18, violations: &[] }),
        ("types/sequenceIndexFault", Feature::TypeLevel, Goal::Functions { count: 6, violations: &[(0, "check_slot: inferred \"left\", expected \"right\", \"left\" is not assignable to \"right\""), (1, "check_bounds: inferred 2, expected number, number is not assignable to 2"), (2, "check_array: inferred bigint, expected bigint | undefined, undefined is not assignable to bigint"), (3, "check_never: inferred \"left\" | 2, expected never, \"left\" is not assignable to never"), (5, "Column<1>: inferred 2, expected 1, 2 is not assignable to 1")] }),
        ("types/stringMapping", Feature::TypeLevel, Goal::Functions { count: 14, violations: &[] }),
        ("types/stringMappingFault", Feature::TypeLevel, Goal::Functions { count: 6, violations: &[(0, "check_first: inferred \"UserID\", expected \"USERID\", \"UserID\" is not assignable to \"USERID\""), (2, "check_expand: inferred \"SS\", expected \"\\u1E9E\", \"SS\" is not assignable to \"\\u1E9E\""), (3, "check_dot: inferred \"i\\u0307\", expected \"i\", \"i\\u0307\" is not assignable to \"i\""), (4, "check_tail: inferred \"aBC\", expected \"abc\", \"aBC\" is not assignable to \"abc\""), (5, "Title<\"b\">: inferred \"B\", expected \"b\", \"B\" is not assignable to \"b\"")] }),
        ("types/stringMappingShadow", Feature::TypeLevel, Goal::Functions { count: 5, violations: &[] }),
        ("types/conditional", Feature::TypeLevel, Goal::Functions { count: 8, violations: &[] }),
        ("types/conditionalFault", Feature::TypeLevel, Goal::Functions { count: 4, violations: &[(0, "check_elements: inferred \"id\" | 5n, expected \"id\", 5n is not assignable to \"id\""), (2, "Joined<\"x\" | \"y\">: inferred 2, expected 1 | 2, 1 is not assignable to 2"), (3, "check_widening: inferred \"narrow\", expected string, string is not assignable to \"narrow\"")] }),
        ("types/templateSplit", Feature::TypeLevel, Goal::Functions { count: 16, violations: &[] }),
        ("types/templateSplitFault", Feature::TypeLevel, Goal::Functions { count: 6, violations: &[(0, "check_late: inferred [\"a\", \"b/c\"], expected [\"a/b\", \"c\"], [\"a\", \"b/c\"] is not assignable to [\"a/b\", \"c\"]"), (1, "check_first: inferred \"\\uD83D\\uDCE6\", expected \"\\uD83D\", \"\\uD83D\\uDCE6\" is not assignable to \"\\uD83D\""), (2, "check_merge: inferred \"a\" | \"b\", expected \"a\", \"b\" is not assignable to \"a\""), (3, "check_empty: inferred false, expected \"\", false is not assignable to \"\""), (5, "Last<\"x/y/z\">: inferred \"y/z\", expected \"z\", \"y/z\" is not assignable to \"z\"")] }),
        ("types/template", Feature::TypeLevel, Goal::Functions { count: 8, violations: &[] }),
        ("types/templateFault", Feature::TypeLevel, Goal::Functions { count: 3, violations: &[(0, "check_actual: inferred \"id\" | \"\\uD83D\\uDCE6\", expected \"id\", \"\\uD83D\\uDCE6\" is not assignable to \"id\""), (2, "Tag<\"name\">: inferred \"on:name!\", expected \"on:name\", \"on:name!\" is not assignable to \"on:name\"")] }),
        ("variance/valid", Feature::Variance, Goal::Functions { count: 7, violations: &[] }),
        ("variance/nested", Feature::Variance, Goal::Functions { count: 2, violations: &[] }),
        ("variance/methods", Feature::Variance, Goal::Functions { count: 6, violations: &[] }),
        ("variance/broken", Feature::Variance, Goal::Functions { count: 4, violations: &[(0, "BadSink: counterexample for out T, substitution string -> string | number violates assignability"), (1, "BadSource: counterexample for in T, substitution string | number -> string violates assignability"), (3, "BadNested: counterexample for in T, substitution string | number -> string violates assignability")] }),
        ("variance/methodsBroken", Feature::Variance, Goal::Functions { count: 5, violations: &[(1, "BadField: counterexample for out T, substitution string -> string | number violates assignability"), (2, "BadResult: counterexample for in T, substitution string | number -> string violates assignability"), (3, "BadMixed: counterexample for out Value, substitution string -> string | number violates assignability"), (4, "BadCallback: counterexample for in T, substitution string | number -> string violates assignability")] }),
        ("types/tupleInference", Feature::TypeLevel, Goal::Functions { count: 16, violations: &[] }),
        ("types/tupleInferenceFault", Feature::TypeLevel, Goal::Functions { count: 4, violations: &[(0, "check_readonly: inferred \"blocked\", expected 1, \"blocked\" is not assignable to 1"), (2, "check_mismatch: inferred [2, 3], expected readonly [2, 3], readonly [2, 3] is not assignable to [2, 3]"), (3, "Take<\"y\">: inferred \"y\", expected never, \"y\" is not assignable to never")] }),
        ("generics/choose", Feature::GenericPair, Goal::Functions { count: 5, violations: &[] }),
        ("generics/chooseFault", Feature::GenericPair, Goal::Functions { count: 4, violations: &[(0, "swapped: counterexample (\"a\", \"b\"), type parameters = (singleton(\"a\"), singleton(\"b\")), returned \"b\", outside the declared result type"), (1, "lost: counterexample (undefined, \"\"), type parameters = (never, singleton(\"\")), returned \"\", outside the declared result type"), (2, "overlap: counterexample (0n, -1n), type parameters = (singleton(0n), singleton(-1n)), returned 0n, outside the declared result type")] }),
        ("generics/pairType", Feature::GenericPairType, Goal::Functions { count: 2, violations: &[] }),
        ("generics/pairTypeFault", Feature::GenericPairType, Goal::Functions { count: 2, violations: &[(1, "second: counterexample (\"a\", \"b\"), type parameters = (singleton(\"a\"), singleton(\"b\")), returned \"b\", outside the declared result type")] }),
        ("types/optionalAssignment", Feature::TypeLevel, Goal::Functions { count: 7, violations: &[] }),
        ("types/optionalAssignmentFault", Feature::TypeLevel, Goal::Functions { count: 6, violations: &[(0, "check_disjoint: inferred { \"x\"?: 1 }, expected { \"y\"?: 2 }, { \"x\"?: 1 } is not assignable to { \"y\"?: 2 }"), (1, "check_overlap: inferred { \"x\": 1 }, expected { \"x\"?: 1; \"y\"?: 2 }, { \"x\"?: 1; \"y\"?: 2 } is not assignable to { \"x\": 1 }"), (2, "check_required: inferred { \"x\"?: 1 }, expected { \"x\"?: 1; \"y\": 2 }, { \"x\"?: 1 } is not assignable to { \"x\"?: 1; \"y\": 2 }"), (3, "check_undefined: inferred { \"x\"?: undefined }, expected { \"x\"?: 1; \"y\"?: 2 }, { \"x\"?: 1; \"y\"?: 2 } is not assignable to { \"x\"?: undefined }"), (5, "View<\"y\">: inferred { \"id\": \"y\"; \"note\"?: 1 }, expected { \"id\": never; \"tag\"?: 2 }, { \"id\": \"y\"; \"note\"?: 1 } is not assignable to { \"id\": never; \"tag\"?: 2 }")] }),
        ("types/optionalConditions", Feature::TypeLevel, Goal::Functions { count: 15, violations: &[] }),
        ("types/optionalConditionsFault", Feature::TypeLevel, Goal::Functions { count: 6, violations: &[(0, "check_disjoint: inferred false, expected true, false is not assignable to true"), (1, "check_bridge: inferred true, expected false, true is not assignable to false"), (2, "check_extract: inferred 1, expected 2, 1 is not assignable to 2"), (4, "check_keys: inferred \"x\", expected never, \"x\" is not assignable to never"), (5, "Single<never>: inferred \"yes\", expected never, \"yes\" is not assignable to never")] }),
        ("types/functionUtilities", Feature::TypeLevel, Goal::Functions { count: 11, violations: &[] }),
        ("types/functionUtilitiesFault", Feature::TypeLevel, Goal::Functions { count: 6, violations: &[(0, "check_order: inferred [1, false | true], expected [false | true, 1], [1, false | true] is not assignable to [false | true, 1]"), (1, "check_readonly: inferred [1, false | true], expected readonly [1, false | true], readonly [1, false | true] is not assignable to [1, false | true]"), (2, "check_r: inferred \"ok\", expected \"ok\" | \"missing\", \"missing\" is not assignable to \"ok\""), (3, "check_count: inferred 2, expected 1, 2 is not assignable to 1"), (5, "Result: inferred \"ok\", expected \"missing\", \"ok\" is not assignable to \"missing\"")] }),
        ("types/typeQuery", Feature::TypeLevel, Goal::Functions { count: 12, violations: &[] }),
        ("types/typeQueryFault", Feature::TypeLevel, Goal::Functions { count: 6, violations: &[(0, "check_widening: inferred \"safe\", expected string, string is not assignable to \"safe\""), (1, "check_mutable: inferred readonly [\"left\", \"right\"], expected [\"left\", \"right\"], readonly [\"left\", \"right\"] is not assignable to [\"left\", \"right\"]"), (2, "check_slot: inferred \"left\", expected \"right\", \"left\" is not assignable to \"right\""), (3, "check_length: inferred 2, expected 1, 2 is not assignable to 1"), (5, "check_element: inferred \"left\" | \"right\", expected \"left\", \"right\" is not assignable to \"left\"")] }),
        ("types/records", Feature::TypeLevel, Goal::Functions { count: 12, violations: &[] }),
        ("types/recordsFault", Feature::TypeLevel, Goal::Functions { count: 4, violations: &[(0, "check_common: inferred \"id\", expected \"id\" | \"left\", \"left\" is not assignable to \"id\""), (2, "check_extra: inferred { readonly \"id\": 1; \"left\": \"a\" }, expected { \"id\": number }, { \"id\": number } is not assignable to { readonly \"id\": 1; \"left\": \"a\" }"), (3, "Field<\"retries\">: inferred 0 | 1, expected 0, 1 is not assignable to 0")] }),
        ("types/mapped", Feature::TypeLevel, Goal::Functions { count: 11, violations: &[] }),
        ("types/mappedFault", Feature::TypeLevel, Goal::Functions { count: 4, violations: &[(0, "check_optional: inferred { \"id\"?: 1 }, expected { \"id\": 1 | undefined }, { \"id\"?: 1 } is not assignable to { \"id\": 1 | undefined }"), (2, "check_union: inferred \"kind\" | \"left\" | \"right\", expected \"kind\", \"left\" is not assignable to \"kind\""), (3, "Flag<\"b\">: inferred { \"a\": false; \"b\": true }, expected { \"a\": false; \"b\": false }, { \"a\": false; \"b\": true } is not assignable to { \"a\": false; \"b\": false }")] }),
        ("types/objectInference", Feature::TypeLevel, Goal::Functions { count: 14, violations: &[] }),
        ("types/objectInferenceFault", Feature::TypeLevel, Goal::Functions { count: 4, violations: &[(0, "check_locked: inferred \"missing\", expected 1, \"missing\" is not assignable to 1"), (2, "check_repeat: inferred 1 | 2, expected 1, 2 is not assignable to 1"), (3, "Unbox<\"y\">: inferred \"y\", expected never, \"y\" is not assignable to never")] }),
        ("types/remap", Feature::TypeLevel, Goal::Functions { count: 11, violations: &[] }),
        ("types/remapFault", Feature::TypeLevel, Goal::Functions { count: 4, violations: &[(0, "check_collision: inferred false, expected false | true, true is not assignable to false"), (2, "check_filtered: inferred \"a\", expected \"a\" | \"b\", \"b\" is not assignable to \"a\""), (3, "Show<\"b\">: inferred \"b\", expected never, \"b\" is not assignable to never")] }),
        ("types/utilities", Feature::TypeLevel, Goal::Functions { count: 13, violations: &[] }),
        ("types/utilitiesFault", Feature::TypeLevel, Goal::Functions { count: 5, violations: &[(0, "check_union: inferred false, expected false | true, true is not assignable to false"), (1, "check_restored: inferred 1, expected 1 | undefined, undefined is not assignable to 1"), (3, "check_broad: inferred string, expected never, string is not assignable to never"), (4, "Present<undefined>: inferred never, expected undefined, undefined is not assignable to never")] }),
        ("types/utilitiesShadow", Feature::TypeLevel, Goal::Functions { count: 4, violations: &[] }),
        ("generics/mixed", Feature::GenericModule, Goal::Functions { count: 4, violations: &[] }),
        ("generics/mixedFault", Feature::GenericModule, Goal::Functions { count: 4, violations: &[(0, "swapped: counterexample (\"a\", \"b\"), type parameters = (singleton(\"a\"), singleton(\"b\")), returned \"b\", outside the declared result type"), (1, "overwrite: counterexample (0n), type parameter = singleton(0n), returned 1n, outside the declared result type")] }),
        ("generics/signedZero", Feature::GenericCallType, Goal::Functions { count: 3, violations: &[(0, "forwarded: counterexample (-0), type parameter = singleton(-0) (signed zeros are distinct in the Lean model), returned 0, outside the declared result type"), (1, "stabilize: counterexample (-0), type parameter = singleton(-0) (signed zeros are distinct in the Lean model), returned 0, outside the declared result type")] }),
        ("generics/calls", Feature::GenericCall, Goal::Functions { count: 5, violations: &[] }),
        ("generics/callsFault", Feature::GenericCall, Goal::Functions { count: 5, violations: &[(0, "through: counterexample (0n), type parameter = singleton(0n), returned 1n, outside the declared result type"), (1, "forged: counterexample (0n), type parameter = singleton(0n), returned 1n, outside the declared result type"), (2, "wrap: counterexample (0n), type parameter = singleton(0n), returned 1n, outside the declared result type")] }),
        ("arrays/arrayRead", Feature::ArrayRead, Goal::Proved),
        ("arrays/arrayLast", Feature::ArrayRead, Goal::Proved),
        ("arrays/arrayLength", Feature::ArrayRead, Goal::Proved),
        ("arrays/arrayReadFault", Feature::ArrayRead, Goal::Refuted("relative: counterexample ([0n, 1n, 2n], -2), returned 1n, postcondition false")),
        ("arrays/arrayBoundsFault", Feature::ArrayRead, Goal::Refuted("head: counterexample ([]), returned undefined, out of bounds in implementation")),
        ("arrays/arraySpecFault", Feature::ArrayRead, Goal::Refuted("first: counterexample ([]), returned undefined, out of bounds in contract")),
        ("objects/proxySpec", Feature::ProxySpec, Goal::Proved),
        ("objects/proxySpecFault", Feature::ProxySpec, Goal::Refuted("adjust: counterexample ({x: 2n, y: 2n}, 1n), frozenX true, writableY true, threw TypeError, after {x: 2n, y: 3n}, calls set, postcondition false")),
        ("objects/classSpec", Feature::ClassSpec, Goal::Proved),
        ("objects/classSpecFault", Feature::ClassSpec, Goal::Refuted("adjust: counterexample (-1000000000000000000000004n), returned -1000000000000000000000001n, base -1000000000000000000000002n, child 1n, calls child.get,base.get,child.set,base.set,child.get,base.get, postcondition false")),
        ("async/yieldsEmpty", Feature::Yields, Goal::Refuted("values: counterexample (0n), no legal request history yields a value")),
        ("async/asyncYieldsEmpty", Feature::AsyncYields, Goal::Refuted("values: counterexample (0n), no legal request history yields a value")),
        ("async/asyncYields", Feature::AsyncYields, Goal::Proved),
        ("async/asyncYieldsBroken", Feature::AsyncYields, Goal::Refuted("values: counterexample (-2n), yielded [-2n, -1n, 4n], yield condition false for 4n")),
        ("async/yields", Feature::Yields, Goal::Proved),
        ("async/yieldsBroken", Feature::Yields, Goal::Refuted("values: counterexample (-2n), yielded [-2n, -1n, 4n], yield condition false for 4n")),
        ("objects/keys", Feature::CollectionSpec, Goal::Proved),
        ("objects/values", Feature::CollectionSpec, Goal::Proved),
        ("objects/entries", Feature::CollectionSpec, Goal::Proved),
        ("objects/ownKeys", Feature::CollectionSpec, Goal::Proved),
        ("objects/inheritedKeys", Feature::CollectionSpec, Goal::Proved),
        ("objects/spread", Feature::CollectionSpec, Goal::Proved),
        ("objects/ownKeysFault", Feature::CollectionSpec, Goal::Refuted("fault: counterexample (Object.keys length 0, Reflect.ownKeys length 1), result length 1, postcondition false")),
        ("control/forOf", Feature::ForOf, Goal::Proved),
        ("control/forOfProduct", Feature::ForOf, Goal::Proved),
        ("control/forOfFault", Feature::ForOf, Goal::Refuted("truncated: counterexample ([0n, 1n]), returned 0n, postcondition false")),
        ("control/for", Feature::Loop, Goal::Proved),
        ("control/switch", Feature::Loop, Goal::Proved),
        ("control/switchLoop", Feature::Loop, Goal::Proved),
        ("control/catchFinally", Feature::Loop, Goal::Proved),
        ("control/throwFault", Feature::Loop, Goal::Refuted("checked: counterexample (-1n), threw 7n")),
        ("control/doWhile", Feature::Loop, Goal::Proved),
        ("control/while", Feature::Loop, Goal::Proved),
        ("control/loopFault", Feature::Loop, Goal::Refuted("misplaced: counterexample (3n), returned 2n, postcondition false")),
        ("objects/destructuring", Feature::Destructure, Goal::Proved),
        ("objects/destructuringFault", Feature::Destructure, Goal::Refuted("twice: counterexample (1n), returned 2n, postcondition false")),
        ("async/await", Feature::Async, Goal::Proved),
        ("async/returnAwait", Feature::AsyncChain, Goal::Proved),
        ("async/returnBare", Feature::AsyncChain, Goal::Refuted("use: counterexample (-1n), rejected with 1n")),
        ("async/recover", Feature::Async, Goal::Proved),
        ("async/broken", Feature::Async, minus_one),
        ("async/reject", Feature::Async, Goal::Refuted("normalize: counterexample (-18446744073709551617n), rejected with -18446744073709551617n")),
        ("async/then", Feature::Promise, Goal::Proved),
        ("async/finally", Feature::Promise, Goal::Proved),
        ("async/finallyBroken", Feature::Promise, Goal::Refuted("reset: counterexample (1n), fulfilled with 1n, postcondition false")),
        ("async/thenBroken", Feature::Promise, minus_one),
        ("async/thenReject", Feature::Promise, Goal::Refuted("check: counterexample (340282366920938463463374607431768211457n), rejected with -340282366920938463463374607431768211457n")),
    ] {
        cases.push(Case::module(name, Suite::Operation(feature, expected)));
    }
    for &(name, reason) in catalog::UNSUPPORTED {
        cases.push(Case {
            id: format!("unsupported/{name}"),
            path: format!("harness/unsupported/{name}.ts"),
            suite: Suite::Unsupported(reason),
        });
    }
    for &name in catalog::PROBES {
        cases.push(Case {
            id: format!("syntax/{name}"),
            path: format!("harness/syntax/{name}"),
            suite: Suite::Probe,
        });
    }
    cases
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Filter {
    Pure,
    PureText,
    TypeLevel,
}

impl Filter {
    fn includes(self, case: &Case) -> bool {
        match self {
            Self::TypeLevel => matches!(case.suite, Suite::Operation(f, _) if f.type_only()),
            Self::PureText => {
                matches!(case.suite, Suite::Contract(..)) && catalog::pure_text(&case.id)
            }
            Self::Pure => match case.suite {
                Suite::Contract(..) => catalog::pure(&case.id),
                Suite::Project(goal) => catalog::pure_project(goal.name),
                _ => false,
            },
        }
    }
}

#[derive(Debug)]
struct Options {
    filter: Option<Filter>,
    stage: Stage,
    ids: BTreeSet<String>,
    repeat: usize,
    jobs: usize,
    json: bool,
    strict: bool,
    baseline: Option<PathBuf>,
}

pub(crate) fn worker_count(count: &std::ffi::OsStr) -> Result<usize> {
    let n = count
        .to_str()
        .ok_or("invalid worker count")?
        .parse::<usize>()?;
    if !(1..=64).contains(&n) {
        return Err("expected --jobs 1..64".into());
    }
    Ok(n)
}

impl Options {
    fn parse(mut args: &[OsString]) -> Result<Self> {
        let mut stage = Stage::Verify;
        let mut filter = None;
        let mut ids = BTreeSet::new();
        let mut repeat = None;
        let mut jobs = None;
        let mut json = false;
        let mut strict = false;
        let mut baseline = None;
        while !args.is_empty() {
            match args {
                [flag, rest @ ..] if flag == "--type-level" && filter.is_none() => {
                    filter = Some(Filter::TypeLevel);
                    args = rest;
                }
                [flag, rest @ ..] if flag == "--pure-text" && filter.is_none() => {
                    filter = Some(Filter::PureText);
                    args = rest;
                }
                [flag, rest @ ..] if flag == "--pure" && filter.is_none() => {
                    filter = Some(Filter::Pure);
                    args = rest;
                }
                [flag, rest @ ..] if flag == "--strict" && !strict => {
                    strict = true;
                    args = rest;
                }
                [flag, rest @ ..] if flag == "--json" && !json => {
                    json = true;
                    args = rest;
                }
                [flag, path, rest @ ..] if flag == "--baseline" && baseline.is_none() => {
                    baseline = Some(PathBuf::from(path));
                    args = rest;
                }
                [flag, id, rest @ ..] if flag == "--case" => {
                    if !ids.insert(id.to_str().ok_or("invalid case name")?.to_owned()) {
                        return Err("duplicate case, use --repeat N instead".into());
                    }
                    args = rest;
                }
                [flag, count, rest @ ..] if flag == "--jobs" && jobs.is_none() => {
                    jobs = Some(worker_count(count)?);
                    args = rest;
                }
                [flag, times, rest @ ..] if flag == "--repeat" && repeat.is_none() => {
                    let n = times
                        .to_str()
                        .ok_or("invalid repeat count")?
                        .parse::<usize>()?;
                    if !(1..=1000).contains(&n) {
                        return Err("expected --repeat 1..1000".into());
                    }
                    repeat = Some(n);
                    args = rest;
                }
                [flag, rest @ ..] if stage == Stage::Verify => {
                    stage = match flag.to_str() {
                        Some("--syntax") => Stage::Syntax,
                        Some("--types") => Stage::Types,
                        Some("--node") => Stage::Node,
                        _ => return Err(USAGE.into()),
                    };
                    args = rest;
                }
                _ => return Err(USAGE.into()),
            }
        }
        if strict && stage != Stage::Node {
            return Err("--strict requires --node".into());
        }
        Ok(Self {
            filter,
            stage,
            strict,
            ids,
            repeat: repeat.unwrap_or(1),
            jobs: jobs.unwrap_or(1),
            json,
            baseline,
        })
    }
    fn select(&self) -> Result<Vec<Case>> {
        let mut cases = registry(self.stage);
        if let Some(filter) = self.filter {
            cases.retain(|case| filter.includes(case));
        }
        let mut seen = BTreeSet::new();
        for case in &cases {
            if !seen.insert(case.id.clone()) {
                return Err(format!("duplicate fixture {}", case.id).into());
            }
        }
        if !self.ids.is_empty() {
            if let Some(id) = self.ids.difference(&seen).next() {
                return Err(format!("unregistered case {id:?} in {:?} lane", self.stage).into());
            }
            cases.retain(|c| self.ids.contains(&c.id));
        }
        if cases.is_empty() {
            return Err("empty harness selection".into());
        }
        Ok(cases)
    }
}

#[derive(Default)]
struct Row {
    seen: syntax::Seen,
    result: Observed,
    fingerprint: String,
    elapsed_us: u64,
    lean: lean_time::Times,
    error: Option<String>,
}

struct Sample<'a> {
    case: &'a Case,
    iteration: usize,
    row: Row,
}

fn measure_one<'a>(run: &Run<'_>, case: &'a Case, iteration: usize, repeat: usize) -> Sample<'a> {
    if run.verbose {
        println!("Verifying {}", case.path);
    }
    let mut row = Row::default();
    let started = Instant::now();
    let (result, lean) = lean_time::measure(|| run.check(case, &mut row));
    row.lean = lean;
    row.elapsed_us = micros(started);
    if let Err(error) = result {
        row.error = Some(error.to_string());
        eprintln!("{}: {error}", case.path);
    } else if run.verbose && matches!(case.suite, Suite::Effect { .. }) {
        println!(
            "{}: {} verified, {} refuted",
            case.path, row.result.proved, row.result.refuted
        );
    } else if !run.verbose
        && matches!(run.stage, Stage::Verify | Stage::Node)
        && !matches!(case.suite, Suite::Probe)
    {
        eprintln!(
            "{iteration}/{repeat} {} {} {:.3}s",
            case.id,
            row.result.status,
            row.elapsed_us as f64 / 1e6
        );
    }
    Sample {
        case,
        iteration,
        row,
    }
}

fn measure<'a>(run: &Run<'_>, cases: &'a [Case], repeat: usize) -> Vec<Sample<'a>> {
    let mut rows = Vec::new();
    for iteration in 1..=repeat {
        for case in cases {
            rows.push(measure_one(run, case, iteration, repeat));
        }
    }
    rows
}

// The parent directory is private and contains only the just-built library
// and, in the differential lane, fixed Lean entry points. Writable inputs,
// probes, compiler outputs and certificates never cross worker boundaries.
fn worker_dirs(work: &Path, count: usize) -> Result<Vec<PathBuf>> {
    let modules = std::fs::read_dir(work)?.collect::<std::io::Result<Vec<_>>>()?;
    let mut workers = Vec::with_capacity(count);
    for id in 0..count {
        let dir = work.join(format!("worker-{id}"));
        std::fs::create_dir(&dir)?;
        for file in &modules {
            let from = file.path();
            let to = dir.join(file.file_name());
            if !file.file_type()?.is_file() {
                return Err("unexpected item in private Lean build".into());
            }
            // Only the immutable compiled library is shared.
            if !from.extension().is_some_and(|ext| ext == "olean")
                || std::fs::hard_link(&from, &to).is_err()
            {
                std::fs::copy(from, to)?;
            }
        }
        workers.push(dir);
    }
    Ok(workers)
}

// Dynamic scheduling with ordered results. Do not let different completion
// times change input order or which files contribute to a measurement.
pub(crate) fn ordered<'a, T: Sync, U: Send>(
    workers: &[PathBuf],
    items: &'a [T],
    check: impl Fn(&Path, &'a T) -> U + Sync,
) -> Result<Vec<U>> {
    use std::{
        sync::atomic::{AtomicUsize, Ordering},
        thread,
    };
    if let [work] = workers {
        return Ok(items.iter().map(|item| check(work, item)).collect());
    }
    let next = AtomicUsize::new(0);
    let mut round = thread::scope(|scope| -> Result<Vec<_>> {
        let mut handles = Vec::new();
        for work in workers {
            let next = &next;
            let check = &check;
            handles.push(thread::Builder::new().spawn_scoped(scope, move || {
                let mut measured = Vec::new();
                loop {
                    let id = next.fetch_add(1, Ordering::Relaxed);
                    let Some(item) = items.get(id) else { break };
                    measured.push((id, check(work, item)));
                }
                measured
            })?);
        }
        let mut round = Vec::with_capacity(items.len());
        for handle in handles {
            round.extend(handle.join().map_err(|_| "verification worker panicked")?);
        }
        Ok(round)
    })?;
    round.sort_unstable_by_key(|(id, _)| *id);
    if round.len() != items.len() {
        return Err("incomplete verification batch".into());
    }
    Ok(round.into_iter().map(|(_, sample)| sample).collect())
}

fn parallel<'a>(
    run: &Run<'_>,
    cases: &'a [Case],
    repeat: usize,
    jobs: usize,
) -> Result<Vec<Sample<'a>>> {
    let workers = worker_dirs(run.work, jobs.min(cases.len()))?;
    let mut rows = Vec::with_capacity(cases.len() * repeat);
    for iteration in 1..=repeat {
        rows.extend(ordered(&workers, cases, |work, case| {
            measure_one(&Run { work, ..*run }, case, iteration, repeat)
        })?);
    }
    Ok(rows)
}

// Keep the default serial path for development. Fresh modules and batched
// modules use the same isolation and ordering rules when jobs are requested.
fn measure_cases<'a>(
    run: &Run<'_>,
    cases: &'a [Case],
    repeat: usize,
    jobs: usize,
) -> Result<Vec<Sample<'a>>> {
    if jobs == 1 {
        Ok(measure(run, cases, repeat))
    } else {
        parallel(run, cases, repeat, jobs)
    }
}

// --check also runs the compiler matrices, equivalence and refinement pairs.
// Its program expectations use exactly the same witnesses and counts.
pub(crate) fn check_all(work: &Path, proofs: &Path, reference: &Path, jobs: usize) -> Result<()> {
    let run = Run {
        work,
        proofs,
        reference,
        stage: Stage::Verify,
        verbose: true,
        model: crate::proof::Model::FreshModules,
    };
    let cases = registry(run.stage);
    let rows = measure_cases(&run, &cases, 1, jobs)?;
    let mut totals = report::Totals::default();
    for s in &rows {
        if matches!(s.case.suite, Suite::Contract(..)) {
            totals.include(&s.row.result);
        }
    }
    println!(
        "Direct source contracts: {}, proved: {}, counterexamples: {}",
        totals.proved + totals.refuted,
        totals.proved,
        totals.refuted
    );
    println!(
        "Specifications checked for uniqueness: {} unique, {} ambiguous",
        totals.quality - totals.ambiguous,
        totals.ambiguous
    );
    println!(
        "Specifications checked for totality: {} total, {} faults",
        totals.quality - totals.partial,
        totals.partial
    );
    let bad: Vec<_> = rows
        .iter()
        .filter(|r| r.row.error.is_some())
        .map(|r| r.case.id.as_str())
        .collect();
    if !bad.is_empty() {
        return Err(format!("verification failed for {}", bad.join(", ")).into());
    }
    Ok(())
}

fn collect(opts: &Options) -> Result<serde_json::Value> {
    let cases = opts.select()?;
    let baseline = opts
        .baseline
        .as_ref()
        .map(|p| -> Result<serde_json::Value> { Ok(serde_json::from_slice(&std::fs::read(p)?)?) })
        .transpose()?;
    let temp = tempfile::tempdir()?;
    let work = temp.path().canonicalize()?;
    let proofs = ROOT.join("proofs");
    let reference = ROOT.join("target/typescript7/bin/tsc");
    let run = Run {
        work: &work,
        proofs: &proofs,
        reference: &reference,
        stage: opts.stage,
        verbose: false,
        model: crate::proof::Model::Batch,
    };
    let cold = if opts.stage == Stage::Node {
        let start = Instant::now();
        crate::compare::compile_differential(
            &work,
            &proofs,
            cases.iter().filter_map(|c| match c.suite {
                Suite::Node(entry, ..) => Some(entry),
                _ => None,
            }),
        )?;
        Some(micros(start))
    } else if opts.stage == Stage::Verify && cases.iter().any(|case| case.suite.uses_lean()) {
        eprintln!("Building fresh Lean modules");
        let start = Instant::now();
        let mut groups = Groups::default();
        for case in &cases {
            match case.suite {
                Suite::Contract(..) => {
                    groups.contracts = true;
                    groups.runtime |= catalog::runtime(&case.id);
                }
                Suite::Project(_) => {
                    groups.contracts = true;
                    groups.runtime = true;
                }
                Suite::Operation(f, _) => {
                    groups.readers.insert(f.model().to_owned());
                }
                Suite::Effect { heap: true, .. } => groups.objects = true,
                Suite::Effect { heap: false, .. } => groups.state = true,
                _ => {}
            }
        }
        groups.prepare(&work)?;
        Some(micros(start))
    } else {
        None
    };
    let start = Instant::now();
    let rows = measure_cases(&run, &cases, opts.repeat, opts.jobs)?;
    report::build(opts, &rows, cold, micros(start), baseline.as_ref())
}

pub(crate) fn run(args: &[OsString]) -> Result<ExitCode> {
    let result = Options::parse(args).and_then(|opts| collect(&opts).map(|r| (opts.json, r)));
    let (json, report) = match result {
        Ok(value) => value,
        Err(error) => {
            // No complete batch is available. Avoid a misleading zero-claim run
            // while still giving CI one parseable object on stdout.
            if args.iter().any(|arg| arg == "--json") {
                let failed = serde_json::json!({
                    "schema":report::SCHEMA,
                    "ok":false,
                    "failures":1,
                    "error":error.to_string(),
                });
                println!("{failed}");
            }
            return Err(error);
        }
    };
    if json {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        report::print(&report);
    }
    Ok(if report["ok"] == true {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

#[cfg(test)]
mod tests;
