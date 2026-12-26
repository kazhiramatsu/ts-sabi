//! One set of expected verdicts for the full check and the focused harness.
use crate::Mode;
use std::process::ExitCode;

#[derive(Clone, Copy, Debug)]
pub(super) enum Expected {
    // Exact counts of ambiguous and partial postconditions, respectively.
    Specifications(usize, usize),
    Violations(usize),
}

impl Expected {
    pub(super) fn mode(self) -> Mode {
        match self {
            Self::Specifications(..) => Mode::Exact,
            _ => Mode::Source,
        }
    }

    pub(super) fn exit_code(self) -> ExitCode {
        match self {
            Self::Specifications(0, 0) => ExitCode::SUCCESS,
            _ => ExitCode::FAILURE,
        }
    }
}

use Expected::{Specifications, Violations};

pub(super) const CONTRACTS: &[(&str, usize, Expected)] = &[
    ("unique", 5, Specifications(0, 0)),
    ("runtime/quality", 2, Specifications(1, 1)),
    ("runtime/pure", 3, Specifications(0, 0)),
    ("pureText/length", 1, Specifications(1, 0)),
    ("pureText/guarded", 1, Specifications(0, 0)),
    ("pureText/first", 1, Specifications(0, 0)),
    ("pureText/guardedIndex", 1, Specifications(0, 0)),
    ("pureText/fault", 1, Violations(1)),
    ("runtime/recursionFault", 3, Violations(2)),
    ("runtime/pureFault", 2, Violations(1)),
    ("uniqueData", 4, Specifications(0, 0)),
    ("uniqueArrays", 5, Specifications(0, 0)),
    ("ambiguousPartial", 2, Specifications(2, 2)),
    ("partialSpec", 4, Specifications(0, 3)),
    ("partialLimits", 4, Specifications(0, 3)),
    ("ambiguousLimits", 4, Specifications(3, 0)),
    ("ambiguous", 4, Specifications(3, 0)),
    ("looseData", 4, Specifications(4, 0)),
    ("valid", 4, Specifications(0, 0)),
    ("program", 8, Specifications(1, 0)),
    ("direct", 6, Specifications(1, 0)),
    ("calls", 5, Specifications(0, 0)),
    ("arrows", 4, Specifications(0, 0)),
    ("annotated", 3, Specifications(0, 0)),
    ("flow", 5, Specifications(0, 0)),
    ("presence", 6, Specifications(0, 0)),
    ("source", 2, Specifications(1, 0)),
    ("quoted", 3, Specifications(0, 0)),
    ("guards", 4, Specifications(0, 0)),
    ("truth", 6, Specifications(0, 0)),
    ("decision", 6, Specifications(2, 0)),
    ("membership", 4, Specifications(0, 0)),
    ("codePoint", 8, Specifications(0, 0)),
    ("codePointFaults", 5, Violations(5)),
    ("lastIndex", 8, Specifications(0, 0)),
    ("lastIndexFaults", 5, Violations(5)),
    ("textBoundary", 6, Specifications(0, 0)),
    ("textBoundaryFaults", 5, Violations(5)),
    ("textUnit", 9, Specifications(0, 0)),
    ("stepValues", 4, Specifications(0, 0)),
    ("stepValueFaults", 2, Violations(2)),
    ("localSteps", 3, Specifications(0, 0)),
    ("localStepFaults", 2, Violations(2)),
    ("localWrites", 4, Specifications(0, 0)),
    ("localWriteFaults", 3, Violations(3)),
    ("sequence", 5, Specifications(0, 0)),
    ("sequenceFaults", 3, Violations(3)),
    ("assertions", 5, Specifications(0, 0)),
    ("assertionFaults", 5, Violations(5)),
    ("bitwise", 7, Specifications(0, 0)),
    ("compoundBits", 3, Specifications(0, 0)),
    ("bitwiseNumber", 4, Specifications(0, 0)),
    ("bitwiseFaults", 4, Violations(4)),
    ("textOptional", 5, Specifications(0, 0)),
    ("textOptionalFaults", 2, Violations(2)),
    ("rawTemplate", 3, Specifications(0, 0)),
    ("rawTemplateFault", 2, Violations(2)),
    ("textTemplate", 4, Specifications(0, 0)),
    ("textTemplateFaults", 3, Violations(3)),
    ("textUnitFaults", 5, Violations(5)),
    ("textSearch", 8, Specifications(0, 0)),
    ("textSearchFaults", 5, Violations(5)),
    ("arrayMembership", 7, Specifications(0, 0)),
    ("arrayMembershipFaults", 5, Violations(5)),
    ("find", 5, Specifications(1, 0)),
    ("at", 3, Specifications(1, 0)),
    ("slice", 4, Specifications(2, 0)),
    ("concat", 5, Specifications(3, 1)),
    ("switch", 2, Specifications(0, 0)),
    ("interfaces", 2, Specifications(0, 0)),
    ("callableTypes", 4, Specifications(0, 0)),
    ("callableTypeFault", 1, Violations(1)),
    ("tupleTypes", 4, Specifications(0, 0)),
    ("tupleTypeFault", 1, Violations(1)),
    ("inferElement", 3, Specifications(0, 0)),
    ("inferElementFault", 1, Violations(1)),
    ("templateKeys", 4, Specifications(0, 0)),
    ("templateKeyFault", 1, Violations(1)),
    ("recordIndex", 4, Specifications(0, 0)),
    ("recordIndexFault", 1, Violations(1)),
    ("mappedTypes", 4, Specifications(0, 0)),
    ("mappedTypeFault", 1, Violations(1)),
    ("indexedTypes", 5, Specifications(0, 0)),
    ("indexedTypeFaults", 2, Violations(2)),
    ("genericData", 4, Specifications(0, 0)),
    ("genericDataFault", 1, Violations(1)),
    ("interfaceFault", 1, Violations(1)),
    ("records", 3, Specifications(0, 0)),
    ("results", 5, Specifications(0, 0)),
    ("structural", 4, Specifications(0, 0)),
    ("booleanProjection", 3, Specifications(0, 0)),
    ("discriminated", 4, Specifications(0, 0)),
    ("variants", 3, Specifications(0, 0)),
    ("flags", 2, Specifications(0, 0)),
    ("fieldFlow", 3, Specifications(0, 0)),
    ("intersections", 4, Specifications(0, 0)),
    ("recursion", 4, Specifications(0, 0)),
    ("arrays", 4, Specifications(2, 0)),
    ("lookup", 1, Specifications(0, 0)),
    ("nullish", 5, Specifications(0, 0)),
    ("invariants", 3, Specifications(2, 0)),
    ("indexLoops", 6, Specifications(0, 0)),
    ("conditionalLoops", 3, Specifications(0, 0)),
    ("loopSteps", 4, Specifications(0, 0)),
    ("capturedLoops", 6, Specifications(0, 0)),
    ("positionLoops", 4, Specifications(0, 0)),
    ("whileLoops", 4, Specifications(0, 0)),
    ("whileExit", 3, Specifications(0, 0)),
    ("loopGuards", 2, Specifications(0, 0)),
    ("earlyReturn", 4, Specifications(0, 0)),
    ("guardedSearch", 2, Specifications(1, 0)),
    ("extrema", 3, Specifications(1, 0)),
    ("division", 2, Specifications(0, 0)),
    ("arithmetic", 5, Specifications(5, 0)),
    ("literals", 6, Specifications(0, 0)),
    ("radix", 3, Specifications(0, 0)),
    ("text", 6, Specifications(2, 0)),
    ("collections", 4, Specifications(0, 0)),
    ("range", 1, Specifications(0, 0)),
    ("transform", 5, Specifications(2, 0)),
    ("inline", 5, Specifications(0, 0)),
    ("inlineReduce", 4, Specifications(0, 0)),
    ("indexedReduce", 4, Specifications(0, 0)),
    ("aggregates", 3, Specifications(0, 0)),
    ("positions", 3, Specifications(0, 0)),
    ("indexedSelection", 4, Specifications(0, 0)),
    ("ledger", 2, Specifications(1, 0)),
    ("reduce", 4, Specifications(0, 0)),
    ("initial", 6, Specifications(0, 0)),
    ("signed", 2, Specifications(0, 0)),
    ("ratios", 4, Specifications(0, 0)),
    ("conversion", 4, Specifications(2, 1)),
    ("integral", 4, Specifications(2, 0)),
    ("math", 5, Specifications(0, 0)),
    ("discriminatedFault", 2, Violations(2)),
    ("loss", 5, Violations(5)),
    ("overflow", 2, Violations(2)),
    ("evaluation", 5, Violations(5)),
    ("rounding", 4, Violations(4)),
    ("invalid", 2, Violations(2)),
    ("broken", 4, Violations(3)),
    ("callFault", 4, Violations(3)),
    ("inlineFaults", 4, Violations(4)),
    ("reduceFaults", 4, Violations(4)),
    ("indexedReduceFaults", 4, Violations(4)),
    ("positionFaults", 4, Violations(4)),
    ("indexFault", 2, Violations(2)),
    ("loopStepFaults", 3, Violations(3)),
    ("capturedLoopFaults", 4, Violations(4)),
    ("positionLoopFaults", 4, Violations(4)),
    ("whileFaults", 4, Violations(4)),
    ("earlyFaults", 4, Violations(4)),
    ("textLimit", 7, Violations(7)),
];
pub(super) const EFFECTS: &[(&str, usize, usize)] = &[
    ("state/update", 1, 0),
    ("state/counter", 3, 0),
    ("state/transfer", 1, 0),
    ("state/broken", 1, 1),
    ("state/errors", 3, 3),
    ("objects/transfer", 1, 0),
    ("objects/aliasBug", 1, 1),
];
#[derive(Clone, Copy, Debug)]
pub(super) struct ProjectGoal {
    pub(super) name: &'static str,
    pub(super) modules: usize,
    pub(super) claims: usize,
    pub(super) violation: Option<&'static str>,
}

pub(super) fn pure_project(entry: &str) -> bool {
    matches!(entry, "main" | "twiceSum")
}

pub(super) const PROJECTS: &[ProjectGoal] = &[
    ProjectGoal {
        name: "twiceSum",
        modules: 2,
        claims: 2,
        violation: None,
    },
    ProjectGoal {
        name: "main",
        modules: 4,
        claims: 4,
        violation: None,
    },
    ProjectGoal {
        name: "broken",
        modules: 4,
        claims: 4,
        violation: Some("fee: counterexample (0n), postcondition false"),
    },
    ProjectGoal {
        name: "qualified",
        modules: 2,
        claims: 3,
        violation: None,
    },
    ProjectGoal {
        name: "qualifiedBroken",
        modules: 2,
        claims: 3,
        violation: Some("total: counterexample (0n), postcondition false"),
    },
    ProjectGoal {
        name: "qualifiedChain",
        modules: 3,
        claims: 4,
        violation: None,
    },
    ProjectGoal {
        name: "listed",
        modules: 2,
        claims: 3,
        violation: None,
    },
    ProjectGoal {
        name: "listedBroken",
        modules: 2,
        claims: 3,
        violation: Some("receipt: counterexample (0n), postcondition false"),
    },
];

pub(super) fn type_instances(name: &str) -> Option<&'static [usize]> {
    match name {
        "types/templateSplit" => Some(&[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 16]),
        "types/templateSplitFault" => Some(&[1, 1, 1, 1, 1, 4]),
        "types/template" => Some(&[1, 1, 1, 1, 1, 1, 1, 16]),
        "types/templateFault" => Some(&[1, 1, 4]),
        "types/tupleInference" => Some(&[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8]),
        "types/tupleInferenceFault" => Some(&[1, 1, 1, 4]),
        "types/optionalAssignment" => Some(&[1, 1, 1, 1, 1, 1, 8]),
        "types/optionalAssignmentFault" => Some(&[1, 1, 1, 1, 1, 4]),
        "types/optionalConditions" => Some(&[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8, 4]),
        "types/optionalConditionsFault" => Some(&[1, 1, 1, 1, 1, 4]),
        "types/functionUtilities" => Some(&[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8]),
        "types/functionUtilitiesFault" => Some(&[1, 1, 1, 1, 1, 1]),
        "types/typeQuery" => Some(&[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4]),
        "types/typeQueryFault" => Some(&[1, 1, 1, 1, 1, 1]),
        "types/records" => Some(&[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 16]),
        "types/recordsFault" => Some(&[1, 1, 1, 4]),
        "types/mapped" => Some(&[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4]),
        "types/mappedFault" => Some(&[1, 1, 1, 4]),
        "types/objectInference" => Some(&[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 16]),
        "types/objectInferenceFault" => Some(&[1, 1, 1, 4]),
        "types/remap" => Some(&[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4]),
        "types/remapFault" => Some(&[1, 1, 1, 4]),
        "types/utilities" => Some(&[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8, 32]),
        "types/utilitiesFault" => Some(&[1, 1, 1, 1, 8]),
        "types/utilitiesShadow" => Some(&[1, 1, 1, 1]),
        "types/sequenceUtilities" => Some(&[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 16]),
        "types/sequenceUtilitiesFault" => Some(&[1, 1, 1, 1, 4]),
        "types/sequenceUtilitiesShadow" => Some(&[1, 1, 1, 1]),
        "types/sequenceIndex" => Some(&[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8]),
        "types/sequenceIndexFault" => Some(&[1, 1, 1, 1, 1, 4]),
        "types/stringMapping" => Some(&[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 16]),
        "types/stringMappingFault" => Some(&[1, 1, 1, 1, 1, 4]),
        "types/stringMappingShadow" => Some(&[1, 1, 1, 2, 1]),
        "types/conditional" => Some(&[1, 1, 1, 1, 1, 1, 1, 32]),
        "types/conditionalFault" => Some(&[1, 1, 4, 1]),
        _ => None,
    }
}

pub(super) fn pure(name: &str) -> bool {
    matches!(
        name,
        "recursion"
            | "runtime/recursionFault"
            | "runtime/pure"
            | "runtime/pureFault"
            | "runtime/quality"
            | "division"
            | "broken"
            | "guards"
            | "valid"
            | "invalid"
            | "nullish"
            | "localWrites"
    )
}

pub(super) fn pure_text(name: &str) -> bool {
    matches!(
        name,
        "pureText/length"
            | "pureText/guarded"
            | "pureText/fault"
            | "pureText/first"
            | "pureText/guardedIndex"
    )
}

pub(super) fn runtime(name: &str) -> bool {
    pure(name) || pure_text(name) || runtime_with_intrinsics(name)
}

fn runtime_with_intrinsics(name: &str) -> bool {
    matches!(
        name,
        "direct"
            | "program"
            | "unique"
            | "callFault"
            | "math"
            | "integral"
            | "arithmetic"
            | "signed"
            | "rounding"
            | "loss"
            | "calls"
            | "literals"
            | "ratios"
            | "text"
            | "quoted"
            | "codePoint"
            | "stepValues"
            | "stepValueFaults"
            | "localSteps"
            | "localStepFaults"
            | "localWriteFaults"
            | "sequence"
            | "sequenceFaults"
            | "assertions"
            | "assertionFaults"
            | "bitwise"
            | "bitwiseNumber"
            | "bitwiseFaults"
            | "textOptional"
            | "textOptionalFaults"
            | "flow"
            | "truth"
            | "presence"
            | "rawTemplate"
            | "textTemplate"
            | "textUnit"
            | "textBoundary"
            | "textSearch"
            | "lastIndex"
            | "lastIndexFaults"
    )
}

// A refusal by the pure translator may now be handled by a dedicated model.
pub(super) const UNSUPPORTED: &[(&str, &str)] = &[];

#[cfg(test)]
pub(super) const PURE_BOUNDARIES: &[(&str, &str)] = &[
    ("finally", "use: expected return, found TryStatement"),
    ("accessor", "statement 1: unsupported ClassDeclaration"),
    ("assign", "use: expected a single method argument"),
    (
        "asyncGenerator",
        "statement 1: expected a plain or exported function",
    ),
    (
        "await",
        "statement 1: expected a plain or exported function",
    ),
    ("closure", "use: unsupported expression ArrowFunction"),
    ("destructuring", "use: missing or unsupported syntax"),
    (
        "generator",
        "statement 1: expected a plain or exported function",
    ),
    ("inheritance", "statement 1: unsupported ClassDeclaration"),
    ("promise", "use: unknown generic type Promise"),
    (
        "prototype",
        "use: unsupported expression ObjectLiteralExpression",
    ),
    ("proxy", "use: unsupported expression NewExpression"),
];

pub(super) const PROBES: &[&str] = &[
    "ambient.d.ts",
    "annotations.js",
    "classes.ts",
    "components.jsx",
    "expressions.js",
    "modules.ts",
    "resources.ts",
    "statements.js",
    "types.ts",
    "views.tsx",
];

pub(super) const EXECUTABLE: &[(&str, &str, usize, usize)] = &[
    ("check", "Execute", 18204, 2362),
    ("strings", "Execute", 39098, 0),
    ("expressions", "Execute", 17939, 0),
    ("optional", "Execute", 14966, 0),
    ("lexical-edges", "Execute", 2045, 90),
    ("classes", "ClassCases", 16, 0),
    ("promises", "PromiseCases", 17, 0),
    ("generators", "GeneratorCases", 5832, 0),
    (
        "async-generator-yields",
        "AsyncGeneratorYieldCases",
        17532,
        0,
    ),
    ("generator-yields", "GeneratorYieldCases", 14640, 0),
    ("combinators", "PromiseCombinatorCases", 22, 0),
    ("combinator-source", "CombinatorSourceCases", 119, 0),
    ("async-generator-queue", "AsyncGeneratorQueueCases", 280, 0),
    ("async-generators", "AsyncGeneratorCases", 6987, 0),
    ("objects", "ObjectCases", 2331, 0),
    ("define", "DefineCases", 15360, 0),
    ("delete", "DeleteCases", 8568, 0),
    ("collections", "CollectionCases", 5775, 0),
    // Total observations, including independently checked known differences.
    ("spread-order", "SpreadOrderCases", 9, 0),
    ("async-functions", "AsyncFunctionCases", 32, 0),
    ("async-chains", "AsyncChainCases", 168, 0),
    ("delegation", "DelegationCases", 6640, 0),
    ("assign-spec", "AssignSpecCases", 12682, 0),
    ("bitwise", "Execute", 9811, 0),
    ("blocks", "BlockCases", 693, 0),
    ("decorators", "DecoratorCases", 128, 0),
    ("promise-race", "PromiseRaceCases", 112, 0),
    ("promise-adoptions", "PromiseAdoptionCases", 128, 0),
    ("array-decisions", "ArrayDecisionCases", 2640, 0),
    ("regexp-boundary", "RegExpBoundaryCases", 48, 0),
    ("regexp-position", "RegExpPositionCases", 17052, 0),
    ("regexp-index", "RegExpIndexCases", 94080, 0),
    ("regexp", "RegExpCases", 116896, 0),
    ("raw-template", "RawTemplateCases", 160, 0),
    ("jsx", "JsxCases", 496, 0),
    ("jsx-contracts", "JsxContractCases", 264, 0),
    ("commonjs", "NamespaceAssignmentCases", 682, 0),
    ("commonjs-project", "NamespaceProjectCases", 131, 0),
    ("umd", "UmdCases", 835, 0),
    ("import-types", "ImportTypeCases", 1086, 0),
    ("namespace-project", "NamespaceExportCases", 327, 0),
    ("assertions", "AssertionCases", 1107, 0),
    ("type-guards", "TypeGuardCases", 4704, 0),
    ("type-level", "TypeLevelCases", 6643, 119),
    ("variance", "VarianceCases", 105, 0),
    ("pure-text", "PureTextCases", 96, 0),
    ("pure-index", "PureIndexCases", 444, 0),
    ("generic-pairs", "GenericPairCases", 8588, 0),
    ("generic-modules", "GenericModuleCases", 5946, 0),
    ("generic-calls", "GenericCallCases", 1542, 0),
    ("generic-functions", "GenericFunctionCases", 1499, 0),
    ("overloads", "OverloadCases", 2514, 0),
    ("with", "WithCases", 384, 0),
    ("namespace", "NamespaceCases", 1183, 0),
    ("const-enums", "ConstEnumCases", 330, 0),
    ("enums", "EnumCases", 429, 0),
    ("fluent", "FluentCases", 244, 0),
    ("graphs", "GraphCases", 17993, 0),
    ("disposable-stacks", "DisposableStackCases", 192, 0),
    ("async-array-fold", "AsyncArrayFoldCases", 234, 0),
    ("async-using", "AsyncUsingCases", 320, 0),
    ("async-iteration", "AsyncIterationCases", 128, 0),
    ("thenables", "ThenableCases", 128, 0),
    ("scripts", "ScriptCases", 4024, 0),
    ("visibility", "VisibilityCases", 3378, 0),
    ("setters", "SetterCases", 4178, 0),
    ("receivers", "ReceiverCases", 3949, 0),
    ("factory", "FactoryCases", 7150, 0),
    ("array-range", "ArrayRangeCases", 32380, 0),
    ("array-splice", "ArraySpliceCases", 30023, 0),
    ("array-stack", "ArrayStackCases", 10242, 0),
    ("resources", "ResourceCases", 224, 0),
    ("computed", "ComputedCases", 2546, 0),
    ("closure-construct", "ClosureConstructCases", 128, 0),
    ("array-sort", "ArraySortCases", 8750, 0),
    ("constructors", "ConstructorCases", 4690, 0),
    ("async-contracts", "AsyncContractCases", 1176, 0),
    ("local", "LocalCases", 7176, 0),
    ("generator-returns", "GeneratorReturnCases", 1296, 0),
    ("array-foreach", "ArrayForEachCases", 20160, 0),
    ("array-traversal", "ArrayTraversalCases", 22500, 0),
    ("array-sparse", "ArraySparseCases", 20640, 0),
    ("array-indexed", "ArrayIndexedCases", 9625, 0),
    ("closures", "ClosureCases", 192, 0),
    ("static-spec", "StaticSpecCases", 6517, 0),
    ("prototype-spec", "PrototypeSpecCases", 16392, 0),
    ("array-search", "ArraySearchCases", 16750, 0),
    (
        "async-generator-consumers",
        "AsyncGeneratorConsumerCases",
        168,
        0,
    ),
    ("array-methods", "ArrayMethodsCases", 8875, 0),
    ("array-read", "ArrayReadCases", 15596, 0),
    ("proxies-spec", "ProxySpecCases", 5130, 0),
    ("classes-spec", "ClassSpecCases", 896, 0),
    ("classes-read", "ClassReadCases", 209, 0),
    ("proxies", "ProxyCases", 16000, 0),
    ("promise-chains", "PromiseSourceCases", 90, 0),
    ("destructuring", "DestructuringCases", 5180, 0),
    ("loops", "LoopCases", 3770, 0),
    ("for-of", "ForOfCases", 13362, 0),
    ("for-in", "ForInCases", 1920, 0),
    // The async-from-sync comparison validates every case and reports exact
    // known engine differences separately. Here 53 is the total, not matches.
    ("for-await", "ForAwaitCases", 53, 0),
    ("promise-deferred", "PromiseDeferredCases", 984, 0),
    ("async-array-find", "AsyncArrayFindCases", 528, 0),
    ("delegate-source", "DelegateSourceCases", 15309, 0),
];
