//! Use executable Lean only to find witnesses. The final, self-contained
//! certificate is checked again without the search code or external imports.
use crate::javascript::Runtime;
use crate::program::{tag_terms, Obligation, Program, Sort};
use crate::{lean, Mode, Result, ROOT};
use specification::{Check, Goal};
use std::fmt::Write;
use std::fs;
use std::path::Path;
mod arguments;
mod capacity;
mod classification;
mod coverage;
mod diagnostics;
mod direct;
pub(crate) mod effects;
mod emission;
mod equivalence;
pub(crate) mod library;
pub(crate) use equivalence::{verify_projects as compare_projects, Comparison, Relation};
mod fold;
mod numerals;
pub(crate) mod operations;
mod project;
mod refutation;
mod runtime;
mod samples;
mod search;
mod specification;
mod totality;
mod typing;
mod uniqueness;
mod verification;
pub(crate) use samples::display_text;
use samples::union_samples;

// Topological order for both standalone certificates and --proof-only.
pub(crate) const MODELS: &[&str] = &[
    "Coverage",
    "Primitive",
    "Predicate",
    "Number",
    "Binary64",
    "Rounding",
    "Arithmetic",
    "Product",
    "Signed",
    "Numeral",
    "Quotient",
    "NumericClosure",
    "Outcome",
    "Division",
    "Switch",
    "Fold",
    "Initial",
    "Quantifiers",
    "Index",
    "Countdown",
    "Calls",
    "Value",
    "Translation",
    "Reduce",
    "Transform",
    "Decision",
    "Composition",
    "Indexed",
    "Position",
    "Conversion",
    "NativeArray",
    "Locate",
    "Integral",
    "Relative",
    "Slice",
    "Extremum",
    "Text",
    "NativeText",
    "Nullish",
    "Truth",
    "Membership",
    "Flow",
    "Structural",
    "Execution",
    "BigPower",
    "BigBits",
    "NumberBits",
    "BitLaws",
    "Judgment",
    "Effects",
    "Iteration",
    "Source",
    "SourceTokens",
    "RawTemplate",
    "SourceTemplate",
    "TypeApplication",
    "ElementPattern",
    "CallableTypes",
    "LocalExports",
    "Surface",
    "Quoted",
    "GuardSource",
    "BigToken",
    "SourceSites",
    "SourceCalls",
    "ScalarDomain",
    "RecordRows",
    "RecordUnion",
    "RecordSchema",
    "Discriminant",
    "RecordMeet",
    "RecordProjection",
    "RecordFields",
    "RecordCoercion",
    "RecordCoverage",
    "ScalarData",
    "ScalarLabels",
    "RecordIntersection",
    "RecordTypes",
    "RecordKeys",
    "MappedKeys",
    "TemplateKeys",
    "TupleIndex",
    "ScalarKinds",
    "ScalarSyntax",
    "ScalarTerms",
    "ScalarBuiltins",
    "ScalarCalls",
    "ArrayMembership",
    "TextSearch",
    "TextUnit",
    "TextBoundary",
    "LastIndex",
    "CodePoint",
    "ScalarOptional",
    "ScalarSequence",
    "RecordObservation",
    "RecordFlow",
    "ScalarFlow",
    "ScalarCollections",
    "EarlyReturn",
    "ScalarIteration",
    "ScalarSwitch",
    "ScalarRecords",
    "ScalarSearch",
    "IndexedTransform",
    "ScalarCallbacks",
    "InlineReduction",
    "IndexedReduction",
    "CapturedLoop",
    "ScalarInterpret",
    "RecursiveSyntax",
    "ScalarRecursion",
    "ScalarEval",
    "ScalarCode",
    "SourceProgram",
    "NumberToken",
    "SourceResults",
    "SourceSubset",
    "LengthComparison",
    "EndIndex",
    "SourceTyping",
    "ValueClosure",
    "Pipeline",
    "Assessment",
    "Specification",
    "ExactPipeline",
    "TotalSpecification",
    "DivisionResult",
    "ArrayContract",
    "SpecificationAudit",
    "Equivalence",
    "ComparisonProof",
    "EquivalentPipeline",
    "Request",
    "Client",
    "ClientLogic",
    "IndexLoop",
    "WhileLoop",
    "GuardedLoop",
    "IterationComparison",
    "LoopSequence",
    "FirstLoop",
    "SearchResult",
    "TextCapacity",
    "ScalarTemplateLaws",
    "BoundaryFault",
    "NativeDomain",
    "NativeClient",
    "Alternative",
    "EagerQueries",
    "IndexNumber",
    "FoldTransform",
    "FoldObservation",
    "Refinement",
    "RefinementProof",
    "RefinedClient",
    "ClientRules",
    "RefinementGap",
    "ComparisonAudit",
    "ClientIteration",
    "JavaScript",
    "JavaScriptClient",
    "JavaScriptIteration",
    "JavaScriptVersion",
    "JavaScriptPublic",
    "ProjectAccess",
    "ProjectModule",
    "ProjectGraph",
    "ProjectProgram",
    "ProjectJavaScript",
    "ProjectOutput",
    "ProjectClient",
    "ProjectClientOutput",
    "ProjectCoverage",
    "ProjectOrigin",
    "ProjectVersion",
    "ProjectVersionOutput",
    "RawTemplateLaws",
];

// Type-only readers have no import of the JavaScript interpreter.
// Register them separately so direct runtime certificates do not grow.
pub(crate) const TYPE_MODELS: &[&str] = &[
    "TypeLevelTypes",
    "TypeLevelSplit",
    "TypeLevelSemantics",
    "TypeLevelIndex",
    "TypeLevelString",
    "TypeLevelQuery",
    "TypeLevel",
    "Variance",
    "VarianceWitness",
    "VarianceRead",
    "VarianceProgram",
];

pub(crate) const ECMA_MODELS: &[&str] = &[
    "PrimitiveObservations",
    "EcmaOperators",
    "EcmaOperatorLaws",
    "EcmaIntrinsics",
    "EcmaIntrinsicLaws",
    "EcmaSyntax",
    "EcmaRules",
    "EcmaInterpreter",
    "EcmaSequences",
    "EcmaOptional",
    "EcmaRead",
    "EcmaTermination",
    "EcmaEvaluate",
    "EcmaEvalComplete",
    "EcmaValidity",
    "EcmaScope",
    "EcmaSource",
    "EcmaContract",
    "EcmaClient",
    "EcmaReduce",
    "EcmaTextFacts",
    "EcmaStringLaws",
    "EcmaExpressionLaws",
    "EcmaOptionalLaws",
    "EcmaProjection",
    "EcmaPurity",
    "EcmaPureContract",
    "EcmaRecursion",
    "EcmaPureRecursion",
    "EcmaRecursiveClient",
    "EcmaPureText",
    "EcmaPureTextEval",
    "EcmaPureTextReduce",
    "EcmaPureTextSource",
    "EcmaPureTextContract",
    "EcmaPureTextRefinement",
];

pub(crate) const EFFECT_MODELS: &[&str] = &[
    "EffectSyntax",
    "EffectStep",
    "EffectUpdate",
    "EffectContract",
    "EffectRead",
    "EffectProgram",
    "EffectTraces",
];

pub(crate) const OBJECT_MODELS: &[&str] = &[
    "EffectHeap",
    "ObjectModel",
    "ObjectOrdinary",
    "ObjectKeys",
    "ObjectAssign",
    "ObjectLaws",
    "ObjectAssignLaws",
    "ObjectPrototype",
    "ObjectClass",
    "ObjectProxy",
    "EffectHeapRead",
    "ObjectTransfer",
    "ObjectProxyAssign",
    "ObjectAssignRead",
    "ObjectClassRead",
    "ObjectProxyRead",
    "ObjectPrototypeRead",
    "ForIn",
    "ForInRead",
    "ObjectIndex",
    "ObjectDefine",
    "ObjectDefineRead",
    "ObjectDelete",
    "ObjectDeleteRead",
    "ObjectCollections",
    "ObjectCollectionsContract",
    "ObjectCollectionsRead",
    "ObjectCollectionsWitness",
    "ObjectClassSpec",
    "ObjectClassSpecRead",
    "EcmaArray",
    "EcmaArrayTyped",
    "EcmaArrayQuery",
    "EcmaArrayDecision",
    "EcmaArrayRead",
    "ObjectPostRead",
    "ObjectProxySpec",
    "ObjectProxySpecRead",
    "ObjectAssignSpec",
    "ObjectAssignSpecRead",
    "ObjectMembership",
    "ObjectPrototypeScenario",
    "ObjectPrototypeSpec",
    "ObjectPrototypeSpecRead",
    "ObjectDense",
    "ClosureEnvironment",
    "ClosureFunction",
    "ClosureApply",
    "ObjectStatic",
    "ObjectStaticSpec",
    "ObjectStaticHistory",
    "ObjectStaticRead",
    "ObjectLocal",
    "ObjectLocalClass",
    "ObjectLocalSpec",
    "ObjectLocalSyntax",
    "ObjectLocalRead",
    "ObjectConstructor",
    "ObjectConstructorSpec",
    "ObjectConstructorRead",
    "ObjectComputed",
    "ObjectComputedSpec",
    "ObjectComputedRead",
    "ObjectFactory",
    "ObjectFactoryHistory",
    "ObjectFactorySpec",
    "ObjectFactoryRead",
    "ObjectProxyPrototype",
    "ObjectReceiver",
    "ObjectReceiverSpec",
    "ObjectReceiverRead",
    "ObjectSetResult",
    "ObjectSetter",
    "ObjectSetterSpec",
    "ObjectSetterRead",
    "ObjectProxyVisibility",
    "ObjectVisibility",
    "ObjectVisibilitySpec",
    "ObjectVisibilityRead",
    "ObjectScriptCore",
    "ObjectScriptAccess",
    "ObjectScriptExec",
    "ObjectScriptSpec",
    "ObjectScriptRead",
    "ObjectReplay",
    "ObjectScriptReplay",
    "ObjectKeyOrder",
    "EcmaPureTextBox",
    "EcmaPureTextIndexBox",
    "EcmaPureTextKey",
];

pub(crate) const ASYNC_MODELS: &[&str] = &[
    "Promise",
    "PromiseLaws",
    "Generator",
    "GeneratorRead",
    "AsyncGenerator",
    "AsyncGeneratorLaws",
    "AsyncGeneratorSafety",
    "PromiseCombinators",
    "PromiseCombinatorsLaws",
    "AsyncGeneratorClosed",
    "AsyncGeneratorTotal",
    "AsyncGeneratorRead",
    "AsyncFunction",
    "AsyncFunctionLaws",
    "GeneratorDelegate",
    "GeneratorDelegateLaws",
    "GeneratorDelegateRules",
    "AsyncCode",
    "AsyncRead",
    "PromiseChain",
    "PromiseChainLaws",
    "PromiseFinally",
    "PromiseRead",
    "Destructure",
    "DestructureRead",
    "ForAwait",
    "ForAwaitLaws",
    "LoopControl",
    "LoopRead",
    "ForAwaitRead",
    "ForAwaitFirst",
    "GeneratorDelegateHistory",
    "GeneratorDelegateRead",
    "ForOf",
    "ForOfRead",
    "PromiseCombinatorsInputs",
    "PromiseCombinatorsResults",
    "PromiseCombinatorsRun",
    "PromiseCombinatorsRead",
    "PromiseCombinatorsProperties",
    "AsyncChainFrame",
    "AsyncChainAdopt",
    "AsyncChainStep",
    "AsyncChain",
    "AsyncChainRun",
    "AsyncChainLaws",
    "AsyncChainRead",
    "GeneratorYield",
    "GeneratorYieldHistory",
    "GeneratorYieldRead",
    "AsyncGeneratorProjection",
    "AsyncGeneratorResults",
    "AsyncGeneratorHistory",
    "AsyncGeneratorSchedule",
    "AsyncGeneratorYield",
    "AsyncGeneratorYieldRead",
    "GeneratorYieldCounterexample",
    "AsyncGeneratorObservation",
    "AsyncGeneratorYieldCounterexample",
    "EcmaArrayMethods",
    "EcmaArrayMethodsTyped",
    "EcmaArrayMethodsPure",
    "EcmaArrayMethodsPipeline",
    "EcmaArrayMethodsRead",
    "AsyncGeneratorWatch",
    "AsyncGeneratorPull",
    "AsyncGeneratorSession",
    "AsyncGeneratorRequest",
    "AsyncGeneratorLoop",
    "AsyncGeneratorConsume",
    "AsyncGeneratorConsumerCode",
    "AsyncGeneratorConsumerRead",
    "AsyncGeneratorConsumerLaws",
    "EcmaArraySearch",
    "EcmaArraySearchTyped",
    "EcmaArraySearchContract",
    "EcmaArraySearchRead",
    "AsyncGeneratorConsumerHistory",
    "EcmaArrayIndexed",
    "EcmaArrayIndexedExpr",
    "EcmaArrayIndexedContract",
    "EcmaArrayIndexedPipeline",
    "EcmaArrayIndexedRead",
    "ClosureCode",
    "ClosureRead",
    "ClosureLaws",
    "EcmaArraySparse",
    "EcmaArraySparseInvariant",
    "EcmaArraySparseDelete",
    "EcmaArraySparseRules",
    "EcmaArraySparseProgram",
    "EcmaArraySparseSpec",
    "EcmaArraySparseFile",
    "EcmaArraySparseSyntax",
    "EcmaArraySparseRead",
    "EcmaArraySparseIteration",
    "EcmaArraySparseOrder",
    "EcmaArraySparseShape",
    "GeneratorReturn",
    "GeneratorReturnHistory",
    "GeneratorReturnRead",
    "GeneratorReturnLaws",
    "AsyncGeneratorReturnRead",
    "AsyncGeneratorReturnLaws",
    "EcmaArrayForEach",
    "EcmaArrayForEachView",
    "EcmaArrayForEachFile",
    "EcmaArrayForEachRead",
    "AsyncContractRun",
    "AsyncContractRead",
    "AsyncContractAssertion",
    "AsyncContractLaws",
    "BlockRun",
    "BlockRead",
    "BlockSpec",
    "ClosureConstruct",
    "ClosureConstructCode",
    "ClosureConstructExecution",
    "ClosureConstructRead",
    "ClosureConstructLaws",
    "EcmaArrayDense",
    "EcmaArraySortOrder",
    "EcmaArraySortComparator",
    "EcmaArraySortRuntime",
    "EcmaArraySortCounts",
    "EcmaArraySortPairs",
    "EcmaArraySortFile",
    "EcmaArraySortRead",
    "EcmaArrayStack",
    "EcmaArrayStackWrites",
    "EcmaArrayStackDense",
    "EcmaArrayStackFile",
    "EcmaArrayStackPosition",
    "EcmaArrayStackContract",
    "EcmaArrayStackRead",
    "Resource",
    "ResourceDispose",
    "ResourcePromise",
    "ResourceLiteral",
    "ResourceCode",
    "ResourceRead",
    "ResourceLaws",
    "EcmaArraySplicePlan",
    "EcmaArraySpliceMoves",
    "EcmaArraySpliceRuntime",
    "EcmaArraySpliceLaws",
    "EcmaArraySpliceValidity",
    "EcmaArraySpliceDense",
    "EcmaArraySpliceLiteral",
    "EcmaArraySplicePatch",
    "EcmaArraySpliceFile",
    "EcmaArraySpliceRead",
    "EcmaArraySpliceWitness",
    "Decorator",
    "DecoratorPlan",
    "DecoratorCode",
    "DecoratorExecution",
    "DecoratorRead",
    "DecoratorLaws",
    "EcmaArrayRanges",
    "EcmaArrayRangeSafety",
    "EcmaArrayRangeCopy",
    "EcmaArrayRangeReverse",
    "EcmaArrayRangeSelection",
    "EcmaArrayRangeChain",
    "EcmaArrayRangeSymbolic",
    "EcmaArrayRangeDense",
    "EcmaArrayRangeDistinct",
    "EcmaArrayRangeFile",
    "EcmaArrayRangeRead",
    "EcmaArrayRangeWitness",
    "Thenable",
    "ThenableCode",
    "ThenableRuntime",
    "ThenableExecution",
    "ThenableRead",
    "ThenableLaws",
    "EcmaArrayRangeAffine",
    "EcmaArrayRangeCritical",
    "EcmaArrayRangeSpan",
    "EcmaArrayRangeCoord",
    "EcmaArrayRangeCandidates",
    "EcmaArrayRangePolynomial",
    "EcmaArrayRangeRoute",
    "EcmaArrayRangeCertificate",
    "EcmaArrayRangeDecision",
    "EcmaArrayRangeExact",
    "EcmaArraySplicePrefix",
    "EcmaArraySpliceItems",
    "EcmaArraySpliceExact",
    "EcmaArrayRootBound",
    "EcmaArrayPolynomialInputs",
    "EcmaArrayPolynomialSearch",
    "EcmaArrayStackExact",
    "PromiseAdoption",
    "PromiseAdoptionFollow",
    "PromiseAdoptionSpawn",
    "PromiseAdoptionInner",
    "PromiseAdoptionExecution",
    "PromiseAdoptionRun",
    "PromiseAdoptionRead",
    "PromiseAdoptionLaws",
    "EcmaArrayIndexedLine",
    "EcmaArrayIndexedBranch",
    "EcmaArrayIndexedWindow",
    "EcmaArrayIndexedDecision",
    "EcmaArrayIndexedExact",
    "AsyncIteration",
    "AsyncIterationExecution",
    "AsyncIterationRead",
    "AsyncIterationLaws",
    "EcmaArrayThreshold",
    "EcmaArrayQuadratic",
    "EcmaArrayCurves",
    "EcmaArrayResidues",
    "EcmaArrayPredicateArithmetic",
    "EcmaArrayPredicateGuards",
    "EcmaArrayPredicateBudget",
    "EcmaArraySearchDecision",
    "EcmaArraySearchExact",
    "AsyncUsing",
    "AsyncUsingExecution",
    "AsyncUsingRead",
    "AsyncUsingLaws",
    "EcmaArraySignGrid",
    "EcmaArrayProductGrid",
    "EcmaArrayGridBudget",
    "EcmaArrayPolynomialPieces",
    "EcmaArrayPolynomialDecision",
    "EcmaArrayFoldGain",
    "EcmaArrayFoldLaw",
    "EcmaArrayFoldExpressions",
    "EcmaArrayFoldDecision",
    "EcmaArrayMethodsExact",
    "DisposableStack",
    "DisposableStackLaws",
    "DisposableStackCode",
    "DisposableStackExecution",
    "DisposableStackRun",
    "DisposableStackRead",
    "DisposableStackContract",
    "RegExpSyntax",
    "RegExpMatch",
    "RegExpBehind",
    "RegExpDerivative",
    "RegExpTracker",
    "RegExpTrackerLaws",
    "RegExpBefore",
    "RegExpAutomaton",
    "RegExpAlphabet",
    "RegExpSurrogate",
    "RegExpStream",
    "RegExpLook",
    "RegExpCase",
    "RegExpProduct",
    "RegExpFrontier",
    "RegExpDecision",
    "RegExpClasses",
    "RegExpFold",
    "RegExpParse",
    "RegExpLookRead",
    "RegExpRead",
    "RegExpExact",
    "AsyncArrayFold",
    "AsyncArrayFoldPause",
    "AsyncArrayFoldResume",
    "AsyncArrayFoldAdvance",
    "AsyncArrayFoldRun",
    "AsyncArrayFoldRead",
    "AsyncArrayFoldExact",
    "AsyncArrayClose",
    "AsyncArrayFind",
    "AsyncArrayFindRun",
    "AsyncArrayFindSearch",
    "AsyncArrayFindLaw",
    "AsyncArrayFindRead",
    "AsyncArrayFindDecision",
    "AsyncArrayFindExact",
    "AsyncArrayCustomClose",
    "RegExpIndexOrder",
    "RegExpIndexOffset",
    "RegExpIndexAhead",
    "RegExpIndexSearch",
    "RegExpIndexRuntime",
    "RegExpIndexSeries",
    "RegExpIndexHeap",
    "RegExpIndexParse",
    "RegExpIndexRead",
    "RegExpIndexExact",
    "RegExpIndexProgram",
    "RegExpBoundary",
    "ObjectGraphCore",
    "ObjectGraphAssign",
    "ObjectGraphExpr",
    "ObjectGraphSlice",
    "ObjectGraphSpread",
    "ObjectGraphMerge",
    "ObjectGraphFresh",
    "ObjectGraphRange",
    "ObjectGraphArrayCopy",
    "ObjectGraphJoin",
    "ObjectGraphPatch",
    "ObjectGraphMap",
    "ObjectGraphEach",
    "ObjectGraphFold",
    "ObjectGraphFilter",
    "ObjectGraphExec",
    "ObjectGraphReplay",
    "ObjectGraphSpec",
    "ObjectGraphCapture",
    "ObjectGraphRead",
    "PromiseDeferred",
    "PromiseDeferredHistory",
    "PromiseDeferredRun",
    "PromiseDeferredLaws",
    "PromiseDeferredEarly",
    "PromiseDeferredMixed",
    "PromiseDeferredSource",
    "PromiseDeferredRead",
    "PromiseDeferredContract",
    "PromiseRaceChain",
    "PromiseRaceQueue",
    "PromiseRaceRun",
    "PromiseRaceLaws",
    "PromiseRaceRead",
    "PromiseDeferredDispatch",
    "RegExpGroups",
    "RegExpPositionRuntime",
    "RegExpPositionOrigin",
    "RegExpPositionCondition",
    "RegExpPositionOrder",
    "RegExpPositionRead",
    "RegExpPositionProgram",
    "RegExpPositionExact",
    "AsyncGeneratorQueue",
    "AsyncGeneratorQueueRun",
    "AsyncGeneratorQueueLaws",
    "AsyncGeneratorQueueRead",
    "AsyncGeneratorQueueContract",
    "ObjectFluent",
    "ObjectFluentRead",
    "JsxText",
    "JsxFactory",
    "JsxCore",
    "JsxLayout",
    "Jsx",
    "JsxPrelude",
    "JsxBodyRead",
    "JsxRead",
    "JsxOrder",
    "ObjectEnum",
    "ObjectEnumSyntax",
    "ObjectEnumRead",
    "ObjectEnumErase",
    "ObjectEnumEraseRead",
    "ObjectEnumMode",
    "NamespacePolynomial",
    "NamespaceRuntime",
    "NamespaceEval",
    "NamespaceContract",
    "NamespaceFunction",
    "NamespaceMerge",
    "NamespaceRead",
    "NamespaceProgram",
    "Assertions",
    "AssertionsOperatorLaws",
    "AssertionsRead",
    "AssertionsType",
    "TypeGuards",
    "TypeGuardsRead",
    "NamespaceAssignmentRead",
    "NamespaceAssignmentCall",
    "NamespaceAssignment",
    "JsxComponents",
    "JsxContractRead",
    "JsxContracts",
    "UMDModel",
    "UMDRead",
    "UMDProgram",
    "NamespaceProjectRead",
    "NamespaceProjectGraph",
    "NamespaceProjectLink",
    "NamespaceProjectProgram",
    "NamespaceProject",
    "NamespaceProjectDirect",
    "Overload",
    "OverloadRead",
    "OverloadType",
    "WithEnvironment",
    "WithScript",
    "WithRead",
    "GenericFunction",
    "GenericFunctionRead",
    "GenericFunctionExpr",
    "GenericFunctionMachine",
    "GenericPair",
    "GenericPairRead",
    "GenericPairExpr",
    "GenericPairMachine",
    "GenericModule",
    "GenericModuleRead",
    "GenericModuleMachine",
    "GenericCall",
    "GenericCallRead",
    "GenericCallMachine",
    "GenericCallTrace",
    "GenericCallTraceMachine",
    "ImportType",
    "ImportTypeRead",
    "ImportTypeProgram",
    "NamespaceExportRead",
    "NamespaceExport",
    "NamespaceExportIdentity",
    "NamespaceExportDirect",
    "NamespaceExportOrigins",
];

#[derive(Clone, Copy)]
pub(crate) enum Model {
    Standalone,
    FreshModules,
    // Fresh private Lean modules shared by the current harness invocation.
    Batch,
}

fn model(mode: Model, runtime: bool) -> Result<String> {
    Ok(with_options(library::preamble(mode, runtime)?))
}

fn with_options(mut code: String) -> String {
    code.push_str("\nopen Primitive\nattribute [local simp] Primitive.typeOf Primitive.eval NativeArray.elements_extra\nattribute [local simp] JSNumber.callback_integer JSNumber.callback_asInt JSNumber.counter_length Outcome.mapped_lookup Outcome.mapped_at Outcome.mapped_length\nattribute [local simp] Outcome.fold_total\nattribute [local simp] BigDivision.quot_same BigDivision.rem_same JSNumber.fromBig_one\n");
    // Exact integer-unit calculations for binary64 have exponents up to
    // 2046. Keep kernel evaluation enabled for concrete numerical witnesses.
    code.push_str(
        "\nset_option linter.unusedVariables false\nset_option exponentiation.threshold 4096\n",
    );
    code
}

// The guard tactic is a proof producer. It is included only in runtime
// certificates and cannot add new trusted axioms.
fn guard_tactic(code: &mut String, format: Model) -> Result<()> {
    match format {
        Model::FreshModules | Model::Batch => code.insert_str(0, "import EcmaSplit\n"),
        Model::Standalone => {
            const IMPORTS: &str = "import Lean.Elab.Tactic.Basic\nimport Lean.Meta.Tactic.Cases\n";
            let source = fs::read_to_string(ROOT.join("proofs/EcmaSplit.lean"))?;
            let body = source
                .strip_prefix(IMPORTS)
                .ok_or("unexpected guard tactic imports")?;
            code.insert_str("import Std\n".len(), IMPORTS);
            writeln!(code, "\n-- EcmaSplit.lean\n{body}")?;
        }
    }
    Ok(())
}

/// Accept only Lean's standard logical axioms. In particular, sorryAx,
/// native evaluation and user-postulated axioms cannot certify a verdict.
pub(crate) fn audited_theorem(line: &str) -> Option<&str> {
    let (name, report) = line.strip_prefix('\'')?.split_once("' ")?;
    if name.is_empty() || name.contains(char::is_whitespace) {
        return None;
    }
    if report == "does not depend on any axioms" {
        return Some(name);
    }
    report
        .strip_prefix("depends on axioms: [")?
        .strip_suffix(']')?
        .split(", ")
        .all(|x| matches!(x, "propext" | "Classical.choice" | "Quot.sound"))
        .then_some(name)
}

fn audited_all(output: &str, expected: &[String]) -> bool {
    output
        .lines()
        .map(audited_theorem)
        .eq(expected.iter().map(|name| Some(name.as_str())))
}

// The filter only limits proof search. Every candidate is independently
// checked on the actual body and contract, including transitive calls.
fn uses(program: &Program, id: usize, term: &str) -> bool {
    std::iter::once(&id)
        .chain(&program.callees[&id])
        .any(|callee| {
            program
                .definitions
                .split_once(&format!("-- declaration {callee}\n"))
                .and_then(|(_, decl)| decl.split_once("-- end declaration"))
                .is_some_and(|(code, _)| code.contains(term))
        })
}

fn input_condition(program: &Program, sort: Sort, var: &str) -> Option<String> {
    match sort {
        Sort::Number => Some(format!("JSNumber.Valid {var}")),
        Sort::Text => Some(format!("JSText.Valid {var}")),
        Sort::Labels(id) => Some(format!("{var} ∈ {:?}", program.labels[id])),
        Sort::Union(mask) => Some(format!("({var}.Valid ∧ {var}.tag ∈ [{}])", tag_terms(mask))),
        Sort::Record(id) => Some(format!("Record{id}.Valid {var}")),
        Sort::Array(item) => {
            let length = format!("{var}.length < 4294967296");
            Some(match input_condition(program, item.sort(), "e") {
                Some(cond) => format!("({length} ∧ ∀ e ∈ {var}, {cond})"),
                None => length,
            })
        }
        _ => None,
    }
}

fn encode_text(text: &mut String, name: &str, source: &str) -> Result<()> {
    // Unicode scalars keep every comment and line ending, without allowing
    // the source to supply Lean syntax. Chunking bounds elaboration depth.
    writeln!(text, "def {name} : List Nat := List.flatten [")?;
    let scalars = source.chars().map(u32::from).collect::<Vec<_>>();
    for chunk in scalars.chunks(256) {
        writeln!(text, "  {chunk:?},")?;
    }
    text.push_str("]\n");
    Ok(())
}

fn definitions(program: &Program, source: &str) -> Result<String> {
    declarations(program, source, Phase::Certificate)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Search,
    Certificate,
}

// Literal terms refer to evidence from the source. Emit it in the probe
// only for the literal kinds actually mentioned by the program. The
// certificate independently checks every table and the entire call graph.
fn declarations(program: &Program, source: &str, phase: Phase) -> Result<String> {
    let mut text = String::new();
    let certificate = phase == Phase::Certificate;
    encode_text(&mut text, "sourceText", source)?;
    writeln!(
        text,
        "def declarations : List Coverage.Decl := [{}]",
        program.manifest.join(", ")
    )?;
    if certificate || program.definitions.contains("source_strings") {
        writeln!(
            text,
            "def quotedValues : List (List UInt16) := {:?}",
            program.quoted
        )?;
    }
    if certificate || program.definitions.contains("source_integers") {
        writeln!(
            text,
            "def integerValues : List Nat := [{}]",
            program.integers.join(", ")
        )?;
    }
    if certificate || program.definitions.contains("source_numbers") {
        writeln!(
            text,
            "def numberValues : List (List Nat × Nat) := {:?}",
            program.numerals
        )?;
    }
    if certificate {
        // One kernel reduction can share the common lexer and binding terms
        // across these decisions. Every original obligation is projected and
        // audited separately for downstream proofs and certificate clients.
        let countdowns = program.recursive.iter().collect::<Vec<_>>();
        writeln!(
            text,
            "def calls : Calls.Graph := ⟨{:?}, {:?}, {countdowns:?}⟩
theorem source_facts :
    Source.Reflects sourceText declarations ∧
    Source.strings sourceText = some quotedValues ∧
    Source.integers sourceText = some integerValues ∧
    Source.numerals sourceText = some numberValues ∧
    Source.callsMatch sourceText declarations calls = true ∧
    Source.declarationsOf sourceText = some declarations := by decide +kernel
theorem source_bindings : Source.Reflects sourceText declarations := source_facts.1
theorem source_strings : Source.strings sourceText = some quotedValues := source_facts.2.1
theorem source_integers : Source.integers sourceText = some integerValues := source_facts.2.2.1
theorem source_numbers : Source.numerals sourceText = some numberValues := source_facts.2.2.2.1
theorem source_calls : Source.callsMatch sourceText declarations calls = true := source_facts.2.2.2.2.1
theorem canonical : Source.declarationsOf sourceText = some declarations := source_facts.2.2.2.2.2
theorem graph_valid : Calls.Valid declarations calls := by decide +kernel
theorem terminating_calls (chain : Nat → Calls.Frame) :
    ¬ ∀ i, Calls.Nested calls (chain (i+1)) (chain i) :=
  Calls.no_infinite_calls graph_valid chain
theorem terminating_source_calls (chain : Nat → Calls.Frame) :
    ¬ ∀ i, Source.SourceCall sourceText declarations (chain (i+1)) (chain i) :=
  Source.calls_terminate graph_valid source_calls chain",
            program.order, program.edges
        )?;
    }
    if certificate {
        text.push_str(&program.definitions);
    } else {
        // Proposal generation alone can use raw candidate tables and
        // resource guards. All occurrences are rebound to source_facts when
        // the certificate is constructed. User identifiers are numeric lists.
        text.push_str(
            &program
                .definitions
                .replace(
                    "Source.literal source_strings ",
                    "Probe.literal quotedValues ",
                )
                .replace(
                    "Source.bigLiteral source_integers ",
                    "Probe.bigLiteral integerValues ",
                )
                .replace(
                    "Source.numberLiteral source_numbers ",
                    "Probe.numberLiteral numberValues ",
                )
                .replace("Term.power ", "Probe.power ")
                .replace("Term.shl ", "Probe.shl ")
                .replace("Term.shr ", "Probe.shr "),
        );
    }
    for (i, (_, c)) in program.claims.iter().enumerate() {
        writeln!(text, "-- obligation {i}")?;
        match c {
            Obligation::Guard(index) if !certificate => writeln!(text, "def p{i} : Predicate := pred{index}")?,
            Obligation::Guard(index) => writeln!(
                text,
                "def p{i} : Predicate := pred{index}
theorem read_guard{i} : Source.predicate sourceText declarations {index} = some p{i} := by decide +kernel
def claim{i} : Prop := ValidGuard p{i}
def spec{i} : Prop := Source.GuardCorrect sourceText declarations {index}
theorem bridge{i} : claim{i} ↔ spec{i} := Source.guard_correct read_guard{i}
theorem aligned{i} : spec{i} ↔ Source.Law sourceText declarations (.guard {index}) := Iff.rfl"
            )?,
            Obligation::Function {
                implementation,
                contract,
                params,
                ..
            } => {
                let mut domain = String::new();
                let mut args = String::new();
                for (j, sort) in params.iter().enumerate() {
                    write!(domain, "∀ (x{j} : {}), ", sort.lean())?;
                    write!(args, " x{j}")?;
                }
                for (j, sort) in params.iter().enumerate() {
                    if let Some(cond) = input_condition(program, *sort, &format!("x{j}")) {
                        write!(domain, "{cond} → ")?;
                    }
                }
                writeln!(text,"def claim{i} : Prop := {domain}Outcome.Meets (f{implementation}{args}) (f{contract}{args})")?;
                if !certificate { continue; }
                writeln!(
                    text,
                    "def termSpec{i} : Prop := {domain}Term.Satisfies (src{implementation}{args}) (src{contract}{args})
theorem term_bridge{i} : claim{i} ↔ termSpec{i} := by
  simp only [claim{i}, termSpec{i}, Term.satisfies_iff, lower{implementation}, lower{contract}]"
                )?;
            }
        }
    }
    text.push_str("-- end obligation\n");
    Ok(text)
}

#[derive(Debug, Default, PartialEq, Eq)]
pub struct Summary {
    pub refuted: usize,
    pub unknown: usize,
}

pub struct Report {
    pub certificate: String,
    pub failures: usize,
    pub unknown: usize,
    pub uniqueness: Option<Summary>,
    pub totality: Option<Summary>,
    pub translated: Vec<String>,
    pub messages: Vec<String>,
}

#[cfg(test)]
pub fn prove(work: &Path, program: &Program, source: &str) -> Result<Report> {
    verify(work, program, source, Mode::Source)
}

pub fn verify(work: &Path, program: &Program, source: &str, mode: Mode) -> Result<Report> {
    prove_with(
        work,
        program,
        source,
        Model::Standalone,
        mode,
        Evidence::Source,
        Runtime::Off,
    )
}

pub fn verify_emission(
    work: &Path,
    program: &Program,
    source: &str,
    mode: Mode,
    js: &str,
    runtime: Runtime,
) -> Result<Report> {
    prove_with(
        work,
        program,
        source,
        Model::Standalone,
        mode,
        Evidence::JavaScript(js),
        runtime,
    )
}

/// Only for the regression run, which has just compiled all modules from
/// this checkout into a fresh private directory. No certificate is exported.
pub fn check_fixture(
    work: &Path,
    program: &Program,
    source: &str,
    mode: Mode,
    runtime: Runtime,
    format: Model,
) -> Result<Report> {
    let js = crate::javascript::emit(work, source)?;
    check_emitted(work, program, source, mode, runtime, format, &js)
}

/// The caller checked the source snapshot and captured its ESNext module.
/// Share that exact output when two independent readers can handle a file.
pub(crate) fn check_emitted(
    work: &Path,
    program: &Program,
    source: &str,
    mode: Mode,
    runtime: Runtime,
    format: Model,
    js: &str,
) -> Result<Report> {
    prove_with(
        work,
        program,
        source,
        format,
        mode,
        Evidence::JavaScript(js),
        runtime,
    )
}

pub(crate) fn compare_files(
    work: &Path,
    old: (&Program, &str),
    new: (&Program, &str),
    relation: Relation,
    with_js: bool,
) -> Result<Comparison> {
    equivalence::verify(work, old, new, Model::Standalone, relation, with_js)
}

pub(crate) fn compare_fixtures(
    work: &Path,
    old: (&Program, &str),
    new: (&Program, &str),
    relation: Relation,
) -> Result<Comparison> {
    equivalence::verify(work, old, new, Model::FreshModules, relation, true)
}

fn initial_audits(program: &Program) -> Vec<String> {
    let mut audits = vec![
        "source_facts".to_owned(),
        "canonical".to_owned(),
        "source_bindings".to_owned(),
        "source_strings".to_owned(),
        "source_integers".to_owned(),
        "source_numbers".to_owned(),
        "source_calls".to_owned(),
        "terminating_source_calls".to_owned(),
    ];
    audits.extend_from_slice(&program.record_proofs);
    audits
}

#[derive(Clone, Copy)]
enum Evidence<'a> {
    Source,
    JavaScript(&'a str),
    Project(
        &'a crate::project::Project,
        Option<&'a [crate::project::output::Output]>,
    ),
}

pub fn verify_project(
    work: &Path,
    program: &Program,
    input: &crate::project::Project,
    mode: Mode,
    outputs: Option<&[crate::project::output::Output]>,
    runtime: Runtime,
) -> Result<Report> {
    prove_with(
        work,
        program,
        &input.joined,
        Model::Standalone,
        mode,
        Evidence::Project(input, outputs),
        runtime,
    )
}

pub fn check_project(
    work: &Path,
    program: &Program,
    input: &crate::project::Project,
    mode: Mode,
    runtime: Runtime,
    format: Model,
) -> Result<Report> {
    let outputs = crate::project::output::emit(input, work)?;
    prove_with(
        work,
        program,
        &input.joined,
        format,
        mode,
        Evidence::Project(input, Some(&outputs)),
        runtime,
    )
}

fn prove_with(
    work: &Path,
    program: &Program,
    source: &str,
    format: Model,
    mode: Mode,
    evidence: Evidence<'_>,
    runtime: Runtime,
) -> Result<Report> {
    let input = runtime.enabled().then_some(evidence);
    let (
        search::Suggestions {
            hints,
            plans,
            ambiguous,
            partial,
        },
        machine,
    ) = search::run(work, program, source, format, mode, input)?;
    let typed_text = runtime == Runtime::PureText;
    if runtime == Runtime::Pure || typed_text {
        machine
            .as_ref()
            .ok_or("missing JavaScript execution plan")?
            .check_isolation(typed_text)?;
    }
    let mut code = model(format, runtime.enabled())?;
    code.push_str(&definitions(program, source)?);
    let mut messages = Vec::new();
    let mut audits = initial_audits(program);
    let translated = direct::emit(&mut code, program, &plans, &mut audits, evidence)?;
    if !matches!(evidence, Evidence::Source)
        && (!translated.is_empty() || mode == Mode::AllowTranslation)
    {
        return Err("project and JavaScript checks require direct source verification".into());
    }
    if (mode.unique() || mode.total()) && !translated.is_empty() {
        return Err(format!(
            "specification checks require direct source verification for {}",
            translated.join(", ")
        )
        .into());
    }
    let interpreted = coverage::emit(&mut code, program, &translated)?;
    audits.extend(["pairing".to_owned(), "source_tasks".to_owned()]);
    let mut first = None;
    for (i, ((name, _), hint)) in program.claims.iter().zip(&hints).enumerate() {
        if hint != "ok" {
            writeln!(code, "-- obligation {i}")?;
            let source_level = !translated.contains(name);
            let witness = refutation::emit(&mut code, i, program, hint, source_level)?;
            if source_level {
                audits.push(format!("source_cause{i}"));
            }
            code.push_str("-- end obligation\n");
            messages.push(format!("{name}: counterexample {witness}"));
            audits.push(format!("failed{i}"));
            first.get_or_insert(i);
        }
    }
    // The first failed obligation suffices to refute FileCorrect. Audit every
    // reported counterexample, including ones outside its dependency tree.
    let failures = messages.len();
    let mut statuses = classification::initial(&hints);
    let mut uniqueness = mode.unique().then(|| Check::new(Goal::Unique, program));
    let mut totality = mode.total().then(|| Check::new(Goal::Total, program));
    if failures == 0 {
        if mode.unique() || mode.total() {
            specification::array_fields(&mut code, &mut audits, program, mode.unique())?;
        }
        if let Some(check) = &mut uniqueness {
            check.witnesses(&mut code, &mut audits, program, &ambiguous, &mut messages)?;
        }
        if let Some(check) = &mut totality {
            check.witnesses(&mut code, &mut audits, program, &partial, &mut messages)?;
        }
    }
    let has_refutation = failures == 0 && (!ambiguous.is_empty() || !partial.is_empty());
    if let Evidence::Project(input, outputs) = evidence {
        project::correspondence(&mut code, &mut audits, input)?;
        if let Some(js) = outputs {
            project::emission(&mut code, &mut audits, js)?;
        }
    }
    if let Some(plan) = &machine {
        guard_tactic(&mut code, format)?;
        plan.correspondence(&mut code, &mut audits, program, &hints, typed_text)?;
        if runtime == Runtime::Pure {
            runtime::purity(&mut code, &mut audits, program)?;
        }
    }
    let start = code.len();
    let fixed_audits = audits.len();
    loop {
        code.truncate(start);
        audits.truncate(fixed_audits);
        verification::emit(&mut code, program, &interpreted, &statuses)?;
        let end = code.len();
        coverage::file_verdict(&mut code, &mut audits, program, first)?;
        coverage::source_verdict(&mut code, &mut audits, &interpreted, &hints)?;
        if failures == 0 && !interpreted.is_empty() {
            typing::verified(&mut code, &mut audits, &interpreted, translated.is_empty())?;
        }
        classification::emit(&mut code, program, &mut audits, &interpreted, &statuses)?;
        for check in uniqueness.iter_mut().chain(&mut totality) {
            check.emit(&mut code, &mut audits, program, failures != 0)?;
        }
        if failures == 0 && mode == Mode::Exact {
            let all = uniqueness.iter().chain(&totality).all(Check::proved);
            totality::combined(&mut code, &mut audits, all)?;
        }
        let unique = uniqueness.as_ref().is_some_and(Check::proved);
        let total = totality.as_ref().is_some_and(Check::proved);
        match evidence {
            Evidence::Source => {}
            Evidence::JavaScript(_) => {
                emission::consequences(&mut code, &mut audits, failures == 0, unique, total)
            }
            Evidence::Project(_, outputs) => {
                project::consequences(&mut code, &mut audits, failures == 0, unique && total);
                if outputs.is_some() {
                    project::emitted_results(
                        &mut code,
                        &mut audits,
                        failures == 0,
                        unique && total,
                    );
                }
            }
        }
        if let Some(plan) = &machine {
            plan.consequences(
                &mut code,
                &mut audits,
                program,
                &hints,
                uniqueness.as_ref(),
                totality.as_ref(),
            )?;
            if typed_text && failures == 0 {
                runtime::text::results(&mut code, &mut audits);
            }
            if runtime == Runtime::Pure && failures == 0 {
                runtime::pure_results(&mut code, &mut audits, program)?;
            }
        }
        for name in &audits {
            writeln!(code, "#print axioms {name}")?;
        }
        let path = work.join("Certificate.lean");
        fs::write(&path, &code)?;
        let output = match lean(work, &path, &[]) {
            Ok(output) => output,
            Err(error) => {
                let error = error.to_string();
                if first.is_some()
                    && classification::inconclusive(&path, &code, start..end, &error, &mut statuses)
                {
                    continue;
                }
                if has_refutation {
                    let mut changed = false;
                    for check in uniqueness.iter_mut().chain(&mut totality) {
                        changed |= check.inconclusive(&path, &code, &error);
                    }
                    if changed {
                        continue;
                    }
                }
                return Err(diagnostics::explain(program, &path, &code, &error).into());
            }
        };
        if !audited_all(&output, &audits) {
            return Err(format!("unexpected certificate dependencies: {output}").into());
        }
        let unknown = classification::summarize(program, &statuses, &mut messages);
        let mut summarize = |check: Option<Check>| {
            check
                .filter(|_| failures == 0)
                .map(|c| c.summarize(program, &mut messages))
        };
        return Ok(Report {
            certificate: code,
            failures,
            unknown,
            uniqueness: summarize(uniqueness),
            totality: summarize(totality),
            translated,
            messages,
        });
    }
}

#[test]
fn search_tables_cannot_replace_the_source_in_a_certificate() -> Result<()> {
    let source = r#"
        function b(): bigint { return 42n; }
        function b_ensures(result: bigint): boolean { return result === 42n; }
        function t(): string { return "\u{1f600}"; }
        function t_ensures(result: string): boolean { return result === "😀"; }
        function n(): number { return 1; }
        function n_ensures(result: number): boolean { return result === 1; }
    "#;
    let program = crate::program::translate(source)?;
    let probe = declarations(&program, source, Phase::Search)?;
    let cert = definitions(&program, source)?;
    assert!(!probe.contains("source_facts"));
    assert!(!cert.contains("Probe."));
    for (literal, table, proof) in [
        ("literal", "quotedValues", "source_strings"),
        ("bigLiteral", "integerValues", "source_integers"),
        ("numberLiteral", "numberValues", "source_numbers"),
    ] {
        assert!(probe.contains(&format!("Probe.{literal} {table} ")));
        assert!(!probe.contains(proof));
        assert!(cert.contains(&format!("Source.{literal} {proof} ")));
    }
    let audits = initial_audits(&program);
    for theorem in [
        "source_facts",
        "source_bindings",
        "source_strings",
        "source_integers",
        "source_numbers",
        "source_calls",
        "canonical",
    ] {
        assert!(cert.contains(&format!("theorem {theorem} :")), "{theorem}");
        assert!(audits.iter().any(|s| s == theorem), "{theorem}");
    }
    Ok(())
}

#[test]
fn audit_requires_all_results_once() {
    let expected = ["failed1".into(), "failed3".into(), "file_refuted".into()];
    let report = "'failed1' does not depend on any axioms\n'failed3' depends on axioms: [propext]\n'file_refuted' does not depend on any axioms\n";
    assert!(audited_all(report, &expected));
    for other in [
        report.replace("propext", "sorryAx"),
        report.replace("failed3", "failed1"),
        report.replace("'failed3' depends on axioms: [propext]\n", ""),
        format!("{report}extra\n"),
    ] {
        assert!(!audited_all(&other, &expected));
    }
}
