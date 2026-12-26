//! The public flag, Lean entry point and certificate label for each mode.
//! Keep fixed guarantees out of automatic dispatch for user contracts.

macro_rules! features {
    ($($name:ident ($flag:literal, $scope:literal, $model:literal, $label:literal, $note:literal)),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub(crate) enum Feature { $($name),+ }

        impl Feature {
            pub(crate) fn from_flag(flag: &str) -> Option<Self> {
                Some(match flag {
                    $($flag => Self::$name,)+
                    _ => return None,
                })
            }

            pub(crate) fn scope(self) -> &'static str {
                match self { $(Self::$name => $scope,)+ }
            }

            pub(crate) fn model(self) -> &'static str {
                match self { $(Self::$name => $model,)+ }
            }

            pub(crate) fn label(self) -> &'static str {
                match self { $(Self::$name => $label,)+ }
            }

            pub(crate) fn note(self) -> &'static str {
                match self { $(Self::$name => $note,)+ }
            }

            #[cfg(test)]
            fn all() -> &'static [(Self, &'static str)] {
                &[$((Self::$name, $flag),)+]
            }
        }
    };
}

features! {
    // Explicit contracts
    RegExpPosition("--regexp-position", "ECMA.RegExp.Position", "RegExpPositionExact", "regexp_position",
        "first match offsets for every UTF-16 string, including no match and unpaired surrogates"),
    RegExpIndex("--regexp-index", "ECMA.RegExp.Index", "RegExpIndexProgram", "regexp_index",
        "all UTF-16 strings and binary64 starting positions, repeated tests and lastIndex bounds on the same object"),
    RegExp("--regexp", "ECMA.RegExp", "RegExpExact", "regexp",
        "the stated regular expression test for every valid UTF-16 string, including unpaired surrogates"),
    Visibility("--visibility", "ECMA.Objects.Visibility", "ObjectVisibilityRead", "visibility",
        "has, delete, preventExtensions and their caught errors on a proxy for all bigint and boolean inputs"),
    Script("--object-script", "ECMA.Objects.Script", "ObjectScriptReplay", "object_script",
        "ordered reads, writes, accessors, Object.assign and abrupt completion with all watched cells for every bigint input"),
    Setter("--setter", "ECMA.Objects.Setter", "ObjectSetterRead", "setter",
        "all bigint inputs, receivers and strict or Reflect.set callers, including partial writes on false and on exception"),
    Decorators("--decorators", "ECMA.Decorators", "DecoratorLaws", "decorators",
        "all bigint inputs, class, method and accessor decorators, addInitializer order and the stated result"),
    Receiver("--receiver", "ECMA.Objects.Receiver", "ObjectReceiverRead", "receiver",
        "all bigint inputs and receiver choices, proxy get and getPrototypeOf, private getter access, instanceof and brand tests"),
    Resources("--resources", "ECMA.Resources", "ResourceLaws", "resources",
        "all bigint inputs, LIFO disposal with await, nested suppressed errors and fulfilled results satisfying _ensures"),
    Factory("--factory", "ECMA.Objects.Factory", "ObjectFactoryRead", "factory",
        "all bigint call histories, instance identity, private brands and the stated property of each returned object"),
    Blocks("--blocks", "ECMA.Blocks", "BlockSpec", "blocks",
        "all bigint arguments, local writes, abrupt completions and the applicable _ensures or _throws"),
    Computed("--computed", "ECMA.Objects.Computed", "ObjectComputedRead", "computed",
        "own-key order, distinct symbols, accessor effects, descriptors and the stated result for every bigint input"),
    Construct("--construct", "ECMA.Closures.Construct", "ClosureConstructLaws", "construct",
        "all bigint inputs, Reflect.construct with ordinary, bound or arrow targets and the specified completion"),
    Constructor("--constructor", "ECMA.Objects.Construction", "ObjectConstructorRead", "constructor",
        "base and derived field initialization, parameter properties and the stated result or exceptional state for all bigint inputs"),
    JsxContracts("--jsx-contracts", "ECMA.JSX.Contracts", "JsxContracts", "jsx_contracts",
        "every component contract, factory dispatch and the renderer contract for all bigint inputs"),
    Jsx("--jsx", "ECMA.JSX", "JsxOrder", "jsx",
        "ordered JSX factory calls, attributes and children in TSX and emitted JavaScript for all bigint inputs"),
    Variance("--variance", "Source.Variance", "VarianceProgram", "variance",
        "structural assignability under every substitution respecting the declared in and out directions"),
    TypeLevel("--type-level", "Source.TypeLevel", "TypeLevel", "type_level",
        "mutual assignability for all admitted type argument combinations"),
    GenericModule("--generic-module", "ECMA.GenericModules", "GenericModuleMachine", "generic_module",
        "all unary and binary generic return contracts in a mixed module, including emitted argument selection"),
    GenericModuleType("--generic-module-type", "ECMA.GenericModules", "GenericModuleRead", "generic_module_type",
        "source-only return type contracts for every unary and binary generic declaration in a mixed module"),
    GenericCall("--generic-call", "ECMA.GenericCalls", "GenericCallTraceMachine", "generic_call",
        "all unary generic return contracts and the emitted argument-preserving call chains"),
    GenericCallType("--generic-call-type", "ECMA.GenericCalls", "GenericCallTrace", "generic_call_type",
        "source-only return type contracts across argument-preserving calls between unary generics"),
    GenericPair("--generic-pair", "ECMA.GenericPairs", "GenericPairMachine", "generic_pair",
        "two generic parameters, including emitted argument selection for every admitted instantiation"),
    GenericPairType("--generic-pair-type", "ECMA.GenericPairs", "GenericPairRead", "generic_pair_type",
        "source-only return type contracts for two independently quantified generic parameters"),
    Generic("--generic", "ECMA.GenericFunctions", "GenericFunctionMachine", "generic",
        "unary generic functions checked at every admissible type instantiation, including erased casts"),
    GenericType("--generic-type", "ECMA.GenericFunctions", "GenericFunctionRead", "generic_type",
        "source-only return type contracts for all modeled generic instantiations"),
    OverloadType("--overload-type", "ECMA.Overloads", "OverloadType", "overload_type",
        "source-only return contracts of every matching overload and its implementation"),
    Overload("--overload", "ECMA.Overloads", "OverloadRead", "overloads",
        "return types of all matching overloads and the implementation on their declared domains"),
    TypeGuards("--type-guards", "ECMA.TypeGuards", "TypeGuardsRead", "type_guards",
        "source-only unary type predicates checked in both directions on every admitted input"),
    AssertsType("--asserts-type", "ECMA.Assertions", "AssertionsType", "assertions_type",
        "source-only assertion signatures on normal return, including any private guard"),
    Asserts("--asserts", "ECMA.Assertions", "AssertionsType", "assertions",
        "assertion signatures on normal return and both directions of any private type predicate"),
    With("--js-with", "ECMA.Objects.WithEnv", "WithRead", "with_script",
        "dynamic binding, prototype writes, Symbol.unscopables and a classic script contract"),
    Umd("--umd", "ECMA.UMD", "UMDProgram", "umd",
        "declaration, UMD loader branches, factory contracts and emitted script"),
    ImportTypes("--import-types", "ECMA.ImportTypes", "ImportTypeProgram", "import_types",
        "types.d.ts bindings, every bigint contract and erasure to the emitted ES module"),
    NamespaceProject("--namespace-project", "ECMA.Namespaces.Export", "NamespaceExportOrigins", "namespace_project",
        "relative ES imports, namespace re-exports and all original bigint implementations"),
    CommonJsProject("--commonjs-project", "ECMA.Namespaces.Project", "NamespaceProjectDirect", "commonjs_project",
        "dependency-ordered CommonJS modules, direct machine execution and all local contracts"),
    CommonJs("--commonjs", "ECMA.Namespaces.Assignment", "NamespaceAssignment", "commonjs",
        "assignment to module.exports and every private and public bigint function"),
    Namespace("--namespace", "ECMA.Namespaces", "NamespaceProgram", "namespaces",
        "all namespace and top-level bigint functions, including private helpers and nested scopes"),
    Enum("--enum", "ECMA.Objects.EnumMode", "ObjectEnumMode", "enumeration",
        "enum initialization, property reads or const enum substitutions in the emitted module for every bigint input"),
    Fluent("--fluent", "ECMA.Objects.Fluent", "ObjectFluentRead", "fluent",
        "derived receivers, chainable methods returning this, private field writes and getters for every bigint input"),
    Graph("--object-graph", "ECMA.Objects.Graph", "ObjectGraphRead", "object_graph",
        "nested object and dense array aliases, shallow copies, identity and the stated result for every bigint input"),
    Local("--local", "ECMA.Objects.Locals", "ObjectLocalRead", "local_object",
        "all admitted inputs and initial heaps, including allocations, local property access and the stated result"),
    StaticSpec("--static-spec", "ECMA.Objects.Statics", "ObjectStaticRead", "static_spec",
        "private static fields after initialization and every response in every admitted call history"),
    Closure("--closure", "ECMA.Closures", "ClosureLaws", "closure",
        "all bigint inputs, lexical cells, strict receivers, call traces and a true _ensures"),
    AsyncQueue("--async-queue", "ECMA.AsyncGenerators.Queued", "AsyncGeneratorQueueContract", "async_queue",
        "all bigint inputs, ordered generator request promises, pending prefixes and the declared _responses after settlement"),
    Consume("--consume", "ECMA.AsyncGenerators.Consumer", "AsyncGeneratorConsumerLaws", "consume",
        "a terminating for-await consumer, fulfilled bigint and a true _ensures for every bigint input"),
    AssignSpec("--assign-spec", "ECMA.Objects.Assign.Spec", "ObjectAssignSpecRead", "assign_spec",
        "all target and source aliases, returned identity and fields satisfying _ensures on ordinary writable data objects"),
    PrototypeSpec("--prototype-spec", "ECMA.Objects.Prototypes.Spec", "ObjectPrototypeSpecRead", "prototype_spec",
        "ordinary prototype updates, property presence and instanceof for all admitted heaps, including repeated and rejected updates"),
    ArrayForEach("--array-foreach", "ECMA.Arrays.Sparse.ForEach", "EcmaArrayForEachRead", "array_foreach",
        "forEach over a fresh array, with a fixed initial length, property checks at each step and all observed callback edits"),
    ArraySparse("--array-sparse", "ECMA.Arrays.Sparse", "EcmaArraySparseRead", "array_sparse",
        "fresh spread arrays with writes, deletes and length changes, for all bigint inputs and numeric keys"),
    ArrayRange("--array-range", "ECMA.Arrays.Sparse.RangeOps", "EcmaArrayRangeExact", "array_range",
        "reverse, toReversed, copyWithin and fill on dense array copies, for every legal length, index and bigint capture"),
    ArraySplice("--array-splice", "ECMA.Arrays.Sparse.Splice", "EcmaArraySpliceExact", "array_splice",
        "splice on a dense copy or toSpliced, length and every element for all native bigint arrays and captures"),
    ArrayStack("--array-stack", "ECMA.Arrays.Sparse.Stack", "EcmaArrayStackExact", "array_stack",
        "pop and push on fresh copies of all native dense bigint arrays, including the empty default and every resulting element"),
    ArraySort("--array-sort", "ECMA.Arrays.Sort", "EcmaArraySortRead", "array_sort",
        "stable sorted copies of all native dense bigint arrays, including order, multiplicities and length"),
    ArrayIndexed("--array-indexed", "ECMA.Arrays.Indexed", "EcmaArrayIndexedExact", "array_indexed",
        "all native dense bigint arrays, preserved length and the stated postcondition at every index"),
    ArraySearch("--array-search", "ECMA.Arrays.Search", "EcmaArraySearchExact", "array_search",
        "all dense readonly bigint arrays and captures, short-circuiting search and a true _ensures"),
    ArrayMethods("--array-methods", "ECMA.Arrays.Methods", "EcmaArrayMethodsExact", "array_methods",
        "all dense readonly bigint arrays and captures, equivalent map, filter and reduce results"),
    AsyncSpec("--async-spec", "ECMA.AsyncFunctions.Contracts", "AsyncContractLaws", "async_spec",
        "all arguments of the declared arity, including the final promise state, _ensures on fulfillment and _rejects on rejection"),
    Async("--async", "ECMA.AsyncFunctions", "AsyncRead", "async_function",
        "fulfilled bigint and a true _ensures for every bigint input"),
    AsyncChain("--async-chain", "ECMA.AsyncChains", "AsyncChainRead", "async_chain",
        "fulfilled bigint and a true _ensures for every bigint input"),
    Returns("--returns", "ECMA.Generators.Returns", "GeneratorReturnLaws", "generator_returns",
        "all bigint arguments and first resume values, nonempty yields and the stated final result"),
    AsyncReturns("--async-returns", "ECMA.AsyncGenerators.Returns", "AsyncGeneratorReturnLaws", "async_generator_returns",
        "all bigint arguments and first resume values, nonempty yields and the stated fulfilled final result"),
    Yields("--yields", "ECMA.Generators.Yields", "GeneratorYieldCounterexample", "generator_yields",
        "a nonempty canonical run, and a true _yields for every yield in every finite request history"),
    AsyncYields("--async-yields", "ECMA.AsyncGenerators.Yields", "AsyncGeneratorYieldCounterexample", "async_generator_yields",
        "ordered primitive requests, nonempty completed run and a true _yields for every observed yield"),
    CollectionSpec("--collection-spec", "ECMA.Objects.Collections", "ObjectCollectionsWitness", "collection",
        "ordered output and a true length postcondition for every admitted ordinary object"),
    ClassSpec("--class-spec", "ECMA.Objects.Classes.Spec", "ObjectClassSpecRead", "class_spec",
        "fresh derived instances, private fields, accessor order and a true _ensures for every bigint input"),
    ProxySpec("--proxy-spec", "ECMA.Objects.Proxy.SourceProgram.Spec", "ObjectProxySpecRead", "proxy_spec",
        "get and set traps, descriptor checks, writes before TypeError and a true _ensures for all admitted cells and bigint inputs"),
    ArrayRead("--array-read", "ECMA.Arrays", "EcmaArrayRead", "array_read",
        "all dense readonly bigint arrays and number keys, safe bracket indices and a true _ensures"),
    Disposable("--disposable-stack", "ECMA.DisposableStacks", "DisposableStackContract", "disposable_stack",
        "stack transfer, LIFO disposal, reentrancy and the final fulfillment or rejection for all bigint inputs"),
    AsyncUsing("--async-using", "ECMA.AsyncUsing", "AsyncUsingLaws", "async_using",
        "for-await disposal before iterator close, suppressed errors and the specified completion for every bigint input"),
    AsyncArrayFind("--async-array-find", "ECMA.AsyncArrayFind", "AsyncArrayFindExact", "async_array_find",
        "all stable dense bigint arrays, first match, early iterator close and the specified fallback"),
    AsyncArrayFold("--async-array-fold", "ECMA.AsyncArrayFold", "AsyncArrayFoldExact", "async_array_fold",
        "all stable dense bigint arrays, for-await jobs and the stated fold result on fulfillment"),
    AsyncIteration("--async-iteration", "ECMA.AsyncIteration", "AsyncIterationLaws", "async_iteration",
        "one async iterator pull, early exit, close effects and the specified completion for every bigint input"),
    Deferred("--deferred", "ECMA.Promises.Deferred.Entry", "PromiseDeferredDispatch", "deferred",
        "two Promise.withResolvers instances, first settlement, reaction order and the declared completion for every bigint input"),
    Adoption("--adoption", "ECMA.PromiseAdoption", "PromiseAdoptionLaws", "promise_adoption",
        "finite promise chains with nested fulfillment, rejection and job ordering for every bigint input"),
    Thenable("--thenable", "ECMA.Thenables", "ThenableLaws", "thenable",
        "reentrant then access, queued call and the declared fulfillment or rejection for every bigint input"),
    Promise("--promise", "ECMA.PromiseChains", "PromiseRead", "promise_chain",
        "fulfilled bigint and a true _ensures for every bigint input"),
    ForOf("--for-of", "ECMA.ForOf", "ForOfRead", "for_of",
        "all dense readonly bigint arrays, ordered iteration, termination and equality with reduce"),
    Loop("--loop", "ECMA.Loops", "LoopRead", "loop",
        "termination and a true _ensures for every bigint input"),
    Destructure("--destructure", "ECMA.Destructure", "DestructureRead", "destructure",
        "bigint return and a true _ensures for every bigint input, closed data literals"),

    // Fixed operational guarantees
    Combinator("--combinator", "ECMA.Promises.Combinators.Source", "PromiseCombinatorsRead", "promise_combinator",
        "closed Promise combinator results for every bigint, including a pending empty race"),
    Proxy("--proxy", "ECMA.Objects.Proxy.SourceProgram", "ObjectProxyRead", "proxy",
        "bigint x and y data properties, get and set traps, post-call writes including exceptions"),
    Prototype("--prototype", "ECMA.Objects.Prototypes", "ObjectPrototypeRead", "prototype",
        "all exports over finite ordinary prototype chains with supported reads and writes"),
    Generator("--generator", "ECMA.Generators", "GeneratorRead", "generator",
        "all bigint inputs and finite request histories, unchanged heap"),
    Collections("--collections", "ECMA.Objects.Collections", "ObjectCollectionsWitness", "collection",
        "ordinary data properties in enumeration order, including symbols and inherited keys as applicable"),
    Delegate("--delegate", "ECMA.GeneratorDelegate", "GeneratorDelegateRead", "generator_delegate",
        "yield* on protocol-preserving iterators, one reply per request for every finite history"),
    AsyncGenerator("--async-generator", "ECMA.AsyncGenerators", "AsyncGeneratorRead", "async_generator",
        "all bigint inputs, matching schedules and finite completion for closed primitive requests"),
    ForAwait("--for-await", "ECMA.ForAwait", "ForAwaitFirst", "for_await",
        "matching iterator traces, completion for empty and singleton native bigint iterators including close failures"),
    ForIn("--for-in", "ECMA.Objects.ForIn", "ForInRead", "for_in",
        "ordered enumerable bigint values on stable ordinary prototype chains, no duplicate keys or heap changes"),
    Class("--class", "ECMA.Objects.Classes", "ObjectClassRead", "class_access",
        "all bigint inputs, private fields, super access and receiver updates in a fresh class evaluation"),
    Assign("--object-assign", "ECMA.Objects.Assign", "ObjectAssignRead", "object_assign",
        "ordinary objects with writable enumerable own bigint fields x and y, including aliases"),
    Define("--define", "ECMA.Objects.Define", "ObjectDefineRead", "object_define",
        "defineProperty over ordinary objects with data and accessor descriptors, including rejected updates"),
    Delete("--delete", "ECMA.Objects.Delete", "ObjectDeleteRead", "object_delete",
        "strict delete and Reflect.deleteProperty on ordinary objects, including non-configurable properties"),
}

pub(super) const CONTRACTS: &[Feature] = &[
    Feature::RegExpPosition,
    Feature::RegExpIndex,
    Feature::RegExp,
    Feature::AsyncQueue,
    Feature::Consume,
    Feature::Factory,
    Feature::Receiver,
    Feature::Script,
    Feature::Setter,
    Feature::Visibility,
    Feature::Decorators,
    Feature::AssignSpec,
    Feature::ArrayMethods,
    Feature::ArraySearch,
    Feature::ArrayRange,
    Feature::ArraySplice,
    Feature::ArrayStack,
    Feature::ArraySort,
    Feature::ArrayIndexed,
    Feature::ArrayForEach,
    Feature::ArraySparse,
    Feature::PrototypeSpec,
    Feature::Disposable,
    Feature::AsyncUsing,
    Feature::Resources,
    Feature::AsyncArrayFind,
    Feature::AsyncArrayFold,
    Feature::AsyncIteration,
    Feature::Async,
    Feature::AsyncChain,
    Feature::AsyncSpec,
    Feature::Returns,
    Feature::AsyncReturns,
    Feature::Yields,
    Feature::AsyncYields,
    Feature::CollectionSpec,
    Feature::Computed,
    Feature::Construct,
    Feature::Constructor,
    Feature::Jsx,
    Feature::Generic,
    Feature::GenericPair,
    Feature::GenericModule,
    Feature::GenericCall,
    Feature::Overload,
    Feature::Asserts,
    Feature::Umd,
    Feature::ImportTypes,
    Feature::CommonJs,
    Feature::Namespace,
    Feature::Enum,
    Feature::Fluent,
    Feature::Graph,
    Feature::Local,
    Feature::ClassSpec,
    Feature::StaticSpec,
    Feature::Closure,
    Feature::ProxySpec,
    Feature::ArrayRead,
    Feature::Thenable,
    Feature::Deferred,
    Feature::Adoption,
    Feature::Promise,
    Feature::ForOf,
    Feature::Blocks,
    Feature::Loop,
    Feature::Destructure,
];

#[test]
fn every_mode_has_a_distinct_flag_and_a_lean_entry_point() {
    let mut flags = std::collections::BTreeSet::new();
    for &(mode, flag) in Feature::all() {
        assert!(flags.insert(flag), "{flag}");
        assert_eq!(Feature::from_flag(flag), Some(mode));
        assert!(
            crate::USAGE
                .split_ascii_whitespace()
                .any(|x| x.trim_matches(['(', ')']) == flag),
            "{flag}"
        );
        assert!(crate::ROOT
            .join("proofs")
            .join(format!("{}.lean", mode.model()))
            .is_file());
    }
}
