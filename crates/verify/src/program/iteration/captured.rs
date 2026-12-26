//! The initializer, step and final expression all see the same immutable
//! arguments. In particular the step can still read the entire input array.
use super::{Element, Iteration, Loop, Signature, Term};

pub(super) struct LoopBody {
    pub parameter: usize,
    pub element: Element,
    pub execution: Loop,
    pub observes_position: bool,
    pub guards: Vec<(String, String)>,
    pub seed: Term,
    pub body: String,
    pub post: Option<String>,
}

pub(super) fn emit(sig: &Signature, args: &str, loop_body: LoopBody) -> Iteration {
    let LoopBody {
        parameter,
        element,
        execution,
        observes_position,
        guards,
        seed,
        body,
        post,
    } = loop_body;
    let is_while = matches!(execution, Loop::While(_));
    let indexed = is_while || matches!(execution, Loop::Counted(_));
    let id = sig.index;
    let st = seed.0.lean();
    let ty = element.sort().lean();
    let result = sig.result.lean();
    let call = (0..sig.params.len())
        .map(|j| format!(" v{j}"))
        .collect::<String>();
    let xs = format!("v{parameter}");
    let (pos, operation, suffix, rule) = if observes_position {
        (" (loopPos : Nat)", "reduceIndexed", "At", "positions")
    } else {
        ("", "fold", "", "fold")
    };
    let mut code = format!(
        "@[local simp] def srcSeed{id}{args} : Term ({st}) := {}
@[local simp] def srcStep{id}{args} (acc : {st}) (item : {ty}){pos} : Term ({st}) := {body}\n",
        seed.1
    );
    let start = format!("(srcSeed{id}{call})");
    let step = format!("(srcStep{id}{call})");
    let fold = format!("Term.bind {start} (fun s => Term.{operation} {step} s {xs})");
    let walk = format!("Term.walkFold {xs} {step} {start}");
    let (mut source, mut operational, mut evidence) = if let Some(finish) = post {
        let extra = if is_while {
            " (finalIndex : JSNumber)"
        } else {
            ""
        };
        code.push_str(&format!(
            "@[local simp] def final{id}{args} (finalState : {st}){extra} : Term ({result}) := {finish}\n"
        ));
        let post = format!("(final{id}{call})");
        let source = format!("Term.bind ({fold}) {post}");
        if is_while {
            let counter = format!(
                "(Term.unary (Term.ret {xs}) (fun vs => JSNumber.fromBig (Int.ofNat vs.length)))"
            );
            let update = if observes_position {
                step.clone()
            } else {
                format!("(fun a x _ => {step} a x)")
            };
            (
                format!("Term.bind ({fold}) (fun a => Term.bind {counter} (fun i => {post} a i))"),
                format!("WhileLoop.finish {xs} {update} {start} {post}"),
                format!("WhileLoop.finish_{rule} {xs} {step} {start} {post} bound"),
            )
        } else if indexed {
            (
                source,
                format!("IndexLoop.finish{suffix} {xs} {step} {start} {post}"),
                format!("IndexLoop.finish_{rule} {xs} {step} {start} {post} bound"),
            )
        } else {
            (
                source,
                format!("some (({walk}).bind fun a => ({post} a).execute)"),
                format!("congrArg some (Term.walkFold_finish {xs} {step} {start} {post})"),
            )
        }
    } else if indexed {
        (
            fold,
            format!("IndexLoop.start{suffix} {xs} {step} {start}"),
            format!("IndexLoop.start_{rule} {xs} {step} {start} bound"),
        )
    } else {
        (
            fold,
            format!("some ({walk})"),
            format!("congrArg some (Term.walkFold_eq {xs} {step} {start})"),
        )
    };
    for (test, hit) in guards.into_iter().rev() {
        source = format!("Term.branch {test} {hit} ({source})");
        operational = format!("Term.beforeLoop {test} {hit} ({operational})");
        evidence = format!("Term.beforeLoop_eq {test} {hit} ({evidence})");
    }
    let bound = if indexed {
        format!(" (bound : {xs}.length < NativeArray.limit)")
    } else {
        String::new()
    };
    code.push_str(&format!(
        "@[local simp] def src{id}{args} : Term ({result}) := {source}
@[local simp] def f{id}{args} := (src{id}{call}).out
theorem lower{id}{args} : (src{id}{call}).out = f{id}{call} := rfl
def loopExec{id}{args} := {operational}
theorem loop_run{id}{args}{bound} :
    loopExec{id}{call} = some (src{id}{call}).execute :=
  {evidence}\n"
    ));
    Iteration {
        code,
        execution: Some(execution),
        closed: None,
    }
}
