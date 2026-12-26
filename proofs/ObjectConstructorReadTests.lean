import ObjectConstructorRead

namespace ECMA.Objects.Construction.ReadTests
open Source

set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def typed := letters "class Base {
    #x: bigint = 0n;
    constructor(public readonly seed: bigint) {
        this.#x = this.seed + 1n;
    }
    value(): bigint {
        return this.#x;
    }
}

class Counter extends Base {
    #delta: bigint = super.value();
    constructor(seed: bigint, public readonly step: bigint) {
        super(seed);
        this.#delta += this.step;
    }
    override value(): bigint {
        return super.value() + this.#delta;
    }
}

export function score(x: bigint): bigint {
    return new Counter(x, 2n).value();
}
"
private def emitted := letters "class Base {
    seed;
    #x = 0n;
    constructor(seed) {
        this.seed = seed;
        this.#x = this.seed + 1n;
    }
    value() {
        return this.#x;
    }
}
class Counter extends Base {
    step;
    #delta = super.value();
    constructor(seed, step) {
        super(seed);
        this.step = step;
        this.#delta += this.step;
    }
    value() {
        return super.value() + this.#delta;
    }
}
export function score(x) {
    return new Counter(x, 2n).value();
}
"
private def typedEarly := letters "class Base {
    #x: bigint = 0n;
    constructor(public readonly seed: bigint) {
        this.#x = this.seed + 1n;
        this.value();
    }
    value(): bigint {
        return this.#x;
    }
}

class Counter extends Base {
    #delta: bigint = super.value();
    constructor(seed: bigint, public readonly step: bigint) {
        super(seed);
        this.#delta += this.step;
    }
    override value(): bigint {
        return super.value() + this.#delta;
    }
}

export function score(x: bigint): bigint {
    return new Counter(x, 2n).value();
}
"
private def emittedEarly := letters "class Base {
    seed;
    #x = 0n;
    constructor(seed) {
        this.seed = seed;
        this.#x = this.seed + 1n;
        this.value();
    }
    value() {
        return this.#x;
    }
}
class Counter extends Base {
    step;
    #delta = super.value();
    constructor(seed, step) {
        super(seed);
        this.step = step;
        this.#delta += this.step;
    }
    value() {
        return super.value() + this.#delta;
    }
}
export function score(x) {
    return new Counter(x, 2n).value();
}
"
private def total := letters "function score_ensures(x: bigint, result: bigint): boolean {
    return result === 2n * x + 4n;
}
"
private def totalJS := letters "function score_ensures(x, result) {
    return result === 2n * x + 4n;
}
"
private def failure := letters "function score_ensures(
    x: bigint,
    result: bigint | undefined,
    threw: boolean,
    seed: bigint,
    base: bigint,
    step: bigint | undefined,
    delta: bigint | undefined
): boolean {
    return threw && result === undefined && seed === x && base === x + 1n &&
        step === undefined && delta === undefined;
}
"
private def failureJS := letters "function score_ensures(x, result, threw, seed, base, step, delta) {
    return threw && result === undefined && seed === x && base === x + 1n &&
        step === undefined && delta === undefined;
}
"

private def source := typed ++ total
private def target := emitted ++ totalJS
private def earlySource := typedEarly ++ failure
private def earlyTarget := emittedEarly ++ failureJS
private def badSource := typedEarly ++ total
private def badTarget := emittedEarly ++ totalJS

private theorem normalSupported : (readPair source target).isSome = true := by rfl'
private def normal := (readPair source target).get normalSupported
private theorem normalMatched : Corresponds source target normal :=
  readPair_iff.mp (Option.some_get normalSupported).symm
private theorem verified : normal.verify = true := by rfl'
example : ProgramCorrect source target := normalMatched.correct verified

private theorem earlySupported : (readPair earlySource earlyTarget).isSome = true := by rfl'
private def early := (readPair earlySource earlyTarget).get earlySupported
private theorem earlyMatched : Corresponds earlySource earlyTarget early :=
  readPair_iff.mp (Option.some_get earlySupported).symm
private theorem expectedFailure : early.verify = true := by rfl'
example : ProgramCorrect earlySource earlyTarget := earlyMatched.correct expectedFailure

private theorem faultSupported : (readPair badSource badTarget).isSome = true := by rfl'
private def fault := (readPair badSource badTarget).get faultSupported
private theorem faultMatched : Corresponds badSource badTarget fault :=
  readPair_iff.mp (Option.some_get faultSupported).symm
private def witness : Observation := ⟨0, none, 0, 1, none, none⟩
private theorem failed : fault.counterexample = some witness := by rfl'
example : ¬ProgramCorrect badSource badTarget := faultMatched.refuted failed
example : Counterexample badSource badTarget fault witness := faultMatched.exposes failed

private def counter : Program := ⟨letters "Base", letters "Counter", letters "x", letters "delta",
  letters "score", letters "x", 0, .add, 1, false, .input, .add, .add, .input, .lit 2⟩
private def broken : Program := { counter with early := true }

example : normal.program = counter := by rfl'
example : early.program = broken := by rfl'
example : fault.program = broken := by rfl'

-- On success, the base result becomes the initial #delta before step
-- is assigned, so score(x) = (x + 1) + ((x + 1) + 2).
example (s : Heap) (x : Int) :
    counter.invoke x s = some ⟨counter.childHeap s x, .ok (.big (2*x+4)),
      counter.parentLog x ++ counter.childLog x ++ dispatch⟩ := by
  have eq : counter.result x = 2*x+4 := by
    change (x+1) + ((x+1)+2) = _
    omega
  rw [Program.executed, Program.outcome, eq]
  rfl

-- A virtual call in the base constructor reaches the override before
-- the derived fields exist. The seed and base slot remain observable.
example (s : Heap) (x : Int) :
    broken.invoke x s =
      some ⟨broken.parentHeap s x, .error (.error .typeError), broken.parentLog x ++ dispatch⟩ ∧
    extract x (broken.outcome s x) = some ⟨x, none, x, x+1, none, none⟩ := by
  refine ⟨(broken.stopped s x rfl).1, ?_⟩
  rw [Program.extracted]
  rfl

private def exampleJS (decl := "step;") (lower := "this.seed=seed;")
    (body := "super(seed);this.step=step;") (update := "+=")
    (field := "#delta") (read := "super.value()+this.#delta") := readJS (letters
  ("class Base{seed;#x=0n;constructor(seed){" ++ lower ++ "this.#x=this.seed+1n;}
    value(){return this.#x;}}
  class Counter extends Base{" ++ decl ++ field ++ "=super.value();
    constructor(seed,step){" ++ body ++ "this.#delta" ++ update ++ "this.step;}
    value(){return " ++ read ++ ";}}
  export function score(x){return new Counter(x,2n).value();}
  function score_ensures(x,result){return result===2n*x+4n;}"))

example : (exampleJS (decl := "step;")).any File.verify = true := by rfl'
example : exampleJS (decl := "") = none := by rfl'
example : exampleJS (lower := "") = none := by rfl'
example : exampleJS (lower := "this.seed=0n;") = none := by rfl'
example : exampleJS (body := "super(seed);") = none := by rfl'
example : exampleJS (body := "this.step=step;super(seed);") = none := by rfl'
example : exampleJS (body := "super(seed);this.step=seed;") = none := by rfl'
example : exampleJS (body := "super(seed);super(seed);this.step=step;") = none := by rfl'
example : exampleJS (update := "+ =") = none := by rfl'
example : exampleJS (field := "# delta") = none := by rfl'
example : exampleJS (read := "super.value()+this.#x") = none := by rfl'
example : exampleJS (read := "\nsuper.value()+this.#delta") = none := by rfl'
example : exampleJS (read := "\rsuper.value()+this.#delta") = none := by rfl'
example : exampleJS (read := "\r\nsuper.value()+this.#delta") = none := by rfl'
example : readPair source badTarget = none := by rfl'
example : readPair earlySource badTarget = none := by rfl'
example : readTS target = none := by rfl'
example : readJS source = none := by rfl'

end ECMA.Objects.Construction.ReadTests
