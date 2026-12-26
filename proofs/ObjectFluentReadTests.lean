import ObjectFluentRead

namespace ECMA.Objects.Fluent.ReadTests
open Source

set_option maxRecDepth 40000
set_option maxHeartbeats 6500000

private def tsSpec := letters "class Counter {
    ;
    #n = 1n;
    ;
    add(v: bigint): this {
        this.#n += v;
        return this;
    }
    ;
    get value(): bigint {
        return this.#n;
    }
    ;
}

class Repeater extends Counter {
    ;
    twice(v: bigint): this {
        return this.add(v).add(v);
    }
    ;
}

export function tally(x: bigint): bigint {
    const item = new Repeater();
    const result = item.add(x).twice(item.value + 1n).add(3n);
    return result === item ? result.value : 0n;
}

function tally_ensures(x: bigint, result: bigint): boolean {
    return result === 3n * x + 8n;
}
"
private def jsSpec := letters "class Counter {
    ;
    #n = 1n;
    ;
    add(v) {
        this.#n += v;
        return this;
    }
    ;
    get value() {
        return this.#n;
    }
    ;
}
class Repeater extends Counter {
    ;
    twice(v) {
        return this.add(v).add(v);
    }
    ;
}
export function tally(x) {
    const item = new Repeater();
    const result = item.add(x).twice(item.value + 1n).add(3n);
    return result === item ? result.value : 0n;
}
function tally_ensures(x, result) {
    return result === 3n * x + 8n;
}
"

private def tsDirect := letters "class Count {
    #n: bigint = -1n;

    add(delta: bigint): this {
        this.#n += delta;
        return this;
    }

    get value(): bigint {
        return this.#n;
    }
}

class Derived extends Count {
    twice(amount: bigint): this {
        return this.add(amount).add(amount);
    }
}

export function twiceCurrent(x: bigint): bigint {
    const item = new Derived();
    return item.add(x).twice(2n * x).add(item.value).value;
}

function twiceCurrent_ensures(x: bigint, result: bigint): boolean {
    return result === 10n * x - 2n;
}
"
private def jsDirect := letters "class Count {
    #n = -1n;
    add(delta) {
        this.#n += delta;
        return this;
    }
    get value() {
        return this.#n;
    }
}
class Derived extends Count {
    twice(amount) {
        return this.add(amount).add(amount);
    }
}
export function twiceCurrent(x) {
    const item = new Derived();
    return item.add(x).twice(2n * x).add(item.value).value;
}
function twiceCurrent_ensures(x, result) {
    return result === 10n * x - 2n;
}
"

private def tsFault := letters "class Counter {
    #n = 0n;
    add(v: bigint): this {
        this.#n += v;
        return this;
    }
    get value(): bigint {
        return this.#n;
    }
}

class Repeater extends Counter {
    twice(v: bigint): this {
        return this.add(v).add(v);
    }
}

export function once(x: bigint): bigint {
    const item = new Repeater();
    const last = item.add(x).twice(item.value);
    return last.value;
}

function once_ensures(x: bigint, result: bigint): boolean {
    return result === 4n * x;
}
"
private def jsFault := letters "class Counter {
    #n = 0n;
    add(v) {
        this.#n += v;
        return this;
    }
    get value() {
        return this.#n;
    }
}
class Repeater extends Counter {
    twice(v) {
        return this.add(v).add(v);
    }
}
export function once(x) {
    const item = new Repeater();
    const last = item.add(x).twice(item.value);
    return last.value;
}
function once_ensures(x, result) {
    return result === 4n * x;
}
"

example : ProgramCorrect tsSpec jsSpec := program_iff.mp (by rfl')
example : ProgramCorrect tsDirect jsDirect := program_iff.mp (by rfl')

private def bad := (readTS tsFault).get (by rfl')
private theorem wrong : Corresponds tsFault jsFault bad := readPair_iff.mp (by rfl')
example : Counterexample tsFault jsFault bad ⟨1,3⟩ := wrong.exposes (by rfl')
example : ¬ProgramCorrect tsFault jsFault := wrong.refuted (o := ⟨1,3⟩) (by rfl')

-- The argument getter runs once before twice is entered. Both inherited
-- calls receive that captured value and the very same derived object.
private def exampleProgram : Program :=
  ⟨0, [⟨.add, .input⟩, ⟨.twice, .value⟩], none⟩

example (s : Heap) : exampleProgram.invoke 2 s =
    some ⟨state s 6, .ok (.big 6),
      [.privateAdd 10 brand,
       .call 6 (.ref 10) [.big 2], .privateSet 10 brand (.big 2),
       .call 7 (.ref 10) [], .call 8 (.ref 10) [.big 2],
       .call 6 (.ref 10) [.big 2], .privateSet 10 brand (.big 4),
       .call 6 (.ref 10) [.big 2], .privateSet 10 brand (.big 6),
       .call 7 (.ref 10) []]⟩ := by
  rw [Program.executed]
  rfl'

-- An argument can throw after a write. This tests the generic call
-- semantics separately from the total closed expression grammar.
private def interrupted : Action Val := do
  privateSet Locals.noHooks (.ref receiver) brand (.big 9)
  abrupt (.thrown (.big 7))

example (s : Heap) (n : Int) : invoke methods receiver addKey interrupted (state s n) =
    some ⟨state s 9, .error (.thrown (.big 7)), [.privateSet receiver brand (.big 9)]⟩ := by
  apply argument_error (ys := [.privateSet receiver brand (.big 9)]) (inherited s n)
  have commit : put (state s n) receiver (instanceObj 9) = state s 9 := by
    funext r
    by_cases h : r = receiver <;> simp [state, put, h]
  rw [← commit]
  rfl'

example : call methods 6 (.ref 13) [.big 1] (fun _ => {}) =
    some ⟨(fun _ => {}), .error (.error .typeError), [.call 6 (.ref 13) [.big 1]]⟩ :=
  wrong_receiver _ _ _ rfl

private def compact (empty addBody typed twiceBody code : String) :=
  letters ("class A{" ++ empty ++ "#n=0n;" ++ empty ++ "add(v)" ++ typed ++
    "{" ++ addBody ++ "}" ++ empty ++ "get value(){return this.#n;}" ++ empty ++
    "}class B extends A{" ++ empty ++ "twice(v){" ++ twiceBody ++ "}" ++ empty ++
    "}export function f(x){const i=new B();" ++ code ++
    "}function f_ensures(x,result){return result===3n*x;}")

private def addBody := "this.#n+=v;return this;"
private def twiceBody := "return this.add(v).add(v);"
private def code := "return i.add(x).twice(i.value).value;"

example : ["", ";", ";;", ";;; ;"].all (fun gap =>
    (readJS (compact gap addBody "" twiceBody code)).any File.verify) = true := by decide +kernel

example : [
    compact "" addBody ":this" twiceBody code,
    compact "" "this.#n + = v;return this;" "" twiceBody code,
    compact "" "this.# n+=v;return this;" "" twiceBody code,
    compact "" "this.#n+=v;return\nthis;" "" twiceBody code,
    compact "" "this.#n+=v;return\r\nthis;" "" twiceBody code,
    compact "" "this.#n+=v;return new A();" "" twiceBody code,
    compact "" "this.#n+=v;return v;" "" twiceBody code,
    compact "" addBody "" "return this.add(v).add(this.value);" code,
    compact "" addBody "" "return this.add(v);" code,
    compact "" addBody "" twiceBody "const B=i.add(x);return B.value;",
    compact "" addBody "" twiceBody "return i.add(x,x).value;",
    compact "" addBody "" twiceBody "return i.add(1).value;",
    compact "" addBody "" twiceBody "return i.add(other.value).value;",
    compact "" addBody "" twiceBody "return i.add(x*x).value;",
    compact "" addBody "" twiceBody "return i.add(x).missing;",
    compact "" addBody "" twiceBody "return (i.add)(x).value;"
  ].all (fun source => (readJS source).isNone) = true := by decide +kernel

private def typed (annotation : String) :=
  letters ("class A{#n=0n;add(v:bigint)" ++ annotation ++ "{" ++ addBody ++
    "}get value():bigint{return this.#n;}}" ++
    "class B extends A{twice(v:bigint):this{" ++ twiceBody ++
    "}}export function f(x:bigint):bigint{const i=new B();" ++ code ++
    "}function f_ensures(x:bigint,result:bigint):boolean{return result===3n*x;}")

example : ProgramCorrect (typed ":this") (compact ";;" addBody "" twiceBody code) :=
  program_iff.mp (by rfl')
example : ["", ":A", ":B", ":any"].all (fun a => (readTS (typed a)).isNone) = true :=
  by decide +kernel

private def altered := compact "" addBody "" twiceBody "return i.add(x).twice(x).value;"
example : (readJS altered).any File.verify = true := by rfl'
example : readPair (typed ":this") altered = none := by decide +kernel

end ECMA.Objects.Fluent.ReadTests
