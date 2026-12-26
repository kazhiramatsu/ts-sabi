import ObjectClassSpecRead

namespace ECMA.Objects.Classes.Spec.ReadTests
open Source
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

-- Actual strict TypeScript and emitted JS for both fixtures. Only the
-- predicate differs, so the shared module prefix is pinned once.
private def src := letters "class Base {
    #n = 2n;

    get value(): bigint {
        return this.#n;
    }

    set value(v: bigint) {
        this.#n = v;
    }
}

class Child extends Base {
    #n = 1n;

    get value(): bigint {
        return super.value + this.#n;
    }

    set value(v: bigint) {
        super.value = v - this.#n;
    }
}

export function adjust(delta: bigint): bigint {
    const item = new Child();
    item.value = item.value + delta;
    return item.value;
}
"
private def js := letters "class Base {
    #n = 2n;
    get value() {
        return this.#n;
    }
    set value(v) {
        this.#n = v;
    }
}
class Child extends Base {
    #n = 1n;
    get value() {
        return super.value + this.#n;
    }
    set value(v) {
        super.value = v - this.#n;
    }
}
export function adjust(delta) {
    const item = new Child();
    item.value = item.value + delta;
    return item.value;
}
"
private def source := src ++ letters "
function adjust_ensures(
    delta: bigint,
    result: bigint,
    baseValue: bigint,
    childValue: bigint,
    calls: string
): boolean {
    return result === delta + 3n &&
        baseValue === delta + 2n &&
        childValue === 1n &&
        result === baseValue + childValue &&
        calls === \"child.get,base.get,child.set,base.set,child.get,base.get\";
}
"
private def emitted := js ++ letters "function adjust_ensures(delta, result, baseValue, childValue, calls) {
    return result === delta + 3n &&
        baseValue === delta + 2n &&
        childValue === 1n &&
        result === baseValue + childValue &&
        calls === \"child.get,base.get,child.set,base.set,child.get,base.get\";
}
"
private def badSource := src ++ letters "
function adjust_ensures(delta: bigint, result: bigint): boolean {
    return result === delta + 3n && result >= -1000000000000000000000000n;
}
"
private def badEmitted := js ++ letters "function adjust_ensures(delta, result) {
    return result === delta + 3n && result >= -1000000000000000000000000n;
}
"

private theorem accepted : (readPair source emitted).isSome = true := by rfl'
private def file := (readPair source emitted).get accepted
private theorem pair : Corresponds source emitted file :=
  readPair_iff.mp (Option.some_get accepted).symm
private theorem checked : file.verify = true := by rfl'

example : ProgramCorrect source emitted := pair.correct checked
example : check source emitted = true := program_iff.mpr (pair.correct checked)

private def log := "child.get,base.get,child.set,base.set,child.get,base.get"

-- All invocations establish the specified private slot and log values.
example (x : Int) (s : Heap) :
    ∃ out, runFile (readTS source) file.name x s = some out ∧
      runFile (readJS emitted) file.name x s = some out ∧
      extract x out = some ⟨x, x + 3, x + 2, 1, log⟩ := by
  obtain ⟨a, b, c⟩ := pair.executed x s
  exact ⟨_, a, b, c.trans (by
    have expected : file.program.expected x = 3 + x := by rfl'
    have stored : file.program.stored x = 2 + x := by
      rw [Classes.File.private_value]
      rfl'
    simp only [observe, expected, stored, Int.add_comm x]
    rfl')⟩

private theorem recognizes : (readPair badSource badEmitted).isSome = true := by rfl'
private def fault := (readPair badSource badEmitted).get recognizes
private theorem matched : Corresponds badSource badEmitted fault :=
  readPair_iff.mp (Option.some_get recognizes).symm
private def witness : Observation :=
  ⟨-1000000000000000000000004, -1000000000000000000000001,
    -1000000000000000000000002, 1, log⟩
private theorem failed : fault.counterexample = some witness := by rfl'

example : ¬ProgramCorrect badSource badEmitted := by
  intro good
  have bad : check badSource badEmitted = false := by rfl'
  rw [program_iff.mpr good] at bad
  contradiction

example (s : Heap) :
    ∃ out, runFile (readTS badSource) fault.name witness.input s = some out ∧
      runFile (readJS badEmitted) fault.name witness.input s = some out ∧
      extract witness.input out = some witness ∧ fault.holds witness = false :=
  ⟨_, matched.counterexample failed s⟩

-- The predicate is a private function, not another public operation.
example (x : Int) :
    runFile (readTS source) (letters "adjust_ensures") x = unsupported ∧
    runFile (readJS emitted) (letters "adjust_ensures") x = unsupported :=
  pair.private_name (by change letters "adjust_ensures" ≠ letters "adjust"; decide) x

private def tsTest (claim : String) := src ++ letters
    ("function adjust_ensures(delta: bigint, result: bigint): boolean {return " ++ claim ++ ";}")
private def jsTest (claim : String) := js ++ letters
    ("function adjust_ensures(delta, result) {return " ++ claim ++ ";}")
private def checkedTest (claim : String) := check (tsTest claim) (jsTest claim)
private def ext (claim : String) := js ++ letters
    ("function adjust_ensures(delta,result,baseValue,childValue,calls){return " ++ claim ++ ";}")
private def failure (claim : String) := (readJS (ext claim)).bind File.counterexample

-- Scale, grouping, both signs, strict comparisons and unequal slopes.
example : checkedTest "2n * (result - 3n) === delta * 2n && -result < -delta" = true := by rfl'
example : checkedTest "result > delta && delta <= result - 3n && -delta >= 3n - result" =
    true := by rfl'
example : failure "result === 3n" = some ⟨1, 4, 3, 1, log⟩ := by rfl'
example : failure "baseValue === childValue" = some ⟨0, 3, 2, 1, log⟩ := by rfl'
example : failure "result <= 103n" =
    some ⟨101, 104, 103, 1, log⟩ := by rfl'
example : failure "calls === 'base.get,child.get'" = some ⟨0, 3, 2, 1, log⟩ := by rfl'

-- The simple predicate has no private-slot or call-log parameters.
example : readJS (jsTest "baseValue === 2n") = none := by rfl'
example : readJS (jsTest "calls === 'child.set'") = none := by rfl'
example : readJS (jsTest "delta * result === 0n") = none := by rfl'
example : readJS (jsTest "result == delta + 3n") = none := by rfl'
example : readJS (jsTest "result === delta + 03n") = none := by rfl'
example : readJS (jsTest "result === delta + 3") = none := by rfl'
example : readJS (jsTest "result > = delta") = none := by rfl'
example : readJS (jsTest "result === delta; return true") = none := by rfl'
example : readJS (jsTest "\nresult === delta + 3n") = none := by rfl'
example : readJS (jsTest "\rresult === delta + 3n") = none := by rfl'
example : readJS (jsTest "\r\nresult === delta + 3n") = none := by rfl'
example : readJS (ext "calls === 'child.get\nbase.get'") = none := by rfl'
example : readJS (ext "childValue === this.#n") = none := by rfl'
example : readJS (js ++ letters
    "export function adjust_ensures(delta,result){return result===delta;}") = none := by rfl'
example : readJS (js ++ letters
    "function adjust_ensures(delta,result,childValue,baseValue,calls){return calls==='';}") =
    none := by rfl'
example : readTS (src ++ letters
    "function adjust_ensures(delta:bigint,result:number):boolean{return result===delta;}") =
    none := by rfl'
example : readTS emitted = none := by rfl'
example : readJS source = none := by rfl'
example : readJS js = none := by rfl'
example : readPair source badEmitted = none := by rfl'
example : readPair (tsTest "result===delta+3n") (jsTest "result===delta+2n") = none := by rfl'

end ECMA.Objects.Classes.Spec.ReadTests
