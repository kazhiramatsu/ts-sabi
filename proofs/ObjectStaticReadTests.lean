import ObjectStaticRead

namespace ECMA.Objects.Statics.ReadTests
open Source

set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

private def ts := letters "class Base {
    static #n: bigint = 2n;
    static {
        this.#n += 3n;
    }
    static get value(): bigint {
        return Base.#n;
    }
    static has(item: object): boolean {
        return #n in item;
    }
}

class Counter extends Base {
    static #n: bigint = 4n;
    static {
        this.#n += super.value;
    }
    static step(delta: bigint): bigint {
        if (super.has(this) || !(#n in this)) {
            return 0n;
        }
        this.#n += delta;
        return this.#n + super.value;
    }
}

export function tick(delta: bigint): bigint {
    return Counter.step(delta);
}

function tick_ensures(
    initial: bigint,
    base: bigint,
    before: bigint,
    delta: bigint,
    after: bigint,
    result: bigint,
    baseBrand: boolean,
    ownBrand: boolean
): boolean {
"
private def js := letters "class Base {
    static #n = 2n;
    static {
        this.#n += 3n;
    }
    static get value() {
        return Base.#n;
    }
    static has(item) {
        return #n in item;
    }
}
class Counter extends Base {
    static #n = 4n;
    static {
        this.#n += super.value;
    }
    static step(delta) {
        if (super.has(this) || !(#n in this)) {
            return 0n;
        }
        this.#n += delta;
        return this.#n + super.value;
    }
}
export function tick(delta) {
    return Counter.step(delta);
}
function tick_ensures(initial, base, before, delta, after, result, baseBrand, ownBrand) {
"

private def source := ts ++ letters "    return initial === 9n && base === 5n && !baseBrand && ownBrand &&
        after === before + delta && result === after + base;
}
"
private def emitted := js ++ letters "    return initial === 9n && base === 5n && !baseBrand && ownBrand &&
        after === before + delta && result === after + base;
}
"

private theorem accepted : (readPair source emitted).isSome = true := by rfl'
private def file := (readPair source emitted).get accepted
private theorem pair : Corresponds source emitted file :=
  readPair_iff.mp (Option.some_get accepted).symm
private theorem checked : file.verify = true := by rfl'
example : ProgramCorrect source emitted := pair.correct checked
example (c : Client) : ∀ o ∈ (c.trace file.program).replies, file.holds o = true :=
  file.history_iff.mp checked c

private def badSource := ts ++ letters "    return initial === 9n && base === 5n && !baseBrand && ownBrand &&
        after === initial + delta && result === after + base;
}
"
private def badEmitted := js ++ letters "    return initial === 9n && base === 5n && !baseBrand && ownBrand &&
        after === initial + delta && result === after + base;
}
"
private theorem supported : (readPair badSource badEmitted).isSome = true := by rfl'
private def fault := (readPair badSource badEmitted).get supported
private theorem matched : Corresponds badSource badEmitted fault :=
  readPair_iff.mp (Option.some_get supported).symm
private def witness : Observation := ⟨9, 5, 10, 0, 10, 15, false, true⟩
private theorem failed : fault.counterexample = some witness := by rfl'
example : ¬ProgramCorrect badSource badEmitted := matched.refuted failed
example : Counterexample badSource badEmitted fault witness := matched.exposes failed

private def counter : Program :=
  ⟨letters "Base", letters "Counter", letters "item", letters "delta", letters "tick",
    letters "delta", 2, .add, 3, 4, .add, .add, .add⟩

example : file.program = counter := by rfl'
example : fault.program = counter := by rfl'
example : counter.seed witness.before = 1 := by rfl'

private def adaptive : Client :=
  .send 4 fun first => .send (-first) fun second => .send (second + 7) fun _ => .stop

private def results (c : Client) := do
  let out ← c.run counter (fun _ => {})
  let .ok values := out.result | none
  return (values.map Observation.result, out.events.length)

example : results .stop = some ([], 5) := by rfl'
example : results (.fixed [1, 0]) = some ([15, 15], 13) := by rfl'
example : results adaptive = some ([18, 0, 7], 17) := by rfl'
example : (adaptive.trace counter).final = 2 := by rfl'
example (v : Int) (s : Heap) :
    privateIn Classes.baseBrand selfRef (counter.state s v) = ret false (counter.state s v) :=
  (counter.brands s v).2.2.1

private def condition (formula : String) := readJS (js ++ letters ("return " ++ formula ++ ";}"))
example : (condition "baseBrand === false && ownBrand === true").any File.verify = true := by rfl'
example : (condition "after * 2n === before + before + 2n * delta").any File.verify =
    true := by rfl'
example : (condition "result === after - base").any File.verify = false := by rfl'
example : condition "result == after" = none := by rfl'
example : condition "result === after * before" = none := by rfl'
example : condition "result === unknown" = none := by rfl'
example : condition "result === after; return true" = none := by rfl'
example : condition "\nafter === before" = none := by rfl'
example : condition "\rafter === before" = none := by rfl'
example : condition "\r\nafter === before" = none := by rfl'
example : readPair source badEmitted = none := by rfl'
example : readJS source = none := by rfl'
example : readTS emitted = none := by rfl'

private def variant (init := "2n") (slot := "#n") (assignment := "+=")
    (getter := "Base.#n") (guard := "super.has(this) || !(#n in this)") :=
  readJS (letters ("class Base {
    static #n=" ++ init ++ ";
    static {this.#n+=3n;}
    static get value(){return " ++ getter ++ ";}
    static has(item){return #n in item;}
  }
  class Counter extends Base {
    static " ++ slot ++ "=-4n;
    static {this.#n-=super.value;}
    static step(x){
      if (" ++ guard ++ ") {return 0n;}
      this.#n " ++ assignment ++ " x;
      return this.#n-super.value;
    }
  }
  export function tick(d){return Counter.step(d);}
  function tick_ensures(initial,base,before,d,after,result,baseBrand,ownBrand){
    return initial === -9n && after === before - d && result === after - base;
  }"))

example : (variant (assignment := "-=")).any File.verify = true := by rfl'
example : variant "_2n" = none := by rfl'
example : variant "02n" = none := by rfl'
example : variant "2" = none := by rfl'
example : variant (slot := "# n") = none := by rfl'
example : variant (slot := "#m") = none := by rfl'
example : variant (assignment := "- =") = none := by rfl'
example : variant (assignment := "+\n=") = none := by rfl'
example : variant (getter := "this.#n") = none := by rfl'
example : variant (getter := "\r\nBase.#n") = none := by rfl'
example : variant (guard := "super.has(this) || #n in this") = none := by rfl'

end ECMA.Objects.Statics.ReadTests
