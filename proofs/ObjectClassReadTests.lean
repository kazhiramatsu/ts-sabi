import ObjectClassRead

/- Snapshots of proofs/objects/class.ts and the compiler's ESNext output. -/
namespace ECMA.Objects.Classes.ReadTests
open Source

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def source := letters
  "class Base {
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
def emitted := letters
  "class Base {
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

def adjust : File := ⟨letters "Base", letters "Child", letters "v", letters "v", 2, 1, .add,
  letters "adjust", letters "delta", letters "item", some .add⟩

theorem matched : Corresponds source emitted adjust := ⟨by rfl', by rfl'⟩

theorem certified : ProgramCorrect source emitted := matched.correct
theorem checked : readPair source emitted = some adjust := readPair_iff.mpr matched

def fromText : File := (readTS source).get (by rfl')
theorem from_text : Corresponds source emitted fromText := ⟨by rfl', by rfl'⟩

theorem observed (v : Int) (s : Heap) :
    runFile (readJS emitted) (letters "adjust") v s =
      some ⟨adjust.after s v, .ok (.big (3 + v)), [
        .privateAdd instanceRef baseBrand, .privateAdd instanceRef childBrand,
        .call 8 (.ref instanceRef) [], .call 6 (.ref instanceRef) [],
        .call 9 (.ref instanceRef) [.big (3 + v)], .call 7 (.ref instanceRef) [.big (2 + v)],
        .privateSet instanceRef baseBrand (.big (2 + v)),
        .call 8 (.ref instanceRef) [], .call 6 (.ref instanceRef) []]⟩ := by
  change runFile (readJS emitted) adjust.name v s = _
  rw [(matched.total v s).2, File.events, File.private_value]
  rfl'

theorem independent_slots (v : Int) (s : Heap) :
    let t := adjust.after s v
    privateFind t instanceRef baseBrand = some (.field (.big (2 + v))) ∧
    privateFind t instanceRef childBrand = some (.field (.big 1)) := by
  simp only [File.after, File.private_value]
  constructor <;> rfl'

theorem hidden (v : Int) :
    runFile (readJS emitted) (letters "Child") v = unsupported :=
  (matched.private_name (by decide +kernel) v).2

-- Test a reversed sign, explicit field types, override modifiers and a
-- direct setter call. The public value must round-trip for every input.
def reversed := letters
  "class Root {
    #n: bigint = -7n;
    get value(): bigint { return this.#n; }
    set value(input: bigint) { this.#n = input; }
}

class Offset extends Root {
    #n: bigint = -3n;
    override get value(): bigint { return super.value - this.#n; }
    override set value(k: bigint) { super.value = k + this.#n; }
}

export function replace(n: bigint): bigint {
    const c = new Offset();
    c.value = n;
    return c.value;
}
"
def reversedJS := letters
  "class Root {
    #n = -7n;
    get value() { return this.#n; }
    set value(input) { this.#n = input; }
}
class Offset extends Root {
    #n = -3n;
    get value() { return super.value - this.#n; }
    set value(k) { super.value = k + this.#n; }
}
export function replace(n) {
    const c = new Offset();
    c.value = n;
    return c.value;
}
"
def replace : File := ⟨letters "Root", letters "Offset", letters "input", letters "k", -7, -3, .sub,
  letters "replace", letters "n", letters "c", none⟩

theorem reverse_pair : Corresponds reversed reversedJS replace := ⟨by rfl', by rfl'⟩

theorem round_trip (v : Int) (s : Heap) :
    runFile (readJS reversedJS) (letters "replace") v s =
      some ⟨replace.after s v, .ok (.big v), replace.events v⟩ :=
  (reverse_pair.total v s).2

private def base (field := "#n = 2n;") (get := "return this.#n;") (set := "this.#n = v;") :=
  letters ("class Base { " ++ field ++ " get value() { " ++ get ++ " } set value(v) { " ++
    set ++ " } } ")

private def child (parent := "Base") (get := "return super.value + this.#n;")
    (set := "super.value = v - this.#n;") :=
  letters ("class Child extends " ++ parent ++ " { #n = 1n; get value() { " ++
    get ++ " } set value(v) { " ++ set ++ " } } ")

private def run (arg := "delta") (localName := "item") (init := "new Child()")
    (update := "item.value = item.value + delta;") (ret := "return item.value;") :=
  letters ("export function adjust(" ++ arg ++ ") { const " ++ localName ++ " = " ++
    init ++ "; " ++ update ++ " " ++ ret ++ " }")

private def js (b := base) (c := child) (f := run) := b ++ c ++ f

-- Valid modules can still fail to match the source, even when their
-- public names, private spellings and type-erased signatures coincide.
theorem changed : ¬ProgramCorrect source (js (base "#n = 3n;")) := by
  rintro ⟨f, ⟨ts, target⟩, _⟩
  obtain rfl := Option.some.inj (ts.symm.trans matched.1)
  have altered : readJS (js (base "#n = 3n;")) ≠ some adjust := by decide +kernel
  exact altered target

theorem decrement :
    readJS (js (f := run (update := "item.value = item.value - delta;"))) =
      some { adjust with change := some .sub } := by rfl'

example : readTS emitted = none := by rfl'
example : readJS source = none := by rfl'
example : readJS (emitted ++ letters "adjust(1n);") = none := by rfl'
example : readJS (js (base "# n = 2n;")) = none := by rfl'
example : readJS (js (base "#n = 02n;")) = none := by rfl'
example : readJS (js (base "#n = init();")) = none := by rfl'
example : readJS (js (base "#n = 2n; #n = 4n;")) = none := by rfl'
example : readJS (js (base (get := "return this.n;"))) = none := by rfl'
example : readJS (js (base (set := "this.#n = other;"))) = none := by rfl'
example : readJS (js (c := child "Other")) = none := by rfl'
example : readJS (js (c := child (get := "return this.value + this.#n;"))) = none := by rfl'
example : readJS (js (c := child (set := "super.value = v + this.#n;"))) = none := by rfl'
example : readJS (js (c := child (set := "this.value = v - this.#n;"))) = none := by rfl'
example : readJS (js (f := run "Child")) = none := by rfl'
example : readJS (js (f := run (localName := "Child"))) = none := by rfl'
example : readJS (js (f := run (init := "new Base()"))) = none := by rfl'
example : readJS (js (f := run (init := "new Child(1n)"))) = none := by rfl'
example : readJS (js (f := run (update := "item.value = missing;"))) = none := by rfl'
example : readJS (js (f := run (ret := "return item.#n;"))) = none := by rfl'
example : readJS (js (base (get := "return\nthis.#n;"))) = none := by rfl'
example : readJS (js (c := child (get := "return\rsuper.value + this.#n;"))) = none := by rfl'
example : readJS (js (f := run (ret := "return\r\nitem.value;"))) = none := by rfl'

end ECMA.Objects.Classes.ReadTests
