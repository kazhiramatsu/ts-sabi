import ObjectProxyRead

/- The first two texts are proofs/objects/proxy.ts and the ESNext
   output from a strict tsc-rs invocation. -/
namespace ECMA.Objects.Proxy.SourceProgram.ReadTests
open Source
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def source := letters
  "interface Cell {
    x: bigint;
    y: bigint;
}

export function adjust(target: Cell, delta: bigint): bigint {
    const view = new Proxy(target, {
        get(t) {
            return t.y;
        },
        set(t, key, value: bigint) {
            t.y = t.y + value;
            return value !== 0n;
        }
    });
    view.x = delta;
    return view.x;
}
"

def emitted := letters
  "export function adjust(target, delta) {
    const view = new Proxy(target, {
        get(t) {
            return t.y;
        },
        set(t, key, value) {
            t.y = t.y + value;
            return value !== 0n;
        }
    });
    view.x = delta;
    return view.x;
}
"

def adjust : File :=
  ⟨letters "adjust", letters "target", letters "delta", letters "view",
    ⟨[letters "t"], .y⟩,
    ⟨[letters "t", letters "key", letters "value"],
      .binary .add .y .input, .compare false .input (.literal 0)⟩,
    true⟩

theorem matched : Corresponds source emitted adjust := ⟨by rfl', by rfl'⟩

theorem verified : ProgramCorrect source emitted := matched.correct

def fromText : File := (readTS source).get (by rfl')
theorem from_text : Corresponds source emitted fromText := ⟨by rfl', by rfl'⟩

variable {s : Heap} {a : Places} {c : Cell}

private theorem invoke (ok : Admitted s a c) (v : Int) :
    runFile (readJS emitted) (letters "adjust") a v s = some (adjust.outcome s a c v) :=
  (matched.total v ok).2

def events (a : Places) (c : Cell) (v : Int) : List Event :=
  [a.setCall v,.define a.target yKey (.big (c.y.value + v))]

-- The input and original y determine the effect even on failure.
theorem correlated (ok : Admitted s a c) (v : Int) :
    ∃ out, runFile (readTS source) (letters "adjust") a v s = some out ∧
      runFile (readJS emitted) (letters "adjust") a v s = some out ∧
      (out.heap a.target).own xKey = some c.x.descriptor ∧
      (out.heap a.target).own yKey =
        some ({c.y with value := if c.y.writable then c.y.value + v else c.y.value}).descriptor ∧
      (∀ other, other ≠ a.target → out.heap other = s other) ∧
      out.result = if c.y.writable && (v != 0) && c.x.permits v && c.x.permits (c.y.value + v)
        then .ok (.big (c.y.value + v)) else .error (.error .typeError) := by
  have values := adjust.values ok v
  refine ⟨_, (matched.total v ok).1, invoke ok v, ?_, ?_, fun _ ne => File.frame ne, ?_⟩
  · exact values.1.trans (by cases w : c.y.writable <;> rfl)
  · exact values.2.trans (by cases w : c.y.writable <;> rfl)
  · rw [File.result]
    simp [adjust,File.allowed,File.written,Cell.update,Verdict.eval,Expr.eval,Op.apply,
      Bool.and_assoc,bne]

theorem ordinary (ok : Admitted s a c) (writeY : c.y.writable = true)
    (writeX : c.x.writable = true) (v : Int) (ne : v ≠ 0) :
    runFile (readJS emitted) (letters "adjust") a v s =
      some ⟨write s a (c.update (c.y.value + v)), .ok (.big (c.y.value + v)),
        events a c v ++ [a.getCall]⟩ := by
  rw [invoke ok]
  simp [File.outcome, adjust, File.written, File.allowed, writeY, writeX, Field.permits,
    Expr.eval, Cell.update, Op.apply, Verdict.eval, ne, events]

theorem readonly (ok : Admitted s a c) (blocked : c.y.writable = false) (v : Int) :
    runFile (readJS emitted) (letters "adjust") a v s =
      some (failure s [a.setCall v]) := by
  rw [invoke ok]
  simp [File.outcome,blocked]

theorem falsy (ok : Admitted s a c) (canWrite : c.y.writable = true) :
    runFile (readJS emitted) (letters "adjust") a 0 s =
      some (failure (write s a (c.update (c.y.value + 0))) (events a c 0)) := by
  rw [invoke ok]
  simp [File.outcome, adjust, File.written, File.allowed, canWrite, Expr.eval, Cell.update,
    Verdict.eval, Op.apply, events]

-- A frozen x checks SameValue against the assigned value first. The
-- setter already wrote y, but the getter has not run.
theorem frozen_set (ok : Admitted s a c) (canWrite : c.y.writable = true)
    (fixed : c.x.configurable = false) (locked : c.x.writable = false)
    (v : Int) (different : v ≠ c.x.value) :
    runFile (readJS emitted) (letters "adjust") a v s =
      some (failure (write s a (c.update (c.y.value + v))) (events a c v)) := by
  rw [invoke ok]
  simp [File.outcome, adjust, File.written, File.allowed, canWrite, Expr.eval, Cell.update,
    Field.permits, fixed, locked, different, Op.apply, events]

-- Matching the frozen value passes [[Set]]. [[Get]] then rejects the
-- different sum. This failure has one more event than frozen_set.
theorem frozen_get (ok : Admitted s a c) (canWrite : c.y.writable = true)
    (fixed : c.x.configurable = false) (locked : c.x.writable = false)
    (nonzero : c.x.value ≠ 0) (different : c.y.value ≠ 0) :
    runFile (readJS emitted) (letters "adjust") a c.x.value s =
      some (failure (write s a (c.update (c.y.value + c.x.value)))
        (events a c c.x.value ++ [a.getCall])) := by
  have unequal : c.y.value + c.x.value ≠ c.x.value := by omega
  rw [invoke ok]
  simp [File.outcome, adjust, File.written, File.allowed, canWrite, Expr.eval, Cell.update,
    Field.permits, fixed, locked, nonzero, unequal, Op.apply, events, Verdict.eval, failure]

theorem matched_value (ok : Admitted s a c) (canWrite : c.y.writable = true)
    (nonzero : c.x.value ≠ 0) (zero : c.y.value = 0) :
    runFile (readJS emitted) (letters "adjust") a c.x.value s =
      some ⟨write s a (c.update c.x.value), .ok (.big c.x.value),
        events a c c.x.value ++ [a.getCall]⟩ := by
  rw [invoke ok]
  simp [File.outcome, adjust, File.written, File.allowed, canWrite, Expr.eval, Cell.update,
    Field.permits, nonzero, zero, Op.apply, events, Verdict.eval]

theorem unsupported_accessor {getter setter : Option Ref} {enumerable configurable : Bool}
    (accessor : (s a.target).own yKey =
      some ⟨.accessor getter setter,enumerable,configurable⟩) (v : Int) :
    runFile (readJS emitted) (letters "adjust") a v s = none := by
  change runFile (readJS emitted) adjust.name a v s = _
  rw [(matched.call a v).2]
  apply File.unsupported_layout
  have absent : field? (s a.target) yKey = none := by simp [field?,accessor]
  simp [layout,absent]

-- A different source has reversed trap order, a captured input in get,
-- multiplication, and a verdict depending on the new y.
def altSource := letters
  "interface Cell {
    y: bigint;
    x: bigint;
}

export function scale(cell: Cell, n: bigint): bigint {
    const p = new Proxy(cell, {
        set(t, prop, z: bigint, receiver) {
            t.y = (t.x - z) * t.y;
            return t.y === z;
        },
        get(t, prop, receiver) {
            return -t.y + n;
        }
    });
    p.x = n;
    return p.x;
}
"

def altEmitted := letters
  "export function scale(cell, n) {
    const p = new Proxy(cell, {
        set(t, prop, z, receiver) {
            t.y = (t.x - z) * t.y;
            return t.y === z;
        },
        get(t, prop, receiver) {
            return -t.y + n;
        }
    });
    p.x = n;
    return p.x;
}
"

def scale : File :=
  ⟨letters "scale", letters "cell", letters "n", letters "p",
    ⟨[letters "t",letters "prop",letters "receiver"], .binary .add (.neg .y) .input⟩,
    ⟨[letters "t",letters "prop",letters "z",letters "receiver"],
      .binary .mul (.binary .sub .x .input) .y, .compare true .y .input⟩, false⟩

theorem scaled : Corresponds altSource altEmitted scale := ⟨by rfl', by rfl'⟩
theorem scaled_correct : ProgramCorrect altSource altEmitted := scaled.correct

theorem after_write (ok : Admitted s a c) (canWrite : c.y.writable = true)
    (writeX : c.x.writable = true) (n : Int) (agree : (c.x.value - n) * c.y.value = n) :
    runFile (readJS altEmitted) (letters "scale") a n s =
      some ⟨write s a (c.update n),.ok (.big 0),
        [a.setCall n,.define a.target yKey (.big n),a.getCall]⟩ := by
  change runFile (readJS altEmitted) scale.name a n s = _
  rw [(scaled.total n ok).2]
  simp [File.outcome, scale, File.written, File.allowed, canWrite, writeX, Expr.eval, Cell.update,
    Field.permits, agree, Op.apply, Verdict.eval, show -n + n = 0 by omega]

private def js (traps : String) :=
  letters "export function adjust(target, delta) { const view = new Proxy(target, {" ++
    letters traps ++ letters "}); view.x = delta; return view.x; }"

private def changed := js
  "get(t) {return t.y;}, set(t,key,value) { t.y = t.y + value; return value === 0n; }"

theorem mismatch : ¬ ProgramCorrect source changed := by
  rintro ⟨other,⟨ts,target⟩,_⟩
  obtain rfl := Option.some.inj (ts.symm.trans matched.1)
  have different : readJS changed ≠ some adjust := by decide +kernel
  exact different target

example : readJS source = none := by rfl'
example : readTS emitted = none := by rfl'
example : readJS (emitted ++ letters "adjust(other,1n);") = none := by rfl'
example : readJS (js "get(t) { return t.y; }") = none := by rfl'
example : readJS (js "set(t,key,value) { t.y = value; return true; }") = none := by rfl'
example : readJS (js "get(t){return t.y;},set(t,k,d: bigint){t.y=d; return true;}") = none := by rfl'
example : readJS (js "get(t){return t.y;},set(t,k,d){t.x=d; return true;}") = none := by rfl'
example : readJS (js "get(t){return t.y;},set(t,k,d){t.y=d; return d == 0n;}") = none := by rfl'
example : readJS (js "get(t){return t.y;},set(t,k,d){t.y=d; return d !== 0;}") = none := by rfl'
example : readJS (js "get(t){return t.y;},set(t,k,d){t.y=d; return\ntrue;}") = none := by rfl'
example : readJS (js "get(t){return\nt.y;},set(t,k,d){t.y=d; return true;}") = none := by rfl'
example : readJS (js "get(t){return t.z;},set(t,k,d){t.y=d; return true;}") = none := by rfl'
example : readJS (js "get(t){return missing;},set(t,k,d){t.y=d; return true;}") = none := by rfl'
example : readJS (js "get(t,delta){return delta;},set(t,k,d){t.y=d; return true;}") = none := by rfl'
example : readJS (js "get(t){return t.x;},set(t,k,k){t.y=k; return true;}") = none := by rfl'
example : readJS (js "get(t){return t.x;},set(t,k,d){t.y=d; audit(); return true;}") = none := by rfl'
example : readJS (letters "export function adjust(Proxy,delta) { const view = new Proxy(Proxy, {
  get(t){return t.x;},set(t,k,d){t.y=d; return true;} }); view.x=delta; return view.x; }") =
    none := by rfl'

end ECMA.Objects.Proxy.SourceProgram.ReadTests
