import ObjectAssignRead

/- The first two literals are proofs/objects/assign.ts and its ESNext
   emission. The extra module tests multiple sources and nullish entries. -/
namespace ECMA.Objects.Assign.ReadTests
open Source

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

def source := letters
  "interface Cell {
    x: bigint;
    y: bigint;
}

export function copy(dst: Cell, src: Cell): Cell {
    return Object.assign(dst, src);
}
"

def emitted := letters
  "export function copy(dst, src) {
    return Object.assign(dst, src);
}
"

def copy : File :=
  ⟨letters "copy", letters "dst", [letters "dst", letters "src"], [.param (letters "src")]⟩

theorem matched : Corresponds source emitted copy := ⟨by rfl', by rfl'⟩
theorem verified : ProgramCorrect source emitted := matched.correct

def fromText : File := (readTS source).get (by rfl')
theorem from_text : Corresponds source emitted fromText := ⟨by rfl', by rfl'⟩

def args (dst src : Ref) : Env := fun name => if name = letters "dst" then dst else src

-- No restrictions on aliasing, signs, magnitudes, order, prototypes,
-- configurability, extensibility, private slots or other heap locations.
theorem copied (h : Hooks) {s : Heap} {dst src : Ref} {ld ls : Layout} {old fresh : Values}
    (target : s dst = ld.cell old) (input : s src = ls.cell fresh) :
    runFile (readJS emitted) (letters "copy") (ordinary h 1) (args dst src) s =
      some ⟨put s dst (ld.cell fresh), .ok (.ref dst), ls.events dst src fresh⟩ := by
  change runFile (readJS emitted) copy.name (ordinary h 1) (args dst src) s = _
  rw [(matched.call _ _).2]
  change objectAssign (ordinary h 1) dst [.ref src] s = _
  rw [objectAssign]
  have result := bind_ok (next := fun _ => objectAssign (ordinary h 1) dst [])
    (ys := []) (u := put s dst (ld.cell fresh)) (r := .ok (.ref dst))
    (assign_one h target input) rfl
  simpa using result

theorem self_copy (h : Hooks) {s : Heap} {dst : Ref} {l : Layout} {values : Values}
    (target : s dst = l.cell values) :
    runFile (readJS emitted) (letters "copy") (ordinary h 1) (args dst dst) s =
      some ⟨s, .ok (.ref dst), l.events dst dst values⟩ := by
  have unchanged : put s dst (l.cell values) = s := by
    rw [← target]
    funext i
    by_cases eq : i = dst <;> simp [put, eq]
  rw [copied h target target, unchanged]

theorem distinct (h : Hooks) {s : Heap} {dst src : Ref} {ld ls : Layout} {old fresh : Values}
    (target : s dst = ld.cell old) (input : s src = ls.cell fresh) (ne : src ≠ dst) :
    ∃ after, runFile (readJS emitted) (letters "copy") (ordinary h 1) (args dst src) s =
      some ⟨after, .ok (.ref dst), ls.events dst src fresh⟩ ∧
      after dst = ld.cell fresh ∧ after src = s src ∧ ∀ i, i ≠ dst → after i = s i :=
  ⟨_, copied h target input, put_here .., put_other _ _ ne, fun _ diff => put_other _ _ diff⟩

def multi := letters
  "interface Cell {
    y: bigint;
    x: bigint;
}

export function choose(dst: Cell, a: Cell, b: Cell): Cell {
    return Object.assign(dst, a, null, b, undefined, dst);
}
"

def multiEmitted := letters
  "export function choose(dst, a, b) {
    return Object.assign(dst, a, null, b, undefined, dst);
}
"

def choose : File :=
  ⟨letters "choose", letters "dst", [letters "dst", letters "a", letters "b"],
    [.param (letters "a"), .null, .param (letters "b"), .undef, .param (letters "dst")]⟩

theorem multiple : Corresponds multi multiEmitted choose := ⟨by rfl', by rfl'⟩
theorem multiple_verified : ProgramCorrect multi multiEmitted := multiple.correct

theorem latest (env : Env) (initial : Ref → Values) :
    let dst := env (letters "dst")
    let a := env (letters "a")
    let b := env (letters "b")
    lastValues env initial dst (initial dst) choose.sources =
      if b = dst then initial a else initial b := by
  by_cases a : env (letters "a") = env (letters "dst") <;>
    by_cases b : env (letters "b") = env (letters "dst") <;>
    simp only [lastValues, choose, List.filterMap_cons, List.filterMap_nil,
      Input.elsewhere, a, b, ↓reduceIte] <;> rfl

-- Outside the descriptor precondition the same parsed function still
-- dispatches actual methods. A failed write must retain the earlier copy.
private def blocked (old next : Int) : Heap
  | 0 => { props := [(x, data old true), (y, ⟨.data (.big 8) false, true, false⟩)] }
  | 1 => { props := [(x, data next true), (y, ⟨.accessor (some 3) none, true, true⟩)] }
  | _ => {}

private def partialCopy (next : Int) : Obj :=
  { props := [(x, data next true), (y, ⟨.data (.big 8) false, true, false⟩)] }

private def calls (next : Int) := [Event.keys 1 [x,y], .inspect 1 x, .define 0 x (.big next),
  .inspect 1 y, .call 3 (.ref 1) []]

theorem readonly_error (old next v : Int) :
    runFile (readJS emitted) (letters "copy") (ordinary (fun _ _ _ => ret (.big v)) 1)
      (args 0 1) (blocked old next) =
      some ⟨put (blocked old next) 0 (partialCopy next), .error (.error .typeError), calls next⟩ := by
  rw [matched.2]
  rfl'

private def throwing (why : Val) : Hooks := fun _ _ _ => do
  requireSet (writeData (.ref 2) x why)
  abrupt (.thrown why)

theorem getter_error (old next : Int) (why : Val) :
    runFile (readJS emitted) (letters "copy") (ordinary (throwing why) 1)
      (args 0 1) (blocked old next) =
      some ⟨put (put (blocked old next) 0 (partialCopy next)) 2 { props := [
          (x, ⟨.data why true, true, true⟩)] },
        .error (.thrown why), calls next ++ [.define 2 x why]⟩ := by
  rw [matched.2]
  rfl'

private def js (body : String) :=
  letters "export function copy(dst, src) {" ++ letters body ++ letters "}"

-- A different, valid JavaScript call cannot be justified by the source.
theorem changed :
    ¬ProgramCorrect source (js "return Object.assign(dst, dst);") := by
  rintro ⟨f, ⟨ts, emitted⟩, _⟩
  obtain rfl := Option.some.inj (ts.symm.trans matched.1)
  have different : readJS (js "return Object.assign(dst, dst);") ≠ some copy := by decide +kernel
  exact different emitted

example : readPair source emitted = some copy := readPair_iff.mpr matched
example : readTS emitted = none := by rfl'
example : readJS source = none := by rfl'
example : readJS (letters "export function copy(Object,src) { return Object.assign(Object,src); }") =
    none := by rfl'
example : readJS (letters "export function Object(dst, src) { return Object.assign(dst,src); }") =
    none := by rfl'
example : readJS (letters "export function f(d, undefined) { return Object.assign(d,undefined); }") =
    none := by rfl'
example : readJS (letters "export function f(d,d) { return Object.assign(d,d); }") = none :=
  by rfl'
example : readTS (letters "interface Cell { readonly x: bigint; y: bigint; }
  export function f(d: Cell, s: Cell): Cell { return Object.assign(d,s); }") = none := by rfl'
example : readTS (letters "interface Cell { x: number; y: bigint; }
  export function f(d: Cell, s: Cell): Cell { return Object.assign(d,s); }") = none := by rfl'
example : readTS (letters "interface Cell { x: bigint; x: bigint; }
  export function f(d: Cell, s: Cell): Cell { return Object.assign(d,s); }") = none := by rfl'
-- Source.lex retains a gap after return and Source.group turns it into
-- a semicolon before the call, in all three ASCII newline conventions.
example : readJS (js "return\nObject.assign(dst,src);") = none := by rfl'
example : readJS (js "return\rObject.assign(dst,src);") = none := by rfl'
example : readJS (js "return\r\nObject.assign(dst,src);") = none := by rfl'
example : readJS (js "return Object.assign(src,dst);") = none := by rfl'
example : readJS (js "return Object.assign(dst,missing);") = none := by rfl'
example : readJS (js "return Object.assign(dst,...src);") = none := by rfl'
example : readJS (js "return Object.assign(dst,src());") = none := by rfl'
example : readJS (js "return Reflect.assign(dst,src);") = none := by rfl'
example : readJS (js "return Object.assign(dst,src); sideEffect();") = none := by rfl'
example : readJS (emitted ++ letters "Object.assign = other;") = none := by rfl'

end ECMA.Objects.Assign.ReadTests
