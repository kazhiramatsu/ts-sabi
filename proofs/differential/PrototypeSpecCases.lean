import ObjectPrototypeSpecRead

/- Exercise the original files and source-level variations. Inputs
   include a child-of-a-child cycle, existing and fresh null parents,
   non-enumerable accessors, and a prototype that is the class's own. -/
namespace PrototypeSpecCases
open ECMA.Objects ECMA.Objects.Prototypes
open ECMA.Objects.Prototypes.Spec

private def site := Witness.site
private def noHooks : Hooks := fun _ _ _ => unsupported
private def props (n bit : Nat) : List (Key × Descriptor) :=
  if n.testBit bit then
    let kind := if n.testBit 6 then Property.accessor (some 8) none
      else Property.data (.big (2^130)) false
    [(key, ⟨kind, n.testBit 7, false⟩)]
  else []

private def previous (n kind : Nat) : Option Ref :=
  if kind = 5 then none else if n.testBit 7 then some 11 else some 1

private def candidate (n kind : Nat) : Option Ref :=
  match kind with
  | 0 => previous n kind
  | 1 => if n.testBit 7 then some 12 else some 2
  | 2 => some 0
  | 3 => some 10
  | 4 | 5 => none
  | 6 => some 3
  | _ => some 13

private def initial (n kind : Nat) : Heap
  | 0 => {proto := previous n kind, extensible := n.testBit 0, props := props n 1}
  | 1 => {proto := if n.testBit 4 then some 3 else none, props := props n 2}
  | 2 => {proto := if n.testBit 5 then some 3 else none, props := props n 3}
  | 9 => {proto := some 0}
  | 10 => {proto := some 9}
  | 11 => {proto := some 1}
  | 12 => {proto := some 2}
  | 13 => {proto := some 3}
  | _ => {}

private def profile (s : Heap) (p : Option Ref) : Option Profile := do
  let safe ← safeParent s 0 8 p
  let same := (s 0).proto == p
  let place := if same then Position.same else if safe then .separate else .cycle
  let selected := if safe && (s 0).extensible then p else (s 0).proto
  return ⟨place, (s 0).extensible, ((s 0).own key).isSome,
    ← hasAlong s key 8 selected, ← inherits s site.cls.prototype 8 selected⟩

private def observe (f : Spec.File) (n kind : Nat) : IO String := do
  let s := site.install ⟨6,7⟩ (initial n kind)
  let p := candidate n kind
  let some d := profile s p | throw (IO.userError "incomplete traversal")
  let some ⟨_, .ok prior, [_]⟩ := f.probe.call noHooks site 8 0 s |
    throw (IO.userError "static call failed")
  let some out := f.invoke noHooks site 8 0 p s | throw (IO.userError "unknown operation")
  let .ok r := out.result | throw (IO.userError "unexpected throw")
  let o : Spec.Observation := ⟨d, r⟩
  unless o == f.observe d do throw (IO.userError "observation mismatch")
  let same := (out.heap 0).proto == (s 0).proto
  let linked := (out.heap 0).proto == p
  unless out.events.length == (if same then 1 else 2) do throw (IO.userError "log mismatch")
  return s!"{prior} {same} {linked} {r.accepted} {r.repeated} {r.matched} {r.result} {f.holds o}"

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected module paths")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := Spec.readPair ts js | throw (IO.userError ("unsupported pair " ++ stem))
    IO.println s!"{stem} verify {f.verify}"
    for n in [:256] do
      for kind in [:8] do
        IO.println s!"{stem} {n} {kind} {← observe f n kind}"

end PrototypeSpecCases

def main := PrototypeSpecCases.run
