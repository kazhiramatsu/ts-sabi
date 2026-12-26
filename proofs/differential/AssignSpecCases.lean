import ObjectAssignSpecRead

/- Enumerate every tuple of two or three references into a three-cell
   heap, varying descriptor flags and initial bigint values. -/
namespace AssignSpecCases
open ECMA.Objects ECMA.Objects.Assign
open ECMA.Objects.Assign.Spec

private def shape (n i : Nat) : Layout :=
  let flags := n + i * 7
  {reverse := flags.testBit 0, configX := flags.testBit 1,
    configY := flags.testBit 2, extensible := flags.testBit 3}

private def initial (n i : Nat) : Values :=
  let a : Int := i
  match n / 16 with
  | 0 => (2 * a, 2 * a + 1)
  | 1 => (-(2 ^ 130) + a, 2 ^ 131 - a)
  | 2 => (13, a)
  | _ => (0, 0)

private def state (obj : Obj) : Option String := do
  let some ⟨.data (.prim (.big a)) true, true, cx⟩ := obj.own x | none
  let some ⟨.data (.prim (.big b)) true, true, cy⟩ := obj.own y | none
  let reverse := obj.ownKeys == [y,x]
  _root_.guard (obj.proto.isNone && (reverse || obj.ownKeys == [x,y]))
  let flags := reverse.toNat + 2 * cx.toNat + 4 * cy.toNat + 8 * obj.extensible.toNat
  return s!"{a} {b} {flags}"

private def observe (f : Spec.File) (n : Nat) (a : Args) : IO String := do
  let env := f.env a
  let start : Heap := fun i => (shape n i).cell (initial n i)
  let methods := ordinary (fun _ _ _ => unsupported) 1
  let some out := f.program.invoke methods env start | throw (IO.userError "unsupported heap")
  let some o := extract f env start out | throw (IO.userError "unexpected completion")
  unless o == f.observe a (initial n) do throw (IO.userError "unexpected observation")
  let some cells := [0,1,2].mapM (fun i => state (out.heap i)) |
    throw (IO.userError "unexpected descriptor")
  return s!"{o.result} {String.intercalate " " cells} {f.holds o}"

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected module paths")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := Spec.readPair ts js | throw (IO.userError ("unsupported assign pair " ++ stem))
    IO.println s!"{stem} verify {f.verify}"
    for n in [:64] do
      for dst in [:3] do
        for src in [:3] do
          for other in (if f.third.isSome then [0,1,2] else [dst]) do
            let out ← observe f n ⟨dst, src, other⟩
            IO.println s!"{stem} {n} {dst} {src} {other} {out}"

end AssignSpecCases

def main := AssignSpecCases.run
