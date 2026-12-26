import EffectHeapRead
import EcmaSearch

/- The proposal is checked by the kernel against both complete files. -/
namespace ECMA.Effect.Heap

private def changeTag : Change → Nat
  | .addLeft => 0
  | .subLeft => 1
  | .addRight => 2
  | .subRight => 3

private def encodeFile (f : File) : List Nat :=
  [f.name, f.left, f.right, f.amount].flatMap Plan.ident ++
    [f.code.length] ++ f.code.map changeTag ++ f.postArgs.flatMap Plan.ident ++ Plan.expr f.post []

private def samples : List Int := [0, 1, -1, 2, -2]

private def witness (f : File) : Option (Bool × Int × Int × Int) := Id.run do
  for same in [true, false] do
    for n in samples do
      for x in samples do
        for y in (if same then [x] else samples) do
          if let some (.ok (.bool false)) := f.probe same n x y then return some (same,n,x,y)
  return none

def suggest : Option File → IO Unit
  | none => IO.println "heap unsupported"
  | some file => do
    IO.println ("heap " ++ String.intercalate " " ((encodeFile file).map toString))
    if let some (same,n,x,y) := witness file then
      IO.println s!"rejected {same.toNat} {n} {x} {y}"

end ECMA.Effect.Heap
