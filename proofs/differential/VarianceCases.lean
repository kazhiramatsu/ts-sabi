import VarianceProgram

namespace VarianceCases
open Source.Variance

private def ident (s : Ident) := String.ofList (s.map Char.ofNat)

private def label : Annotation → String
  | .covariant => "out"
  | .contravariant => "in"
  | .invariant => "in out"
  | .unannotated => "fixed"

-- Compare both closed instantiations independently of the annotation.
-- The fixture has at most one violating parameter in each declaration.
def run (input : String) : IO Unit := do
  let some f := Source.Variance.read (Source.letters input)
    | throw (IO.userError "Unsupported variance fixture")
  for d in f.declarations do
    for p in d.params do
      let small := fun (_ : Param) => narrow
      let big := fun q => if q = p then wide else narrow
      let unrelated := fun q => if q = p then Primitive.Ty.atom .num else narrow
      let others := fun q => if q = p then narrow else wide
      let alternate := if d.params.length == 1 then d.assigns unrelated small else d.assigns others big
      let issue := match d.failure with
        | some w => if w.selected = p then if w.reverse then "reverse" else "forward" else "ok"
        | none => "ok"
      IO.println (String.intercalate " " [ident d.name,ident p.name,label p.annotation,issue,
        toString (d.assigns small big),toString (d.assigns big small),
        toString (d.assigns small unrelated),toString alternate])

end VarianceCases

def main : IO Unit := do
  VarianceCases.run (← (← IO.getStdin).readToEnd)
