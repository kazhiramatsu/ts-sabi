import TypeGuardsRead

namespace TypeGuardCases
open ECMA.TypeGuards
open ECMA.Assertions (Input)

private def inputs : List Input := samples.map Sample.value ++ [
  .prim (.num (.ord (-(Int.ofNat Rounding.infinity)))), .prim (.num (.ord 1)),
  .prim (.big (2^180)), .prim (.big (-(2^180))),
  .prim (.str [0xd800]), .prim (.str [0xd83d,0xde00]), .prim (.sym 7),
  .obj 1, .obj 2, .fn 3, .obj 4, .fn 5, .obj 6, .obj 7, .obj 8, .obj 9]

private def label : Option Witness → String
  | none => "ok"
  | some w => s!"{w.sample.label}:{w.actual}:{w.expected}"

def run (paths : List String) : IO Unit := do
  for (path,i) in paths.zipIdx do
    let text := Source.letters (← IO.FS.readFile path)
    let some file := readTS text | throw (IO.userError s!"Rejected type guard file {path}")
    for fn in file.functions do
      let name := String.ofList (fn.name.map Char.ofNat)
      let verdict := label fn.verdict
      let called := fn.hasInput
      for (v,j) in inputs.zipIdx do
        let .prim (.bool result) := fn.execute v | throw (IO.userError "Expected a Boolean")
        let fields := [toString i,name,toString j,toString called,toString (fn.argument.holds v),
          toString (fn.target.holds v),toString result,verdict]
        IO.println (String.intercalate " " fields)

end TypeGuardCases

def main := TypeGuardCases.run
