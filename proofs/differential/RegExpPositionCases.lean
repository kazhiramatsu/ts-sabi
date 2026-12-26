import RegExpPositionExact

/- Read the two files separately. The generated inputs and returned witnesses
   are decimal UTF-16 units so lone surrogates reach both engines intact. -/
namespace RegExpPositionCases
open ECMA.RegExp.Position JSText

def parseInput (line : String) : Option Units := do
  if line == "-" then return []
  (line.splitOn ",").mapM fun part => do
    let code ← part.toNat?
    _root_.guard (code < 65536)
    return code.toUInt16

private def observe (f : File) (xs : Units) : Option String := do
  let idx := f.returned xs
  let number := f.number xs
  _root_.guard (number.toBig? == some idx)
  let pass := f.post xs number
  _root_.guard (pass == (f.actual xs == f.wanted xs))
  let reference := (f.other xs).map toString |>.getD "-"
  return s!"{idx}:{reference}:{f.actual xs}:{f.wanted xs}:{pass}"

def inspect (stem : String) (inputs : List Units) : IO Unit := do
  let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
  let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
  let some f := readPair ts js | throw (IO.userError ("decode failed " ++ stem))
  let some traces := inputs.mapM (observe f) | throw (IO.userError ("bad position " ++ stem))
  let observations := String.intercalate "," traces
  match f.findExact with
  | none =>
      IO.println ("ok " ++ observations)
  | some xs =>
      let some record := observe f xs | throw (IO.userError ("bad witness " ++ stem))
      let word := "[" ++ String.intercalate "," (xs.map toString) ++ "]"
      IO.println (word ++ " " ++ record ++ " " ++ observations)

def run : List String → IO Unit
  | file :: stems => do
      let lines := (← IO.FS.readFile file).splitOn "\n"
      let some inputs := lines.mapM parseInput | throw (IO.userError "invalid input")
      for stem in stems do inspect stem inputs
  | [] => throw (IO.userError "missing inputs")

end RegExpPositionCases

def main := RegExpPositionCases.run
