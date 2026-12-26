import RegExpIndexProgram

/- Load strict TypeScript and emitted JavaScript independently. Record the
   Boolean and written index after each call, a read-only descriptor failure,
   and the actual function return and specification result. -/
namespace RegExpIndexCases
open ECMA.RegExp.Index JSText

private def starts : List JSNumber :=
  [.ord 0, .fromBig 1, .fromBig 2, .fromBig 3, .fromBig 7, .fromBig 16, .fromBig (-1),
   .negZero, .nan, .ord Rounding.infinity, .ord (-(Rounding.infinity : Int)),
   .ord 0x3ffc000000000000, .ord (-0x3ff8000000000000), .fromBig 9007199254740991]

private def parseInput (line : String) : Option Units := do
  if line == "-" then return []
  (line.splitOn ",").mapM fun part => do
    let code ← part.toNat?
    _root_.guard (code < 65536)
    return code.toUInt16

private def observe (f : File) (xs : Units) (start : JSNumber) : Option String := do
  let first := f.matcher.test xs ⟨start,true⟩
  let .ok a := first.result | none
  let second := f.matcher.test xs first.cell
  let .ok b := second.result | none
  let frozen := f.matcher.test xs ⟨start,false⟩
  let .error .typeError := frozen.result | none
  _root_.guard (frozen.cell == ⟨start,false⟩)
  let output := f.returned xs start
  let i ← first.cell.lastIndex.toBig?
  let j ← second.cell.lastIndex.toBig?
  let k ← output.toBig?
  return s!"{a}@{i},{b}@{j},TypeError,{k},{f.post xs output}"

private def inspect (stem : String) (words : List Units) : IO Unit := do
  let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
  let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
  let some f := readPair ts js | throw (IO.userError ("decode failed " ++ stem))
  IO.println (toString f.decideAll)
  for xs in words do
    for start in starts do
      let some result := observe f xs start | throw (IO.userError ("incomplete call " ++ stem))
      IO.println result

def run : List String → IO Unit
  | file :: stems => do
      let lines := (← IO.FS.readFile file).splitOn "\n"
      let some inputs := lines.mapM parseInput | throw (IO.userError "invalid input")
      for stem in stems do inspect stem inputs
  | [] => throw (IO.userError "missing inputs")

end RegExpIndexCases

def main := RegExpIndexCases.run
