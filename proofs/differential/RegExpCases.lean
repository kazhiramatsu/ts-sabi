import RegExpExact

/- Read the two files separately. The generated inputs and returned witnesses
   are decimal UTF-16 units so lone surrogates reach both engines intact. -/
namespace RegExpCases
open ECMA.RegExp JSText

def parseInput (line : String) : Option Units := do
  if line == "-" then return []
  (line.splitOn ",").mapM fun part => do
    let code ← part.toNat?
    _root_.guard (code < 65536)
    return code.toUInt16

def observe (f : File) (xs : Units) : String :=
  (if f.returned xs then "1" else "0") ++ (if f.wanted xs then "1" else "0")

def inspect (stem : String) (inputs : List Units) : IO Unit := do
  let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
  let js := Source.letters (← IO.FS.readFile (stem ++ ".js"))
  let some f := readPair ts js | throw (IO.userError ("decode failed " ++ stem))
  let observations := String.join (inputs.map (observe f))
  match f.findExact with
  | none =>
      unless inputs.all f.judge do throw (IO.userError ("invalid acceptance " ++ stem))
      IO.println ("ok " ++ observations)
  | some xs =>
      if f.judge xs then throw (IO.userError ("spurious witness " ++ stem))
      let word := "[" ++ String.intercalate "," (xs.map toString) ++ "]"
      IO.println (word ++ " " ++ observe f xs ++ " " ++ observations)

def run : List String → IO Unit
  | file :: stems => do
      let lines := (← IO.FS.readFile file).splitOn "\n"
      let some inputs := lines.mapM parseInput | throw (IO.userError "invalid input")
      for stem in stems do inspect stem inputs
  | [] => throw (IO.userError "missing inputs")

end RegExpCases

def main := RegExpCases.run
