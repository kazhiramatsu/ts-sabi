import OverloadRead

namespace OverloadCases
open ECMA.Overloads
open ECMA.Assertions (Input Sample samples)

private def display (name : List Nat) := String.ofList (name.map Char.ofNat)

-- First the complete partition used for verdicts. Then other payloads,
-- callable objects and distinct identities in the same classes.
private def inputs : List Input := samples.map Sample.value ++ [
  .prim (.num .nan), .prim (.num .negZero),
  .prim (.num (.ord 9218868437227405312)), .prim (.num (.ord (-9218868437227405312))),
  .prim (.num (.ord 1)), .prim (.big (2^180)), .prim (.big (-(2^180))),
  .prim (.str [0xd800]), .prim (.str [0xd83d, 0xde00]), .prim (.sym 123),
  .obj 1, .obj 2, .fn 3, .obj 4, .fn 5]

private def render : Input → String
  | .prim (.str s) => (Returned.text s).tokens
  | .prim (.num .nan) => "num NaN"
  | .prim (.num .negZero) => "num -0"
  | .prim (.num (.ord rank)) => "num " ++ toString rank
  | .prim (.big n) => (Returned.big n).tokens
  | .prim (.bool b) => (Returned.bool b).tokens
  | .prim (.sym id) => "symbol " ++ toString id
  | .prim .null => "null"
  | .prim .undef => "undef"
  | .obj id => "object " ++ toString id
  | .fn id => "function " ++ toString id

private def verdict : Option Witness → String
  | none => "ok"
  | some w => w.input.label ++ " " ++ render (w.returned.value w.input.value)

def run (paths : List String) : IO Unit := do
  for path in paths do
    let ts := Source.letters (← IO.FS.readFile (path ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (path ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("Unmatched overload " ++ path))
    let some p := readJS js | throw (IO.userError "Unreadable emitted code")
    let some stem := (System.FilePath.mk path).fileName | throw (IO.userError "No base name")
    IO.println s!"{stem} {f.count} {f.verify}"
    for (clause, name) in f.clauses.zip f.names do
      let key := display name
      IO.println s!"{stem} {key} {verdict (clause.verdict p)}"
      for (value, i) in inputs.zipIdx do
        let some out := p.invoke p.name value | throw (IO.userError "Unreachable exported name")
        let actual := render out
        unless actual == render (f.script.execute value) do
          throw (IO.userError "Source and emitted results differed")
        let input := clause.argument.holds value
        let result := clause.result.holds out
        IO.println s!"{stem} {key} {i} {input} {result} {actual}"

end OverloadCases

def main := OverloadCases.run
