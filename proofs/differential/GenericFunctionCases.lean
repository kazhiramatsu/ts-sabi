import GenericFunctionRead

namespace GenericFunctionCases
open ECMA.GenericFunctions
open ECMA.Assertions (Input)
open ECMA.Overloads (Returned)

private def display (name : List Nat) := String.ofList (name.map Char.ofNat)

-- Other payloads sharing the branch classes used for the proof.
private def extra : List Input := [
  .prim (.num .nan), .prim (.num .negZero),
  .prim (.num (.ord 9218868437227405312)), .prim (.num (.ord (-9218868437227405312))),
  .prim (.num (.ord 1)), .prim (.big (2^180)), .prim (.big (-(2^180))),
  .prim (.str [0xd800]), .prim (.str [0xd83d, 0xde00]), .prim (.sym 123),
  .obj 2, .obj 3, .fn 4, .obj 5, .fn 6]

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
  | some w => s!"{w.input.label} {w.second} {w.singleton} {render (w.returned.value w.value)}"

private def call (p : List ECMA.Overloads.Script) (fn : ECMA.GenericFunctions.Function)
    (v : Input) : IO Input := do
  let some result := invoke p fn.body.name v | throw (IO.userError "No exported function")
  unless render result == render (fn.body.execute v) do
    throw (IO.userError "Source and emitted results differ")
  return result

def run (paths : List String) : IO Unit := do
  for path in paths do
    let ts := Source.letters (← IO.FS.readFile (path ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (path ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("Unmatched generic function " ++ path))
    let some p := readJS js | throw (IO.userError "Unreadable emitted code")
    unless typeCheck ts == f.verify do throw (IO.userError "Source-only verdict differs")
    let some stem := (System.FilePath.mk path).fileName | throw (IO.userError "No base name")
    IO.println s!"{stem} {f.count} {f.verify}"
    for fn in f.functions do
      let name := display fn.body.name
      IO.println s!"{stem} {name} {verdict fn.verdict}"
      for t in trials do
        let out ← call p fn t.value
        let admitted := fn.argument.holds t.value t.singleton
        let accepted := fn.result.holds out (t.contains out)
        let tag := s!"{t.input.label} {t.second} {t.singleton}"
        IO.println s!"{stem} {name} {tag} {t.allowed fn.upper} {admitted} {accepted} {render out}"
      for (v, i) in extra.zipIdx do
        IO.println s!"{stem} {name} extra {i} {render (← call p fn v)}"

end GenericFunctionCases

def main := GenericFunctionCases.run
