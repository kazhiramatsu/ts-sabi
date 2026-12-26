import GenericPairRead

namespace GenericPairCases
open ECMA.GenericPairs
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
  | some w =>
    s!"{w.left.label} {w.right.label} {w.leftSingleton} {w.rightSingleton} {render w.output}"

private def call (scripts : List Script) (fn : ECMA.GenericPairs.Function) (x y : Input) :
    IO Input := do
  let some out := invoke scripts fn.body.name x y | throw (IO.userError "No exported function")
  unless render out == render (fn.body.execute x y) do
    throw (IO.userError "Source and emitted results differ")
  return out

def run (paths : List String) : IO Unit := do
  let values := ECMA.Assertions.samples.map (·.value) ++ extra
  for path in paths do
    let ts := Source.letters (← IO.FS.readFile (path ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (path ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("Unmatched pair selector " ++ path))
    let some scripts := readJS js | throw (IO.userError "Unreadable emitted code")
    unless typeCheck ts == f.verify do throw (IO.userError "Source-only verdict differs")
    let some stem := (System.FilePath.mk path).fileName | throw (IO.userError "No base name")
    IO.println s!"{stem} {f.count} {f.verify}"
    for fn in f.functions do
      let name := display fn.body.name
      IO.println s!"{stem} {name} {verdict fn.verdict}"
      for o in observations do
        let l := fn.firstTrial o
        let r := fn.secondTrial o
        let out ← call scripts fn l.value r.value
        let accepted := fn.result.holds out (l.contains out) (r.contains out)
        let labels := s!"{l.input.label} {r.input.label} {l.singleton} {r.singleton}"
        let status := s!"{fn.first.admits l} {fn.second.admits r} {accepted}"
        IO.println s!"{stem} {name} {labels} {status} {render out}"
      -- Cartesian product includes shared references, NaN, both zeros
      -- and inputs with the same primitive tag but different payloads.
      for (x, i) in values.zipIdx do
        for (y, j) in values.zipIdx do
          IO.println s!"{stem} {name} pair {i} {j} {render (← call scripts fn x y)}"

end GenericPairCases

def main := GenericPairCases.run
