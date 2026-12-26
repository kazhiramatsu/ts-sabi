import GenericModuleMachine

namespace GenericModuleCases
open ECMA.GenericModules
open ECMA.Assertions (Input)

private def values : List Input := [
  .prim .undef, .prim .null, .prim (.num .nan), .prim (.num .negZero),
  .prim (.num (.ord 4607182418800017408)), .prim (.big 0), .prim (.big 1), .prim (.big (-1)),
  .prim (.str []), .prim (.str [97]), .prim (.str [98]), .prim (.bool false), .prim (.bool true),
  .prim (.sym 0), .prim (.sym 1), .obj 0, .fn 0, .obj 1, .fn 1]

private def calls := [] :: values.flatMap fun x =>
  [x] :: values.flatMap fun y => [[x, y], [x, y, x]]

private def primitive : Input → Option Primitive.Value
  | .prim v => some v
  | _ => none

private def same : Input → Input → Bool
  | .prim (.num a), .prim (.num b) => a.same b
  | .prim a, .prim b => ECMA.strict a b
  | .obj a, .obj b | .fn a, .fn b => a == b
  | _, _ => false

private def index (x : Input) : IO Nat := do
  let some i := values.findIdx? (same x) | throw (IO.userError "Unexpected value")
  return i

-- Check the whole-module selector and, for each primitive argument list,
-- actually step the independently parsed JS program to its certified cost.
private def observe (p : ECMA.Program) (code : List Script) (s : Script) (xs : List Input) :
    IO String := do
  let some observed := invoke code s.name xs | throw (IO.userError "Missing public export")
  unless same (s.execute xs) observed do throw (IO.userError "Source and emitted answers differ")
  let args := xs.mapM primitive
  if let some vs := args then
    let some f := ECMA.findProc p [] s.name | throw (IO.userError "Unknown procedure")
    let .done (.ok v) := ECMA.invoke p (ECMA.cost p f) [] s.name vs
      | throw (IO.userError "No machine result")
    unless same observed (.prim v) do throw (IO.userError "Abstract and small-step answers differ")
  return s!"{xs.length} {args.isSome} {← index observed}"

def run (paths : List String) : IO Unit := do
  for path in paths do
    let ts := Source.letters (← IO.FS.readFile (path ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (path ++ ".mjs"))
    let some file := readPair ts js | throw (IO.userError "Source and JS did not agree")
    let some code := readJS js | throw (IO.userError "Missing JS module")
    let some p := Machine.attach file.scripts js | throw (IO.userError "Machine alignment failed")
    let some stem := (System.FilePath.mk path).fileName | throw (IO.userError "No base name")
    IO.println s!"{stem} {file.count} {file.verify}"
    for fn in file.functions do
      let name := String.ofList (fn.body.name.map Char.ofNat)
      IO.println s!"{stem} {name} {fn.body.arity} {fn.verdict.isNone}"
      for (args, i) in calls.zipIdx do
        IO.println s!"{stem} {name} {i} {← observe p code fn.body args}"

end GenericModuleCases

def main := GenericModuleCases.run
