import EffectSyntax
import EffectContract
import EcmaSearch

/- Search only proposes syntax. The certificate re-reads both texts
   and checks the full script, including all initializers and bodies. -/
namespace ECMA.Effect

private def encodeStmt : Stmt → List Nat → List Nat
  | .ret e, tail => 0 :: Plan.expr e tail
  | .write n rhs next, tail => 1 :: (Plan.ident n ++ Plan.expr rhs (encodeStmt next tail))
  | .bind n init next, tail => 2 :: (Plan.ident n ++ Plan.expr init (encodeStmt next tail))
  | .branch e yes no, tail => 3 :: Plan.expr e (encodeStmt yes (encodeStmt no tail))

private def encodeDecl (d : Decl) : List Nat :=
  [d.exported.toNat] ++ Plan.ident d.name ++ [d.params.length] ++
    d.params.flatMap Plan.ident ++ encodeStmt d.body []

private def encodeScript (m : Script) : List Nat :=
  [m.globals.length] ++ m.globals.flatMap (fun (n, v) => Plan.ident n ++ Plan.signed v) ++
    [m.decls.length] ++ m.decls.flatMap encodeDecl

def suggest : Option Script → IO Unit
  | none => IO.println "effects unsupported"
  | some m => IO.println ("effects " ++ String.intercalate " " ((encodeScript m).map toString))

-- Search is bounded independently of arity. The kernel must replay
-- every proposed rejection. No result says nothing about validity.
private def samples : List Int := [0, 1, -1, 2, -2]

private def rows : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 =>
    let rest := rows n
    samples.flatMap fun x => rest.map (x :: ·)

private def counterexample (names : List Ident) (t : Task) : Option (List Int) := Id.run do
  let width := names.length + t.fn.params.length
  let rejected := fun (row : List Int) =>
    let (before, args) := row.splitAt names.length
    judge names t (fromSnapshot names before) args == some false
  if width ≤ 4 then return (rows width).find? rejected
  -- For wider signatures, vary globals and arguments independently,
  -- then try changing individual positions from an all-zero baseline.
  for old in samples do
    for arg in samples do
      let row := List.replicate names.length old ++ List.replicate t.fn.params.length arg
      if rejected row then return some row
  let zeros := List.replicate width (0 : Int)
  for i in [:min width 64] do
    for x in samples.tail do
      let row := zeros.set i x
      if rejected row then return some row
  return none

def witness (m : Script) : IO Unit := do
  for t in m.tasks, index in [:m.tasks.length] do
    if let some row := counterexample m.names t then
      IO.println (String.intercalate " " ("witness" :: toString index :: row.map toString))

end ECMA.Effect
