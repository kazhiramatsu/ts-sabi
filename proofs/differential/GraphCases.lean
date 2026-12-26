import ObjectGraphRead

/- Compare identity, key order, descriptor flags and every reachable
   value. Keep references captured at function entry, so detached
   objects are still observable after a reference is overwritten. -/
namespace GraphCases
open ECMA.Objects ECMA.Objects.Graph

private def samples : List Int := [-(2^160), -11, -1, 0, 1, 7, 10^30, 2^160]

private def visit (s : Heap) : Nat → List Ref → Ref → IO (List Ref)
  | 0, _, _ => throw (IO.userError "bad graph depth")
  | n + 1, seen, r => do
    if seen.contains r then return seen
    let mut refs := seen ++ [r]
    for key in (s r).ownKeys do
      if let some ⟨.data (.ref dst) _, _, _⟩ := (s r).own key then
        refs ← visit s n refs dst
    return refs

private def label (ids : List Ref) (r : Ref) : IO String := do
  unless ids.contains r do throw (IO.userError "unknown object")
  return s!"r{ids.idxOf r}"

private def text : Key → IO String
  | .str units => pure (String.ofList (units.map fun u => Char.ofNat u.toNat))
  | .sym _ => throw (IO.userError "unexpected symbol")

private def row (ids : List Ref) (obj : Obj) : IO String := do
  let shape ← match obj.proto with
    | some 0 => pure "O"
    | some 1 => pure "A"
    | _ => throw (IO.userError "bad graph prototype")
  let keys := obj.ownKeys
  let mut entries := []
  for k in keys do
    let some ⟨.data v w, e, c⟩ := obj.own k | throw (IO.userError "missing data descriptor")
    let flags := (if w then "w" else "-") ++ (if e then "e" else "-") ++
      (if c then "c" else "-")
    let value ← match v with
      | .ref r => label ids r
      | .prim (.big n) => pure s!"b{n}"
      | .prim (.num _) => do
        let size := keys.length - 1
        unless k == Dense.lengthKey && v.same (.prim (.num (.fromBig size))) do
          throw (IO.userError "wrong array length")
        pure s!"n{size}"
      | _ => throw (IO.userError "unexpected cell")
    entries := entries ++ [s!"{← text k}:{flags}:{value}"]
  return shape ++ "[" ++ String.intercalate "," entries ++ "]"

private def snapshot (ids : List Ref) (s : Heap) : IO String := do
  let entries ← ids.mapM (fun r => row ids (s r))
  return String.intercalate "|" entries

private def evaluate (f : File) (reading : Option File) (ids : List Ref) (x : Int) :
    IO (Int × String) := do
  let some out := runFile reading f.name x | throw (IO.userError "unsupported graph")
  let .ok value := out.result | throw (IO.userError "unexpected exception")
  let after ← snapshot ids out.heap
  let some heap := Replay.replay (allocate f.program.cells x) out.events |
    throw (IO.userError "unreplayable graph")
  unless (← snapshot ids heap) == after do throw (IO.userError "replay mismatch")
  return (value, after)

-- For scripts containing bindings, patterns or spreads, also compare the final
-- environment. An integer binding is a snapshot. A reference binding
-- remains an alias until that specific variable is overwritten.
private def context (f : File) (x : Int) (s : Heap) : IO (List Ref × String × String) := do
  let dynamic := f.program.stmts.any fun stmt => match stmt with
    | .bind .. | .spread .. | .merge .. | .init .. | .assignResult .. | .recordSource .. => true
    | _ => false
  let roots := f.bindings.map (fun p => Val.ref p.2)
  let (values, state) ← if dynamic then do
    let some out := Graph.run x empty f.program.stmts s |
      throw (IO.userError "unsupported binding")
    let .ok env := out.result | throw (IO.userError "missing variable environment")
    let slots := (List.range f.program.stmts.length).filterMap env
    pure (roots ++ slots, out.heap)
  else pure (roots, s)
  let refs := values.filterMap fun val => match val with
    | .ref r => some r
    | _ => none
  let ids ← refs.foldlM (visit state (f.program.cells.length + 1)) []
  if !dynamic && ids.length != f.program.cells.length then
    throw (IO.userError "uncaptured literal")
  let names ← values.mapM fun val => match val with
    | .ref r => label ids r
    | .prim (.big n) => pure s!"b{n}"
    | _ => throw (IO.userError "unsupported local value")
  let before ← if dynamic then pure "locals" else snapshot ids s
  return (ids, String.intercalate "," names, before)

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected module paths")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("unsupported graph " ++ stem))
    let src := readTS ts
    let dst := readJS js
    IO.println s!"{stem} verify {f.verify}"
    for x in samples do
      let s := allocate f.program.cells x
      let (ids, names, before) ← context f x s
      let (value, after) ← evaluate f src ids x
      let actual ← evaluate f dst ids x
      unless actual == (value, after) && (f.observe x).result == value do
        throw (IO.userError "graph evaluation mismatch")
      IO.println s!"{stem} {x} {value} {f.holds ⟨x,value⟩} {names} {before} {after}"

end GraphCases

def main := GraphCases.run
