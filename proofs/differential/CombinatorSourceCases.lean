import PromiseCombinatorsRead

namespace CombinatorSourceCases
open ECMA.Objects ECMA.Promises ECMA.Promises.Combinators ECMA.Promises.Combinators.Source

private def big : Val → String
  | .prim (.big n) => toString n
  | _ => "unexpected value"

private def element (r : Session) (i : Nat) : String := Id.run do
  let a := r.frame.arena
  let some ⟨.data v true,true,true⟩ := (r.state.heap a.array).own (.index i)
    | return "missing entry"
  let .ref p := v | return big v
  if p != a.snapshot i then return "wrong identity"
  let o := r.state.heap p
  let some ⟨.data status true,true,true⟩ := o.own statusKey | return "missing status"
  let key := if status.same fulfilledText then valueKey else reasonKey
  if o.ownKeys != [statusKey,key] then return "wrong keys"
  let some ⟨.data value true,true,true⟩ := o.own key | return "missing payload"
  if status.same fulfilledText then return "+" ++ big value
  if status.same rejectedText then return "-" ++ big value
  return "wrong status"

private def array (r : Session) : String := Id.run do
  let o := r.state.heap r.frame.arena.array
  let n := r.frame.slots.length
  let some ⟨.data length true,false,false⟩ := o.own lengthKey | return "wrong length"
  if !length.same (.prim (.num (.fromBig n))) ||
      o.ownKeys != (List.range n).map Key.index ++ [lengthKey] then return "wrong shape"
  return "[" ++ String.intercalate "," ((List.range n).map (element r)) ++ "]"

private def observe (r : Session) : String := Id.run do
  let a := r.frame.arena
  match r.state.promises a.target with
  | some (.pending []) => return "pending"
  | some (.fulfilled (.ref p)) =>
    if p != a.array then return "wrong array"
    return "ok" ++ array r
  | some (.fulfilled v) => return "ok:" ++ big v
  | some (.rejected (.thrown (.ref p))) =>
    let some ⟨.data (.ref q) true,false,true⟩ := (r.state.heap p).own errorsKey
      | return "wrong errors descriptor"
    if p != a.aggregate || q != a.array then return "wrong AggregateError"
    return "errors" ++ array r
  | some (.rejected (.thrown v)) => return "reject:" ++ big v
  | _ => return "unexpected status"

private def samples : List Int :=
  [-340282366920938463463374607431768211457,-5,-1,0,1,17,340282366920938463463374607431768211457]

def run (files : List String) : IO Unit := do
  for (stem,i) in files.zipIdx do
    let ts := _root_.Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := _root_.Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("unmatched pair " ++ stem))
    for x in samples do
      let some r := registerAll f.kind (f.inputs x) | throw (IO.userError "no registration")
      let some t := runFile (some f) f.name x | throw (IO.userError "unsupported execution")
      unless t.state.jobs.isEmpty do throw (IO.userError "jobs left over")
      IO.println s!"{i} {x} {observe r} {observe t}"

end CombinatorSourceCases

def main (files : List String) : IO Unit := CombinatorSourceCases.run files
