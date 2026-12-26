import ObjectCollections

/- CopyDataProperties snapshots ordinary own keys, so string names are
   inspected before symbols even when the first property was a symbol.
   These callbacks exercise the operational model outside the data-only
   precondition of the total collection length theorem. -/
namespace SpreadOrderCases
open ECMA.Objects ECMA.Objects.Collections
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

private def symbolKey : Key := .sym 0
private def stringKey : Key := .str [120]

private def getter (id : Ref) (shown := true) : Descriptor :=
  ⟨.accessor (some id) none, shown, true⟩

private def heap (name : String) : Heap
  | 0 =>
    let sym := (symbolKey, getter 2 (name != "symbol-first-hidden"))
    let str := (stringKey, getter 3)
    let extra := if name == "symbol-first-index" then [(Key.index 2, getter 4)] else []
    { proto := if name == "symbol-first-created-null" then none else some 8
      props := (if name == "string-first" then [str, sym] else [sym, str]) ++ extra }
  | 1 => { proto := some 8 }
  | _ => {}

private def hooks (name : String) : Hooks := fun f _ _ => do
  if f == 2 then
    if name == "symbol-first-throw" || name == "symbol-first-both-throw" then
      abrupt (.thrown (.big 7))
    else
      if name == "symbol-first-delete" then
        let _ ← ordinaryDelete 0 stringKey
      ret (.big 2)
  else if f == 3 then
    if name == "symbol-first-both-throw" then abrupt (.thrown (.big 8)) else ret (.big 1)
  else ret (.big 3)

private def key : Key → String
  | .sym 0 => "s"
  | .str [120] => "x"
  | .str [50] => "i"
  | _ => "?"

private def callName : Event → Option String
  | .call 2 (.ref 0) [] => some "s"
  | .call 3 (.ref 0) [] => some "x"
  | .call 4 (.ref 0) [] => some "i"
  | .call .. => some "?"
  | _ => none

private def copy (props : List (Key × Descriptor)) : String :=
  "ok " ++ String.intercalate "," (props.map fun (k, d) =>
    match d with
    | ⟨.data (.prim (.big v)) true, true, true⟩ => s!"{key k}={v}"
    | _ => "?")

private def operation (name : String) : Action Output :=
  if name == "symbol-first-assign" then do
    let _ ← objectAssign (ordinary (hooks name) 2) 1 [.ref 0]
    let s ← current
    ret (.copy (s 1).props)
  else Op.spread.run (hooks name) 2 0

private def observe (name : String) : Option String := do
  let out ← operation name (heap name)
  let result ← match out.result with
    | .ok (.copy props) => some (copy props)
    | .error (.thrown (.prim (.big v))) => some s!"throw {v}"
    | _ => none
  let calls := String.intercalate "," (out.events.filterMap callName)
  let remaining := String.intercalate "," ((out.heap 0).ownKeys.map key)
  return s!"{name} {result} {calls} {remaining}"

-- The later symbol callback deletes the source's x only after its
-- original value has been copied to the fresh object.
example : observe "symbol-first-delete" =
    some "symbol-first-delete ok x=1,s=2 x,s s" := by rfl'

example : observe "symbol-first-both-throw" =
    some "symbol-first-both-throw throw 8 x x,s" := by rfl'

def run (names : List String) : IO Unit := do
  if names.isEmpty then throw (IO.userError "expected scenario names")
  for name in names do
    let some observed := observe name | throw (IO.userError s!"unsupported scenario {name}")
    IO.println observed

end SpreadOrderCases

def main := SpreadOrderCases.run
