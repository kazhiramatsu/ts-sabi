import PromiseCombinatorsTests

namespace PromiseCombinatorCases
open ECMA.Objects ECMA.Promises ECMA.Promises.Combinators ECMA.Promises.Combinators.Tests

private def primitive : Val → String
  | .prim (.big n) => toString n ++ "n"
  | .prim .undef => "undefined"
  | _ => "unexpected value"

private def element (r : Session) (index : Nat) : String := Id.run do
  let some v := entry (some r) index | return "missing"
  let .ref ref := v | return primitive v
  let some status := read r ref statusKey | return "missing status"
  let object := r.state.heap ref
  if object.proto != arena.objectProto then return "wrong prototype"
  if status.same fulfilledText && object.ownKeys == [statusKey, valueKey] then
    let some value := read r ref valueKey | return "missing value"
    return "fulfilled:" ++ primitive value
  if status.same rejectedText && object.ownKeys == [statusKey, reasonKey] then
    let some reason := read r ref reasonKey | return "missing reason"
    return "rejected:" ++ primitive reason
  return "wrong snapshot"

private def array (r : Session) : String := Id.run do
  let obj := r.state.heap arena.array
  let n := r.frame.slots.length
  let some ⟨.data length true, false, false⟩ := obj.own lengthKey | return "wrong length descriptor"
  if !length.same (.prim (.num (.fromBig n))) || obj.proto != arena.arrayProto ||
      obj.ownKeys != (List.range n).map Key.index ++ [lengthKey] then return "wrong array"
  return "[" ++ String.intercalate "," ((List.range n).map (element r)) ++ "]"

private def observe (run : Option Session) : String := Id.run do
  let some r := run | return "unsupported"
  let some result := status run | return "missing target"
  match result with
  | .pending _ => return "pending"
  | .fulfilled (.ref ref) => return if ref == arena.array then array r else "wrong reference"
  | .fulfilled value => return primitive value
  | .rejected (.thrown (.ref ref)) =>
    let error := r.state.heap ref
    let some ⟨.data (.ref errors) true, false, true⟩ := error.own errorsKey
      | return "wrong errors descriptor"
    if error.proto != arena.aggregateProto || errors != arena.array then return "wrong AggregateError"
    return "AggregateError" ++ array r
  | .rejected (.thrown value) => return "reject:" ++ primitive value
  | .rejected _ => return "unexpected rejection"

def run : IO Unit := do
  let test := fun name r => IO.println (name ++ " " ++ observe r)
  test "emptyAll" (empty .all)
  test "emptyAllSettled" (empty .allSettled)
  test "emptyAny" (empty .any)
  test "emptyRace" (empty .race)
  let ordinary := start {} .all arena [.undef] {}
  test "ordinaryNow" ordinary
  test "ordinaryLater" (ordinary >>= dispatchOne {})
  test "allWait" (secondFirst .all (success 2))
  test "allEarly" (secondFirst .all (failure 2))
  test "anyWait" (secondFirst .any (failure 2))
  test "anyEarly" (secondFirst .any (success 2))
  test "settledWait" (secondFirst .allSettled (failure 2))
  test "allOrder" ordered
  test "snapshots" snapshots
  test "errors" errors
  test "raceFirst" (reversed .race (failure 1) (success 2))
  test "raceRejected" (reversed .race (success 1) (failure 2))
  test "allFirst" (reversed .all (failure 1) (failure 2))
  test "anyFirst" (reversed .any (success 1) (success 2))
  test "repeat" repeatedDone
  test "hostileAll" (hostile .all)
  test "hostileRace" (hostile .race)
  test "hostileAny" (hostile .any)

end PromiseCombinatorCases

def main : IO Unit := PromiseCombinatorCases.run
