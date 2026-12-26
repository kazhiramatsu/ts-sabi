import ObjectCollectionsRead

/- Closed fixtures exercise unmodified data, prototype shadowing and
   accessor side effects. Each input has a fresh source heap. -/
namespace CollectionCases
open ECMA.Objects ECMA.Objects.Collections

private def text (s : String) := Key.str (s.toList.map fun c => c.toNat.toUInt16)
private def names :=
  ["a", "b", "c", "d", "2", "10", "01", "4294967294", "4294967295",
    "__proto__", "constructor", ""].map text ++ [.str [0xd800], .sym 0, .sym 1, text "new"]

private def keyName (k : Key) := toString (names.findIdx (· == k))
private def depth (n : Nat) := n % 3 + 1
private def cell (v : Int) (shown := true) : Descriptor := ⟨.data (.big v) false, shown, true⟩
private def getter (id : Ref) (shown := true) : Descriptor := ⟨.accessor (some id) none, shown, true⟩

private def initial (n r i : Nat) : Option Descriptor := do
  if n == 0 then none else
  if n ≥ 192 && r == 0 && i == 0 then some (getter 2) else
  if n ≥ 192 && r == 0 && i == 1 then some (getter 4) else
  if n ≥ 192 && r == 0 && i == 2 then some (cell 0 false) else
  if n ≥ 192 && r == 0 && i == 13 then some (getter (if n % 2 == 0 then 7 else 6)) else
    let code := (n*7 + i*11 + r*13 + n/(i+1)) % 23
    if code % 5 == 0 then none else
    if code == 4 then some (getter 4 false) else
    if n ≥ 192 && code == 3 then some (getter 5) else
      let amount := Int.ofNat ((n+1)*(r+1)*(i+1)) + if code % 7 == 0 then 2^130 else 0
      some (cell (if code % 2 == 0 then -amount else amount) (code % 4 != 0))

private def heap (n : Nat) : Heap := fun r =>
  let props := (List.range 15).filterMap fun j => do
    let i := (j+n+r*5) % 15
    return (← names[i]?, ← initial n r i)
  { props, proto := if r+1 < depth n then some (r+1) else none }

private def replace (k : Key) (v : Int) : Action Unit := do
  let s ← current
  commit 0 ((s 0).define k (cell v)) (.define 0 k (.big v))

private def hooks : Hooks := fun f _ _ => do
  if f == 2 then
    let _ ← ordinaryDelete 0 (text "b")
    replace (text "c") 7
    replace (text "d") 8
    replace (text "new") 9
  if f == 4 || f == 6 then abrupt (.thrown (.big f)) else ret (.big (1000 + f))

private def value : Val → String
  | .prim (.big v) => toString v
  | .ref 0 => "target"
  | _ => "?"

private def event : Event → Option String
  | .call f receiver [] => some s!"{f}@{value receiver}"
  | _ => none

private def render : Output → String
  | .names ks => String.intercalate "," (ks.map keyName)
  | .values vs => String.intercalate "," (vs.map value)
  | .entries pairs => String.intercalate "," (pairs.map fun (k, v) => keyName k ++ ":" ++ value v)
  | .copy props => String.intercalate "," (props.map fun (k, d) =>
    match d.kind, d.enumerable, d.configurable with
    | .data v true, true, true => keyName k ++ ":" ++ value v
    | _, _, _ => "?")

private def state (o : Obj) : String :=
  String.intercalate "," (o.ownKeys.map fun k =>
    let attr := match o.own k with
      | none => "?"
      | some d =>
        let v := match d.kind with
          | .data v _ => value v
          | .accessor (some f) _ => "g" ++ toString f
          | _ => "?"
        (if d.enumerable then "+" else "-") ++ v
    keyName k ++ ":" ++ attr)

private def observe (f : File) (n : Nat) : Option String := do
  let result ← f.invoke hooks (depth n) 0 (heap n)
  let obj := result.heap 0
  let out := match result.result with
    | .ok o => s!"[{render o}] {f.holds (counts obj o)}"
    | .error (.thrown reason) => s!"throw{value reason} -"
    | _ => "?"
  let calls := String.intercalate "," (result.events.filterMap event)
  return s!"{out} [{calls}] [{state obj}]"

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected fixture paths")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("unsupported collection in " ++ stem))
    IO.println s!"{stem} verify {f.verify}"
    for n in [:384] do
      let some observed := observe f n | throw (IO.userError s!"unsupported case in {stem} {n}")
      IO.println s!"{stem} {n} {observed}"

end CollectionCases

def main := CollectionCases.run
