import ForInRead

/- Compare the actual body result and the order of body reads on finite,
   ordinary prototype chains. No hidden accessor can be invoked. -/
namespace ForInCases
open ECMA.Objects ECMA.Objects.ForIn

private def ascii (s : String) := Key.str (s.toList.map fun c => c.toNat.toUInt16)

private def names : List Key :=
  ["2","10","01","0","-0","4294967294","4294967295","x","other",
    "__proto__","constructor","toString","","7","3.0","+1"].map ascii ++
    [.str [0xd83d, 0xde00], .str [0xd800], .sym 0, .sym 1]

private def depth (n : Nat) := n % 5 + 1

private def score (n r i : Nat) :=
  ((n + 17) * (i + 7) + 11 * r + n / (r + 1) + i / 3 + n / (i + 1)) % 23

private def property (n r j : Nat) : Option (Key × Descriptor) := do
  let position := if (n+r) % 2 == 0 then j else names.length - 1 - j
  let i := (n / 3 + 7 * r + position) % names.length
  let k ← names[i]?
  let code := score n r i
  let includeKey := match n with
    | 0 => false
    | 1 | 3 | 4 => true
    | 2 => i ≥ 18
    | _ => code % 5 != 0
  if !includeKey then none else
    let shown := match n with
      | 1 => false
      | 3 => true
      | 4 => r != 0
      | _ => code % 4 != 0
    let amount := Int.ofNat ((n+1)*(r+1)*(i+1)) + if code % 7 == 0 then 2^130 else 0
    let v := if code % 2 == 0 then -amount else amount
    let prop := if !shown && code % 8 == 0 then Property.accessor (some 99) none
      else .data (.big v) (code % 3 == 0)
    some (k, ⟨prop, shown, code % 3 != 2⟩)

private def chain (n : Nat) : Heap := fun r =>
  { proto := if r+1 < depth n then some (r+1) else none
    extensible := (r+n) % 2 == 0
    props := (List.range names.length).filterMap (property n r) }

private def readName : Event → Option String
  | .inspect 0 k => some (toString (names.findIdx (· == k)))
  | _ => none

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected fixture paths")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("unsupported for-in in " ++ stem))
    for n in [:384] do
      let some out := f.invoke (fun _ _ _ => unsupported) (depth n) 0 (chain n)
        | throw (IO.userError s!"unsupported property read in {stem} {n}")
      let .ok (.prim (.big y)) := out.result | throw (IO.userError "expected a bigint")
      let some keys := out.events.mapM readName | throw (IO.userError "unexpected event")
      IO.println s!"{stem} {n} [{String.intercalate "," keys}] {y}"

end ForInCases

def main := ForInCases.run
