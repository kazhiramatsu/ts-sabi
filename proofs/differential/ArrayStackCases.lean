import EcmaArrayStackRead

namespace ArrayStackCases
open Primitive ECMA.Arrays.Sparse ECMA.Arrays.Sparse.Stack

private def encode : Value → String
  | .undef => "u"
  | .null => "null"
  | .big x => s!"i{x}"
  | .bool x => s!"b{x}"
  | .str s => "s" ++ String.intercalate "," (s.map fun c => toString c.toNat)
  | .num .nan => "nnan"
  | .num .negZero => "n-z"
  | .num (.ord r) => s!"n{r}"
  | .sym _ => "unsupported"

private def lengths : List Nat :=
  [0, 1, 2, 3, 7, 2147483647, 2147483648, 4294967291, 4294967292,
    4294967293, 4294967294, 4294967295]

private def forms : List (Option Value) := [none, some .undef, some (.big (-(2^128+1))), some .null]

private def setup (n : Nat) (tail : Option Value) (mode : Nat) : State :=
  let last := Key.nat (n-1)
  let a := Iteration.blank n
  let a := if n > 1 then (a.write (.nat 0) (.big 42)).state else a
  let a := match tail with
    | some v => if n > 0 then (a.write last v).state else a
    | none => a
  match mode with
  | 0 => a
  | 1 => { a with writable := false }
  | 2 => a.pin last
  | 3 => { a.pin last with writable := false }
  | 4 => { a with extensible := false }
  | 5 => a.replace last ((a.slots last).map fun c => { c with writable := false })
  | 6 => a.put (.nat (maxLength + 1)) { value := .big 21, writable := false }
  | _ => { a.put (.nat maxLength) { value := .bool false } with extensible := false }

private def plans : List (List (Option (List Value))) := [
  [none], [some []], [some [.undef]], [some [.big 7]], [some [.null,.bool false]],
  [some [.big 5,.big 6,.big 7]], [some [.big 5,.big 6,.big 7,.big 8,.big 9]],
  [none,none], [none,some [.big 11]], [some [.big 19],none],
  [some [.big 7,.null],none,none], [none,none,some [.undef,.null]],
  [none,some [.undef,.big 3],none]
]

private def script (a : State) : List (Option (List Value)) → Outcome
  | [] => ⟨a, .ok .undef⟩
  | op :: rest =>
    let step := match op with | none => pop a | some xs => push a xs
    match step.result with
    | .error _ => step
    | .ok _ => if rest.isEmpty then step else script step.state rest

private def field (a : State) (i : Nat) :=
  match a.slots (.nat i) with
  | none => "-"
  | some c => s!"{encode c.value}:{c.writable}:{c.configurable}"

private def summary (n : Nat) (out : Outcome) : String :=
  let a := out.state
  let answer := match out.result with
    | .ok v => encode v
    | .error .typeError => "TypeError"
    | .error .rangeError => "RangeError"
    | .error .referenceError => "ReferenceError"
  let keys := [0, 1, 2, n-2, n-1, n, n+1, n+2, n+3, n+4, maxLength-1, maxLength, maxLength+1]
  let cells := String.intercalate " " (keys.map (field a))
  s!"{answer} {a.length} {a.writable} {a.extensible} {cells}"

private def rawCases : IO Unit := do
  for n in lengths do
    for v in forms, j in [:forms.length] do
      for m in [:8] do
        let source := setup n v m
        for plan in plans, k in [:plans.length] do
          IO.println s!"raw {n} {j} {m} {k} {summary n (script source plan)}"

private def words : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => [-1, 0, 1].flatMap fun v => (words n).map fun xs => v :: xs

private def samples : List (List Int) :=
  (List.range 5).flatMap words ++
    [[2^170+1, -(2^170+1)], [0, 2^90, 3, -(2^90)], List.replicate 21 7,
      (List.range 35).map fun n => Int.ofNat n - 17]

private def listText [ToString α] (xs : List α) :=
  "[" ++ String.intercalate "," (xs.map toString) ++ "]"

private def checkPost (f : Stack.File) (xs : List Int) (c : Int) (ys : List Int) : IO Bool := do
  let some b := f.checked xs c ys | throw (IO.userError "unexpected spec failure")
  let .ok t := (f.post xs c ys).execute | throw (IO.userError "unexpected typed failure")
  if b != t then throw (IO.userError "inconsistent postcondition")
  return b

def run (stems : List String) : IO Unit := do
  rawCases
  for stem in stems, n in [:stems.length] do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := Stack.readPair ts js | throw (IO.userError ("invalid stack in " ++ stem))
    let captures : List Int := if f.capture.isSome then [-3, 0, 1, 2, 2^80] else [0]
    for xs in samples, j in [:samples.length] do
      for c in captures do
        let some y := f.output xs c | throw (IO.userError "unexpected callback failure")
        let .ok typed := (f.typed xs c).execute | throw (IO.userError "typed callback failed")
        if typed != y then throw (IO.userError "typed output differs")
        let changed := y.mapIdx fun i x => if i + 1 = y.length then x + 1 else x
        let answers ← [y, y.dropLast, y ++ [0], changed].mapM (checkPost f xs c)
        let posts := String.intercalate " " (answers.map toString)
        IO.println s!"{n} {j} {c} {listText y} {posts}"

end ArrayStackCases

def main := ArrayStackCases.run
