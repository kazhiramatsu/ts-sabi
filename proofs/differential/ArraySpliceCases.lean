import EcmaArraySpliceRead

namespace ArraySpliceCases
open Primitive ECMA.Arrays.Sparse ECMA.Arrays.Sparse.Splice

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

private def lengths : List Nat := [0,1,2,4,7]

private def setup (n kind mode : Nat) : State := Id.run do
  let mut a := Iteration.blank n
  for i in [n-7:n] do
    if kind = 2 && i % 2 = 0 then continue
    let x := if kind = 1 && i%2 = 1 then .undef else Value.big (Int.ofNat i - 3)
    a := (a.write (.nat i) x).state
  let last := Key.nat (n-1)
  return match mode with
  | 0 => a
  | 1 => { a with writable := false }
  | 2 => a.pin last
  | 3 => { a with extensible := false }
  | 4 => a.replace last ((a.slots last).map fun c => { c with writable := false })
  | _ => a.pin (.nat (n-2))

private def inputs : List Arguments :=
  let starts : List JSNumber := [.nan, .ord (-0x7ff0000000000000), .ord (-0x4004000000000000),
    .fromBig (-1), .negZero, .ord 0x3ff8000000000000, .fromBig 3, .ord 0x7ff0000000000000]
  let counts : List JSNumber := [.nan, .fromBig (-1), .ord 0, .fromBig 1,
    .ord 0x4004000000000000, .ord 0x7ff0000000000000]
  let values : List (List Value) := [[],[.big 7],[.undef,.big 9]]
  .omitted :: starts.flatMap fun x =>
    .fromIndex x :: counts.flatMap fun y => values.map fun vs => .replace x y vs

private def excess : List Arguments := [
  .replace (.fromBig (-1)) (.ord 0) [.big 7],
  .replace (.fromBig (-3)) (.fromBig 1) [.undef,.big 9],
  .replace (.ord 0x7ff0000000000000) (.ord 0) [.big 12,.big 13]
]

private def summary (s : State) :=
  let indices := if s.length > 20 then List.range' (maxLength-5) 8 else List.range (s.length+1)
  let content := indices.map fun i =>
    match s.slots (.nat i) with
    | some cell => encode cell.value ++ (if cell.writable then "" else "w") ++
        (if cell.configurable then "" else "c")
    | none => "-"
  s!"{s.length}:{s.writable}:{s.extensible}:" ++ String.intercalate "," content

private def showOutcome (out : Outcome) :=
  let result := match out.result with
    | .ok a => summary a
    | .error .typeError => "TypeError"
    | .error .rangeError => "RangeError"
    | .error .referenceError => "ReferenceError"
  summary out.state ++ " " ++ result

private def rawCases : IO Unit := do
  for n in lengths ++ [maxLength] do
    let cases := if n = maxLength then excess else inputs
    for j in [:3] do
      for m in [:6] do
        let a := setup n j m
        for input in cases, k in [:cases.length] do
          IO.println s!"s {n} {j} {m} {k} {showOutcome (splice a input)}"
          IO.println s!"t {n} {j} {m} {k} {showOutcome (toSpliced a input)}"

private def words : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => [-1, 0, 1].flatMap fun v => (words n).map fun xs => v :: xs

private def samples : List (List Int) :=
  (List.range 5).flatMap words ++
    [[2^170+1, -(2^170+1)], [0, 2^90, 3, -(2^90)], List.replicate 21 7,
      (List.range 35).map fun n => Int.ofNat n - 17]

private def listText [ToString α] (xs : List α) :=
  "[" ++ String.intercalate "," (xs.map toString) ++ "]"

private def checkPost (f : Splice.File) (xs : List Int) (c : Int) (ys : List Int) : IO Bool := do
  let some b := f.checked xs c ys | throw (IO.userError "unexpected spec failure")
  let .ok t := (f.post xs c ys).execute | throw (IO.userError "unexpected typed failure")
  if b != t then throw (IO.userError "inconsistent postcondition")
  return b

def run (stems : List String) : IO Unit := do
  rawCases
  for stem in stems, n in [:stems.length] do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := Splice.readPair ts js | throw (IO.userError ("invalid splice in " ++ stem))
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

end ArraySpliceCases

def main := ArraySpliceCases.run
