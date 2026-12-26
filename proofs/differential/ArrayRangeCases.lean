import EcmaArrayRangeWitness

namespace ArrayRangeCases
open Primitive ECMA.Arrays.Sparse ECMA.Arrays.Sparse.RangeOps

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
  for i in [0:n] do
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
  | 5 => a.replace (.nat 0) ((a.slots (.nat 0)).map fun c => { c with writable := false })
  | _ => a.pin (.nat (n-2))

private def ops : List Method := [
  .reverse,
  .toReversed,
  .copyWithin (.fromBig 1) (.ord 0) (some (.fromBig 3)),
  .copyWithin (.ord 0) (.fromBig 1) (some (.fromBig 3)),
  .copyWithin (.ord (-0x4004000000000000)) (.ord 0) none,
  .copyWithin (.fromBig 4) (.fromBig 1) (some (.fromBig 3)),
  .copyWithin (.fromBig 1) (.fromBig 1) none,
  .copyWithin .nan (.ord (-0x7ff0000000000000)) (some (.fromBig (-1))),
  .copyWithin .negZero (.fromBig (-3)) (some (.ord 0x7ff0000000000000)),
  .copyWithin (.fromBig 4) (.fromBig 5) (some (.fromBig 1)),
  .fill (.big 9) (.ord 0) none,
  .fill .undef (.fromBig (-2)) none,
  .fill (.bool true) (.ord 0x3ff8000000000000) (some (.ord 0x7ff0000000000000)),
  .fill .null (.ord 0x7ff0000000000000) none,
  .fill (.big (2^90)) (.ord (-0x7ff0000000000000)) (some (.fromBig (-1))),
  .fill (.big (-13)) .negZero (some .nan)
]

private def longer : List (List Nat) :=
  [[0,1,0], [2,3,4,1,0], [6,1,9], [1,1,10,2,0], [11,1,0,14], [8,3,1,10],
    [1,0,1,2], [0,0,10,3,8]]

private def programs : List (List Method) :=
  [[]] ++ (ops.map fun m => [m]) ++ (ops.flatMap fun x => ops.map fun y => [x,y]) ++
    (longer.map fun indices => indices.filterMap fun i => ops[i]?)

private def summary (s : State) :=
  let content := (List.range s.length).map fun i =>
    match s.slots (.nat i) with
    | some cell => encode cell.value ++ (if cell.writable then "" else "w") ++
        (if cell.configurable then "" else "c")
    | none => "-"
  s!"{s.length}:{s.writable}:{s.extensible}:" ++ String.intercalate "," content

private def showResult (out : Result) :=
  let status := match out.error with
    | none => "ok"
    | some .typeError => "TypeError"
    | some .rangeError => "RangeError"
    | some .referenceError => "ReferenceError"
  s!"{status} {out.aliases} {summary out.original} {summary out.active}"

private def rawCases : IO Unit := do
  for n in lengths do
    for j in [:3] do
      for m in [:7] do
        let a := setup n j m
        for program in programs, k in [:programs.length] do
          IO.println s!"raw {n} {j} {m} {k} {showResult (chain a program)}"

private def words : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => [-1, 0, 1].flatMap fun v => (words n).map fun xs => v :: xs

private def samples : List (List Int) :=
  (List.range 5).flatMap words ++
    [[2^170+1, -(2^170+1)], [0, 2^90, 3, -(2^90)], List.replicate 21 7,
      (List.range 35).map fun n => Int.ofNat n - 17]

private def listText [ToString α] (xs : List α) :=
  "[" ++ String.intercalate "," (xs.map toString) ++ "]"

private def checkPost (f : RangeOps.File) (xs : List Int) (c : Int) (ys : List Int) : IO Bool := do
  let some b := f.checked xs c ys | throw (IO.userError "unexpected spec failure")
  let .ok t := (f.post xs c ys).execute | throw (IO.userError "unexpected typed failure")
  if b != t then throw (IO.userError "inconsistent postcondition")
  return b

def run (stems : List String) : IO Unit := do
  rawCases
  for stem in stems, n in [:stems.length] do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := RangeOps.readPair ts js | throw (IO.userError ("invalid ranges in " ++ stem))
    let captures : List Int := if f.capture.isSome then [-3, 0, 1, 2, 2^80] else [0]
    if let some (c,n,i) := f.findMismatch captures then
      let mark := f.marker c n i
      if i >= n || mark.index >= n || n >= NativeArray.limit || f.actual c n i == f.wanted c n i then
        throw (IO.userError "invalid selection witness")
      if n < 100 && f.judge (mark.input n) c then throw (IO.userError "witness did not fail")
    for xs in samples, j in [:samples.length] do
      for c in captures do
        let some y := f.output xs c | throw (IO.userError "unexpected callback failure")
        let .ok typed := (f.typed xs c).execute | throw (IO.userError "typed callback failed")
        if typed != y then throw (IO.userError "typed output differs")
        let changed := y.mapIdx fun i x => if i + 1 = y.length then x + 1 else x
        let answers ← [y, y.dropLast, y ++ [0], changed].mapM (checkPost f xs c)
        let posts := String.intercalate " " (answers.map toString)
        IO.println s!"{n} {j} {c} {listText y} {posts}"

end ArrayRangeCases

def main := ArrayRangeCases.run
