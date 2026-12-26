import EcmaArraySearchRead

namespace ArraySearchCases
open Primitive ECMA ECMA.Arrays.Methods ECMA.Arrays.Search

private def words : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => [-1, 0, 1].flatMap fun v => (words n).map fun xs => v :: xs

private def samples : List (List Int) :=
  (List.range 5).flatMap words ++
    [[2^170+1, -(2^170+1)], [0, 2^90, 3, -(2^90)], List.replicate 21 7,
      (List.range 35).map fun n => Int.ofNat n - 17]

private def observe (mode : Nat) : Predicate Int ECMA.Error Int := fun state arg =>
  let i := arg.index.asInt
  let next := 17 * state + arg.item + i + arg.source.length
  if mode = 0 then
    ⟨next, if arg.item = 0 ∧ i > 0 then .error .rangeError
      else .ok (if i % 3 = 0 then .undef else .big arg.item)⟩
  else
    ⟨next, if arg.item = -1 ∧ i % 2 = 0 then .error .typeError
      else .ok (if i % 4 = 0 then .num .nan else if i % 4 = 1 then .num .negZero
        else if i % 4 = 2 then .big 1 else .undef)⟩

private def item : Option Int → String
  | some x => toString x
  | none => "undefined"

private def number (x : JSNumber) : String := toString x.asInt

private def listText [ToString α] (xs : List α) :=
  "[" ++ String.intercalate "," (xs.map toString) ++ "]"

private def summary (encode : α → String) (out : Trace Int ECMA.Error α) : String :=
  let result := match out.result with
    | .error .rangeError => "RangeError"
    | .error .typeError => "TypeError"
    | .error .referenceError => "ReferenceError"
    | .ok v => encode v
  s!"{out.state} {listText out.calls} {result}"

def run (stems : List String) : IO Unit := do
  for xs in samples, j in [:samples.length] do
    for mode in [:2] do
      let p := observe mode
      IO.println s!"every {j} {mode} {summary toString (every p 0 xs)}"
      IO.println s!"some {j} {mode} {summary toString (someIn p 0 xs)}"
      IO.println s!"find {j} {mode} {summary item (find false p 0 xs)}"
      IO.println s!"findIndex {j} {mode} {summary number (findIndex false p 0 xs)}"
      IO.println s!"findLast {j} {mode} {summary item (find true p 0 xs)}"
      IO.println s!"findLastIndex {j} {mode} {summary number (findIndex true p 0 xs)}"
  for stem in stems, n in [:stems.length] do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := ECMA.Arrays.Search.readPair ts js | throw (IO.userError ("invalid array search in " ++ stem))
    let captures : List Int := if f.capture.isSome then [-3, 0, 1, 2, 2^80] else [0]
    for xs in samples, j in [:samples.length] do
      for c in captures do
        let some y := f.output xs c | throw (IO.userError "unexpected callback failure")
        IO.println s!"{n} {j} {c} {y} {f.judge xs c}"

end ArraySearchCases

def main := ArraySearchCases.run
