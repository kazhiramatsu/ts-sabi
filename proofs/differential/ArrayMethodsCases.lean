import EcmaArrayMethodsRead

namespace ArrayMethodsCases
open Primitive ECMA ECMA.Arrays.Methods

private def words : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => [-1, 0, 1].flatMap fun v => (words n).map fun xs => v :: xs

private def samples : List (List Int) :=
  (List.range 5).flatMap words ++
    [[2^170+1, -(2^170+1)], [0, 2^90, 3, -(2^90)], List.replicate 21 7,
      (List.range 35).map fun n => Int.ofNat n - 17]

private def invoke (s : Int) (arg : Argument Int) (value : α) : Reply Int ECMA.Error α :=
  let i := arg.index.asInt
  let state := 17 * s + arg.item + i + arg.source.length
  ⟨state, if arg.item = 0 ∧ 0 < i then .error .rangeError else .ok value⟩

private def transform : Callback Int ECMA.Error Int Int :=
  fun s x => invoke s x (2 * x.item + x.index.asInt)

private def select : Callback Int ECMA.Error Int Value :=
  fun s x => invoke s x (if x.index.asInt % 2 = 0 then .undef else .big x.item)

private def step : Reducer Int ECMA.Error Int Int :=
  fun s a x => invoke s x (7 * a + x.item + x.index.asInt)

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
    IO.println s!"map {j} {summary listText (map transform 0 xs)}"
    IO.println s!"filter {j} {summary listText (filter select 0 xs)}"
    IO.println s!"reduce {j} {summary toString (reduce step 0 (-5) xs)}"
    IO.println s!"unseeded {j} {summary toString (reduceUnseeded step 0 xs)}"
  for stem in stems, n in [:stems.length] do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("invalid array method chain in " ++ stem))
    let captures : List Int := if f.capture.isSome then [-3, 0, 1, 2, 2^80] else [0]
    for xs in samples, j in [:samples.length] do
      for c in captures do
        let some y := f.output xs c | throw (IO.userError "unexpected callback failure")
        IO.println s!"{n} {j} {c} {y} {f.judge xs c}"

end ArrayMethodsCases

def main := ArrayMethodsCases.run
