import ForOfRead

/- All finite words of length 0 through 4 over a small signed alphabet,
   plus longer inputs and integers outside the Number safe range. -/
namespace ForOfCases
open ECMA.ForOf

private def words : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => [-2,-1,0,1,2].flatMap fun v => (words n).map fun xs => v :: xs

private def samples : List (List Int) :=
  (List.range 5).flatMap words ++
    [[2^256+1, -(2^256+1)], [0, 2^128], [2^128, 0, -(2^128)],
      List.replicate 33 1, (List.range 65).map fun n => Int.ofNat n - 32]

def run (stems : List String) : IO Unit := do
  if stems.isEmpty then throw (IO.userError "expected fixture files")
  for stem in stems do
    let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
    let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
    let some f := readPair ts js | throw (IO.userError ("unsupported for-of in " ++ stem))
    for xs in samples, n in [:samples.length] do
      let obs := f.observe xs
      let ok := f.judge xs
      match result obs.final, obs.final.flow with
      | some y, _ => IO.println s!"{stem} {n} return {y} {ok}"
      | none, .raised e => IO.println s!"{stem} {n} throw {e} {ok}"
      | _, _ => throw (IO.userError "unexpected loop completion")

end ForOfCases

def main := ForOfCases.run
