import EcmaArraySparseShape

namespace ArrayTraversalCases
open Primitive ECMA.Arrays.Sparse ECMA.Arrays.Sparse.Iteration

private def words : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => [-1, 0, 1].flatMap fun v => (words n).map fun xs => v :: xs

private def samples := (List.range 5).flatMap words ++
  [[2^170, -(2^170)], List.replicate 7 0, [1,2,3,4,5], [-1,2,-3,4,-5,6]]

private def start (xs : List Int) (hole : Bool) : State :=
  if hole then ((copy xs).erase (.nat 1)).state else copy xs

private def encode : Value → String
  | .big x => s!"i{x}"
  | .bool b => toString b
  | .num n => s!"n{n.asInt}"
  | .undef => "u"
  | _ => "invalid"

private def slots (s : State) : String :=
  let items := (List.range s.length).map fun i =>
    if s.has (.nat i) then encode (s.get (.nat i)) else "-"
  "[" ++ String.intercalate "," items ++ "]"

private def edit (a : State) (i : Nat) (v : Value) : Nat → Completion
  | 0 => a.write (.nat a.length) (.big 8)
  | 1 => a.erase (.nat (i + 1))
  | 2 => a.write (.nat (i + 1)) (.big 9)
  | 3 => (a.resize 1).bind fun t => t.write (.nat 5) .undef
  | 4 => a.erase (.nat i)
  | 5 => (a.erase (.nat i)).bind fun t => t.write (.nat (i + 1)) v
  | 6 => (a.pin (.nat 1)).resize 0
  | 7 => (a.write (.nat 0) (.big 6)).bind fun t => t.assignLength .nan
  | 8 => (a.write (.nat 2) .undef).bind fun t => t.erase (.nat 0)
  | _ => (a.resize i).bind fun t => t.write (.nat 1) (.big 10)

private def answer (x : Value) (i mode : Nat) : Value :=
  match mode % 4 with
  | 0 => .big 1
  | 1 => x
  | 2 => .bool (match x with | .undef => true | _ => false)
  | _ => .bool (i % 2 = 1)

private def invoke (mode : Nat) : Callback (List String) := fun s x key =>
  let i := key.ordinal
  let event := s!"{i}={encode x}/{s.array.length}"
  let out := edit s.array i x mode
  let result := match out.error with
    | some e => Except.error e
    | none => Except.ok (answer x i mode)
  ⟨⟨out.state, event :: s.context⟩, result⟩

private def methods : List Method :=
  [.forEach, .map, .filter, .every, .someIn, .find false, .findIndex false, .find true, .findIndex true]

def runCases : IO Unit := do
  for xs in samples, j in [:samples.length] do
    for gap in [false,true] do
      let source : Receiver (List String) := ⟨start xs gap, []⟩
      for m in methods, k in [:methods.length] do
        for mode in [:10] do
          let out := run m (invoke mode) source
          let calls := String.intercalate "," (out.calls.map toString)
          let events := String.intercalate "," out.state.context.reverse
          let result := match out.result with
            | .ok (.array s) => slots s
            | .ok (.scalar v) => encode v
            | .error .typeError => "TypeError"
            | .error .rangeError => "RangeError"
            | .error .referenceError => "ReferenceError"
          IO.println s!"{j} {gap} {k} {mode} {calls}|{events} {slots out.state.array} {result}"

end ArrayTraversalCases

def main := ArrayTraversalCases.runCases
