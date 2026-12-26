import EcmaArrayMethodsExact
import EcmaArraySearchExact
import EcmaArrayStackExact
import EcmaArraySpliceExact
import EcmaArrayIndexedExact

/- Decode both programs. Every returned witness is executed on the
   independent runtime and checked postcondition before it goes to Node.
   The host only supplies controlled generated examples. -/
namespace ArrayDecisionCases
open ECMA.Arrays

private def values (xs : List Int) := "[" ++ String.intercalate "," (xs.map toString) ++ "]"

private structure Model where
  accepted : Bool
  witness : Option (List Int × Int)
  observe : List Int → Int → Option (String × Bool)

private def inspect (mode : String) (ts js : List Nat) : Option Model := do
  match mode with
  | "search" =>
    let f ← Search.readPair ts js
    guard f.supported
    return ⟨f.decideAll,f.findExact,fun xs c => do
      return (toString (← f.output xs c),f.judge xs c)⟩
  | "fold" =>
    let f ← Methods.readPair ts js
    guard f.supported
    return ⟨f.decideAll,f.findExact,fun xs c => do
      return (toString (← f.output xs c),f.judge xs c)⟩
  | "stack" =>
    let f ← Sparse.Stack.readPair ts js
    guard f.arithmeticOnly
    return ⟨f.decideAll,f.findExact,fun xs c => do
      return (values (← f.output xs c),f.judge xs c)⟩
  | "splice" =>
    let f ← Sparse.Splice.readPair ts js
    guard f.arithmeticOnly
    let input ← match f.findExact with
      | none => some none
      | some (.items c) => some (some ([],c))
      | some (.length n) =>
        if n ≤ 32 then some (some (List.replicate n 0,0)) else none
    return ⟨f.decideAll,input,fun xs c => do
      return (values (← f.output xs c),f.judge xs c)⟩
  | "indexed" =>
    let f ← Indexed.readPair ts js
    guard f.supported
    let input ← match f.search with
      | none => some none
      | some (c,i,x) =>
        if i < 32 then some (some (Indexed.witnessInput i x,c)) else none
    return ⟨f.decideAll,input,fun xs c => do
      return (values (← f.output xs c),f.judge xs c)⟩
  | "range" =>
    let f ← Sparse.RangeOps.readPair ts js
    guard f.arithmeticOnly
    let input ← match f.findExact with
      | none => some none
      | some (c,n,i) =>
        if n ≤ 32 then some (some ((f.marker c n i).input n,c)) else none
    return ⟨f.decideAll,input,fun xs c => do
      return (values (← f.output xs c),f.judge xs c)⟩
  | _ => none

private def examples : List (List Int × Int) :=
  [([],0),([0],1),([1,-1],-3),([2,3,5,7,11],17),([2^72,-(2^90)],2^70)]

private def record (m : Model) (i : Nat) (label : String) (xs : List Int) (c : Int) : IO Bool := do
  let some (result,ok) := m.observe xs c | throw (IO.userError "runtime failed")
  IO.println s!"{i} {label} {c} {values xs} {result} {ok}"
  return ok

private def runOne (i : Nat) (kind stem : String) : IO Unit := do
  let ts := Source.letters (← IO.FS.readFile (stem ++ ".ts"))
  let js := Source.letters (← IO.FS.readFile (stem ++ ".mjs"))
  let some m := inspect kind ts js | throw (IO.userError ("failed to inspect " ++ stem))
  unless m.accepted == m.witness.isNone do throw (IO.userError "decision disagrees with search")
  match m.witness with
  | none => IO.println s!"{i} accepted"
  | some (xs,c) =>
    if ← record m i "witness" xs c then throw (IO.userError ("spurious counterexample in " ++ stem))
  for (xs,c) in examples do
    let passed ← record m i "example" xs c
    if m.accepted && !passed then throw (IO.userError ("invalid positive decision in " ++ stem))

def run (i : Nat) : List String → IO Unit
  | [] => pure ()
  | [_] => throw (IO.userError "missing module")
  | kind :: stem :: rest => do
    runOne i kind stem
    run (i+1) rest

end ArrayDecisionCases

def main := ArrayDecisionCases.run 0
