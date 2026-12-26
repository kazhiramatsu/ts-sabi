import ScalarCode
import ScalarEval

/- This executable only proposes witnesses. A positive answer requires a
   universal proof, and every negative answer a kernel-checked witness. -/
def Fault.key : Fault → String
  | .divisor => "divisor"
  | .bounds => "bounds"
  | .noReturn => "noReturn"
  | .projection => "projection"
  | .conversion => "conversion"
  | .capacity => "capacity"
  | .textCapacity => "textCapacity"
  | .exponent => "exponent"
  | .probeLimit => "skipped"

def Verdict.key : Verdict → String
  | .accepted => "ok"
  | .implementation f => "implementation." ++ f.key
  | .contract f => "contract." ++ f.key
  | .rejected => "rejected"

-- Limit allocations only in the optional witness search. A skipped
-- sample may never become evidence. The emitted proof contains the
-- original arithmetic and is checked independently without these guards.
namespace Probe
-- Search reads the candidate token tables without again lexing their
-- source here. Literal membership is checked against these tables. Only
-- the final certificate proves the tables match the complete input.
@[simp] def literal (values : List (List UInt16)) (i : Nat) (v : List UInt16)
    (_ : values[i]? = some v) : List UInt16 := v

@[simp] def bigLiteral (values : List Nat) (i n : Nat) (_ : values[i]? = some n) : Int :=
  Int.ofNat n

@[simp] def numberLiteral (values : List (List Nat × Nat)) (i : Nat) (raw : List Nat) (code : Nat)
    (_ : values[i]? = some (raw, code)) : JSNumber := .ord code

def shl (a b : Term Int) : Term Int :=
  a.bind fun x => b.bind fun n =>
    if n.natAbs > 65536 || x.natAbs.log2 > 65536 then .fail .probeLimit
    else .ret (JSBigInt.shl x n)

def shr (a b : Term Int) : Term Int :=
  a.bind fun x => b.bind fun n =>
    if n.natAbs > 65536 || x.natAbs.log2 > 65536 then .fail .probeLimit
    else .ret (JSBigInt.shr x n)

def power (a b : Term Int) : Term Int :=
  a.bind fun x => b.bind fun n =>
    if (x.natAbs.log2 + 1) * n.toNat > 65536 then .fail .probeLimit
    else Term.power (.ret x) (.ret n)
end Probe

private def probeRows (domains : List (List Int)) : List (List Int) :=
  domains.foldl (fun acc domain =>
    (acc.flatMap fun row => domain.map fun x => row ++ [x]).take 512) [[]]

def probe (domains : List (List Int)) (judge : List Int → Verdict) : String :=
  let failed := fun row => match judge row with
    | .accepted | .implementation .probeLimit | .contract .probeLimit => false
    | _ => true
  match (probeRows domains).find? failed with
  | none => "ok"
  | some row => (judge row).key ++ String.join (row.map fun x => " " ++ toString x)

-- Structural identity of model values, including the sign of zero.
-- These instances are used only to suggest two different answers.
deriving instance DecidableEq for Primitive.Value

namespace Source.Scalar.Row

def payloadEq : (r : Structural.Shape) → DecidableEq (Payload r)
  | [] => inferInstanceAs (DecidableEq Unit)
  | (_, f) :: r => by
    letI := payloadEq r
    cases f <;> simp only [Payload] <;> infer_instance

end Source.Scalar.Row

namespace Source.Scalar.Schema

def payloadEq : (s : Schema) → DecidableEq s.Payload
  | .last r => Row.payloadEq r
  | .more r t => by
    letI := Row.payloadEq r
    letI := payloadEq t
    rw [Payload]
    infer_instance

instance (s : Schema) : DecidableEq s.Payload := payloadEq _

end Source.Scalar.Schema

def probeUnique {α : Type} [DecidableEq α] (i : Nat) (domains : List (List Int))
    (outputs : List Int) (read : Int → α) (post : List Int → α → Term Bool) : IO Unit := do
  for row in probeRows domains do
    let mut first : Option (Int × α) := none
    for key in outputs do
      let value := read key
      if (post row value).out.run == some true then
        match first with
        | none => first := some (key, value)
        | some (k, v) =>
          if value ≠ v then
            let pair := row ++ [k, key]
            IO.println ("ambiguous " ++ toString i ++ String.join (pair.map fun x => " " ++ toString x))
            return

namespace Source.Scalar
open Primitive

def suggest (text : List Nat) (ds : List Coverage.Decl) : IO Unit := do
  let some fs := library text ds | return
  for d in ds, slot in fs do
    if let some f := slot.1 then
      let tag := if f.eligible fs ds d.name then "scalar " else "parsed "
      let rows := f.encode.map (fun row => String.intercalate "," (row.map toString))
      IO.println (tag ++ toString d.id ++ " " ++ String.intercalate ";" rows)

end Source.Scalar

-- To test totality the result is an independent final argument. False
-- answers are valid here. Only the first actual fault per declaration
-- is proposed and all its arguments are checked again by the kernel.
def probePost (i : Nat) (domains : List (List Int)) (outputs : List Int)
    (post : List Int → Int → Term Bool) : IO Unit := do
  for row in probeRows domains do
    for key in outputs do
      if let some fault := (post row key).out.failure then
        if fault == .probeLimit then continue
        let values := row ++ [key]
        IO.println ("partial " ++ toString i ++ " " ++ fault.key ++
          String.join (values.map fun x => " " ++ toString x))
        return


-- A sample can propose a difference between two verified programs.
-- Absence of a sample provides no evidence of equivalence.
def probeDifferent {α : Type} [DecidableEq α] (i : Nat) (domains : List (List Int))
    (left right : List Int → Term α) : IO Unit := do
  for row in probeRows domains do
    let some l := (left row).out.run | continue
    let some r := (right row).out.run | continue
    if l ≠ r then
      IO.println ("different " ++ toString i ++ String.join (row.map fun x => " " ++ toString x))
      return

-- Prefer a concrete typed candidate that the new postcondition accepts
-- and that the old postcondition rejects or cannot evaluate.
def probeRefinement (i : Nat) (domains : List (List Int)) (outputs : List Int)
    (old new : List Int → Int → Term Bool) : IO Unit := do
  for row in probeRows domains do
    for key in outputs do
      if (new row key).out.run == some true then
        let previous := (old row key).out
        if previous.failure == some .probeLimit then continue
        if previous.run != some true then
          let reason := (previous.failure.map Fault.key).getD "no"
          IO.println ("different " ++ toString i ++ " " ++ reason ++
            String.join ((row ++ [key]).map fun x => " " ++ toString x))
          return
