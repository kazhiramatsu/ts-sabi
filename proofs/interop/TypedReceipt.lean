import Replay
import TypedErasure

set_option maxRecDepth 32000
set_option maxHeartbeats 9000000

namespace TypedReceipt

def source := include_str "input.mts"

theorem aligned : TypedErasure.Corresponds source Checked.program := by rfl

theorem bound :
    TypedErasure.Corresponds source Checked.program ∧
    JsProof.Bound Checked.file Checked.source Checked.spec Checked.program ∧
    JsProof.FromSource Checked.file Checked.source Checked.spec Checked.tickets :=
  ⟨aligned, Checked.binding, Checked.module_claims⟩

theorem verdict :
    TypedErasure.Correct source Checked.program ↔ JsProof.allProved Checked.tickets = true :=
  TypedErasure.fromClaims aligned Checked.binding Checked.module_claims

theorem witness {i : Nat} {ticket : JsProof.Ticket}
    (hit : JsProof.atIndex Checked.tickets i = some ticket) {x : Int}
    (sample : ticket.sample = [.big x]) {actual : JsProof.Completion}
    (verdict : ticket.answer = .refuted actual) :
    ∃ f, JsProof.atIndex Checked.program i = some f ∧ f.name = ticket.name ∧
      TypedErasure.Counterexample source f x actual :=
  TypedErasure.counterexampleAt aligned Checked.binding Checked.module_claims hit sample verdict

end TypedReceipt

#print axioms TypedErasure.equivalent
#print axioms TypedErasure.bridge
#print axioms TypedErasure.counterexampleAt
#print axioms TypedReceipt.aligned
#print axioms TypedReceipt.bound
#print axioms TypedReceipt.verdict
#print axioms TypedReceipt.witness
#eval IO.println ("snapshot " ++ (Lean.Json.arr #[.str Checked.file, .str TypedReceipt.source,
  .str Checked.source, .str Checked.spec]).compress)
