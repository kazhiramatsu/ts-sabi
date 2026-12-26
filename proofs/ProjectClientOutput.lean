import ProjectClient
import ProjectOutput

/- Resolve public names in the emitted entry and evaluate requests with
   the compiled functions. The client observes the entire sequence of
   calls, including the arguments and the replies to type guards. -/
namespace Source.Project
open Coverage Scalar

def exposedEmitted (outputs : List Module) (entry : List Nat) : Request → Bool :=
  exposedBy (fun o => JavaScript.exportNames o.body) outputs entry

def answerEmitted (ms outputs : List Module) : Request → Option Datum :=
  answerWith ms (invokeEmitted ms outputs) (predicateEmitted ms outputs)

def runEmitted (ms outputs : List Module) (entry : List Nat) :
    Client → Option (Client.History × Datum) :=
  runWith (exposedEmitted outputs entry) (answerEmitted ms outputs)

variable {ms outputs : List Module} {entry text : List Nat} {ds : List Decl}
    {q : Request} {c : Client} {output : Kind} {events : Client.History}
    {y : Datum} {goal : Client.Property}

theorem Emission.exposed_eq (h : Emission ms outputs) (entry : List Nat) (r : Request) :
    exposedEmitted outputs entry r = exposed ms entry r := by
  apply Bool.eq_iff_iff.mpr
  rw [exposedEmitted, exposed, exposedBy_iff, exposedBy_iff]
  constructor
  · rintro ⟨o, ho, file, name⟩
    obtain ⟨m, hm, emitted⟩ := h.source ho
    exact ⟨m, hm, emitted.2.2.1.symm.trans file, emitted.exports ▸ name⟩
  · rintro ⟨m, hm, file, name⟩
    obtain ⟨o, ho, emitted⟩ := h.output hm
    exact ⟨o, ho, emitted.2.2.1.trans file, emitted.exports.symm ▸ name⟩

theorem Emission.answer_eq (h : Emission ms outputs) (r : Request) :
    answerEmitted ms outputs r = answer ms r := by
  unfold answerEmitted answer
  have fn : invokeEmitted ms outputs = invoke ms := funext fun i => funext (h.invoke_eq i)
  rw [fn, funext h.predicate_eq]

-- This equality also covers rejected requests, ill-typed clients and
-- clients whose later requests depend on all earlier answers.
theorem Emission.run_eq (h : Emission ms outputs) (entry : List Nat) (c : Client) :
    runEmitted ms outputs entry c = runPublic ms entry c := by
  unfold runEmitted runPublic
  rw [funext (h.exposed_eq entry), funext h.answer_eq]

theorem Emission.hidden (h : Emission ms outputs) (f : Datum → Client)
    (hidden : exposed ms entry q = false) :
    runEmitted ms outputs entry (.ask q f) = none := by
  rw [h.run_eq, runPublic_hidden f hidden]

theorem Emission.public_iff (h : Emission ms outputs) (checked : Checked ms entry text ds) :
    runEmitted ms outputs entry c = some (events, y) ↔
      Client.run ⟨text, ds⟩ c = some (events, y) ∧ Public ms entry events := by
  rw [h.run_eq, checked.public_iff]

theorem Emission.public_exact (h : Emission ms outputs) (checked : Checked ms entry text ds)
    (unique : UniquelySpecified text) (typed : Client.Typed ⟨text, ds⟩ output c) :
    runEmitted ms outputs entry c = some (events, y) ↔
      Client.Trace ⟨text, ds⟩ c events y ∧ Public ms entry events := by
  rw [h.run_eq, checked.public_exact unique typed]

theorem Emission.public_property (h : Emission ms outputs) (checked : Checked ms entry text ds)
    (correct : EmittedTyped ms outputs entry)
    (proof : Client.Ensures ⟨text, ds⟩ output c fun vs x => Public ms entry vs ∧ goal vs x) :
    ∃ vs x, runEmitted ms outputs entry c = some (vs, x) ∧ Inputs [output] [x] ∧ goal vs x := by
  rw [h.run_eq]
  exact checked.public_property (checked.typed_iff.mp (h.typed_iff.mp correct)) proof

theorem Emission.public_property_iff (h : Emission ms outputs) (checked : Checked ms entry text ds)
    (unique : UniquelySpecified text) (typed : Client.Typed ⟨text, ds⟩ output c) :
    (Client.Ensures ⟨text, ds⟩ output c fun vs x => Public ms entry vs ∧ goal vs x) ↔
      ∃ vs x, runEmitted ms outputs entry c = some (vs, x) ∧ goal vs x := by
  rw [h.run_eq, checked.public_property_iff unique typed]

theorem Emission.public_clients (h : Emission ms outputs) (checked : Checked ms entry text ds)
    (correct : EmittedTyped ms outputs entry) (typed : Client.Typed ⟨text, ds⟩ output c)
    (permitted : ∀ vs x, Client.Trace ⟨text, ds⟩ c vs x → Public ms entry vs) :
    ∃ vs x, runEmitted ms outputs entry c = some (vs, x) ∧ Inputs [output] [x] ∧
      Client.Trace ⟨text, ds⟩ c vs x ∧ Client.Native vs x := by
  rw [h.run_eq]
  exact checked.public_clients (h.typed_iff.mp correct) typed permitted

end Source.Project
