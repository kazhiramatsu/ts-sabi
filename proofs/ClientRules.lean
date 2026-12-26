import ClientLogic

namespace Source.Client
open Comparison Scalar
variable {a : Version} {c : Client} {r : Kind} {p q : Property}

theorem Ensures.weaken (proof : Ensures a r c p)
    (implies : ∀ events x, p events x → q events x) : Ensures a r c q := by
  induction c generalizing p q with
  | done =>
    obtain ⟨typed, post⟩ := proof
    exact ⟨typed, implies _ _ post⟩
  | ask query next ih =>
    obtain ⟨_, ready, rest⟩ := proof
    exact ⟨_, ready, fun x valid ok => ih x (rest x valid ok)
      (fun events y => implies ((query, x) :: events) y)⟩

theorem Ensures.and (va : Verified a) (first : Ensures a r c p) (second : Ensures a r c q) :
    Ensures a r c (fun events x => p events x ∧ q events x) := by
  induction c generalizing p q with
  | done =>
    obtain ⟨typed, one⟩ := first
    obtain ⟨_, two⟩ := second
    exact ⟨typed, one, two⟩
  | ask query next ih =>
    obtain ⟨_, left, one⟩ := first
    obtain ⟨_, right, two⟩ := second
    cases left.result_kind va right
    exact ⟨_, left, fun x valid ok => ih x (one x valid ok) (two x valid ok)⟩

end Source.Client
