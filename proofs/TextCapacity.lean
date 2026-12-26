import NativeText
import Judgment

/- A boundary witness is supplied by existence, so neither search nor
   the kernel has to reduce a list with quadrillions of elements. -/
namespace JSText

theorem maximum : ∃ s : Units, s.length = 9007199254740991 ∧ s ≠ [] ∧ Valid s := by
  refine ⟨full 0, full_length 0, ?_, full_valid 0⟩
  intro empty
  have h := full_length 0
  rw [empty] at h
  contradiction

end JSText

namespace Outcome
variable {α : Type}

theorem excludes_post_failure {body : Outcome α} {post : α → Outcome Bool} {f : Fault}
    (h : body.ok = true ∧ (post body.value).failure = some f) : ¬ body.Meets post := by
  have bad := excludes_failure (body := post body.value) (post := fun _ => ret true) h.2
  rw [meets_iff, check] at bad ⊢
  simp_all

end Outcome

namespace Term
variable {α : Type}

theorem failed_post (body : Term α) (post : α → Term Bool) {f : Fault}
    (h : body.out.ok = true ∧ (post body.out.value).out.failure = some f) :
    judge body post = .contract f := by
  apply (contract_iff body post f).mpr
  exact ⟨body.out.value, by rw [← preserves, Outcome.run, ite_eq_left h.1],
    (Outcome.observe_error _ _).mpr h.2⟩

theorem execute_concatText (a b : Term JSText.Units) :
    (concatText a b).execute = a.execute.bind fun x => b.execute.bind fun y =>
      if x.length + y.length < JSText.limit then .ok (x ++ y) else .error .textCapacity := by
  change (Outcome.concatText a.out b.out).observe = _
  simp only [Outcome.concatText, Outcome.observe_bind, execute]
  simp [Outcome.observe]

end Term
