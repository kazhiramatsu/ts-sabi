import SourceTyping
import Slice

/- Reusable closure facts for outputs with a refined domain. -/
namespace NativeArray

theorem filter_bound {α : Type} (p : α → Bool) (xs : List α)
    (h : xs.length < limit) : (xs.filter p).length < limit :=
  Nat.lt_of_le_of_lt (List.length_filter_le _ _) h

theorem elements_bound {α : Type} (xs : List α) : (elements xs).length < limit := by
  rw [elements_length]
  exact Nat.lt_of_le_of_lt (Nat.min_le_left ..) (by decide)

theorem slice_bound {α : Type} (xs : List α) (a b : Offset)
    (h : xs.length < limit) : (Offset.slice xs a b).length < limit :=
  Nat.lt_of_le_of_lt (Offset.slice_sublist xs a b).length_le h

end NativeArray

namespace JSNumber

theorem valid_ite (c : Prop) [Decidable c] (x y : JSNumber) :
    (if c then x else y).Valid ↔ (if c then x.Valid else y.Valid) := by
  split <;> rfl

@[simp] theorem valid_signum (x : JSNumber) : x.signum.Valid := by
  cases x with
  | nan | negZero => decide
  | ord r => rw [signum_ord]; split <;> first | decide | split <;> decide

theorem builtin_bits (x y : Binary64) (m : Integral.Mode) (high : Bool) :
    ∀ z ∈ [absolute x.value, signum x.value, extreme high x.value y.value,
            toIntegral m x.value], ∃ bits : Binary64, bits.value = z := by
  intro z hz
  rw [← Binary64.represents_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (valid_absolute _).mpr x.valid
  · exact valid_signum _
  · exact extreme_valid _ _ _ x.valid y.valid
  · exact (integral_valid _ _).mpr x.valid

end JSNumber

namespace Source.Scalar
open Structural Primitive

theorem Schema.valid_field {s : Schema} {v : s.Payload} (h : s.Valid v)
    {k : Key} {value : Value} (read : s.object v k = some value) : value.Valid := by
  unfold object at read
  obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp read
  exact h (k, value) (by rw [eq]; simp)

theorem Schema.valid_projection {s t : Schema} {v : s.Payload}
    (h : s.Valid v) (ok : s.accepts t = true) : t.Valid (s.project t v) := by
  intro p mem
  exact valid_field h ((s.project_preserves t ok v).2 _ _ mem)

def Element.validItem : (e : Element) → e.carrier → Prop
  | .str, v => JSText.Valid v
  | .num, v => JSNumber.Valid v
  | .record s, v => s.Valid v
  | _, _ => True

theorem Element.accepts_iff (e : Element) (xs : List e.carrier) :
    e.accepts xs ↔ xs.length < NativeArray.limit ∧ ∀ x ∈ xs, e.validItem x := by
  cases e <;> simp [accepts, validItem]

variable {e f : Element} {xs ys : List e.carrier}

theorem Element.sublist (h : e.accepts xs) (sub : ys.Sublist xs) : e.accepts ys := by
  rw [accepts_iff] at h ⊢
  exact ⟨Nat.lt_of_le_of_lt sub.length_le h.1, fun x hx => h.2 x (sub.subset hx)⟩

theorem Element.slice (h : e.accepts xs) (a b : Offset) : e.accepts (Offset.slice xs a b) :=
  sublist h (Offset.slice_sublist xs a b)

theorem Element.filter (h : e.accepts xs) (p : e.carrier → Bool) :
    e.accepts (xs.filter p) :=
  sublist h (List.filter_sublist)

theorem Element.map (h : e.accepts xs) (g : e.carrier → f.carrier)
    (valid : ∀ x ∈ xs, e.validItem x → f.validItem (g x)) : f.accepts (xs.map g) := by
  rw [accepts_iff] at h ⊢
  refine ⟨by rw [List.length_map]; exact h.1, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact valid _ hx (h.2 x hx)

theorem Element.concat (hx : e.accepts xs) (hy : e.accepts ys)
    (bound : xs.length + ys.length < NativeArray.limit) : e.accepts (xs ++ ys) := by
  rw [accepts_iff] at hx hy ⊢
  exact ⟨by rw [List.length_append]; exact bound, fun x h =>
    (List.mem_append.mp h).elim (hx.2 x) (hy.2 x)⟩

theorem Element.literal (valid : ∀ x ∈ xs, e.validItem x) :
    e.accepts (NativeArray.elements xs) := by
  rw [accepts_iff]
  refine ⟨by simp; omega, fun x h => valid x ?_⟩
  exact List.mem_of_mem_take h

theorem Inputs.representable {x : JSNumber} (h : Inputs [.num] [.num x]) :
    ∃ bits : Binary64, bits.value = x := by
  cases h with
  | num _ valid _ => exact (Binary64.represents_iff x).mp valid

theorem Inputs.number_array {xs : List JSNumber} (h : Inputs [.array .num] [.array .num xs]) :
    xs.length < NativeArray.limit ∧ ∀ x ∈ xs, ∃ bits : Binary64, bits.value = x := by
  cases h with
  | array _ valid _ =>
    rw [Element.accepts_iff] at valid
    exact ⟨valid.1, fun x hx => (Binary64.represents_iff x).mp (valid.2 x hx)⟩

end Source.Scalar
