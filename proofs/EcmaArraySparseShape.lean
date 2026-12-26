import EcmaArraySparseOrder

/- For every successful map, output slots exist precisely at the
   positions where the callback ran. Filter instead packs accepted
   values into a dense result. The receiver can change size arbitrarily
   between calls. Neither theorem assumes a pure callback. -/
namespace ECMA.Arrays.Sparse.Iteration
open Primitive
open Methods (Trace indices)

variable {σ : Type} {cb : Callback σ} {s : Receiver σ} {target : State}
  {plan : List Nat} {out : Segment σ} {answer : Progress}

theorem blank_ordinary {n : Nat} (h : n ≤ maxLength) : Ordinary (blank n) :=
  ⟨⟨h, by intros; contradiction, Nat.zero_le _, by intros; contradiction,
    fun nonzero => False.elim (nonzero rfl)⟩, rfl, rfl, rfl, by intros; contradiction⟩

private theorem map_length {i : Nat} (ok : Ordinary target) (inside : i < target.length)
    (v : Value) : (target.put (.nat i) { value := v }).length = target.length := by
  have h : i < maxLength := Nat.lt_of_lt_of_le inside ok.toValid.length
  rw [State.put]
  simp only [Key.bound, ite_eq_left h, Nat.max_eq_left (by omega : i + 1 ≤ target.length)]

private theorem map_slot (target : State) (i j : Nat) (v : Value) :
    (target.put (.nat i) { value := v }).has (.nat j) =
      (target.has (.nat j) || (j == i)) := by
  by_cases same : j = i <;> simp [State.has, State.put, State.replace, same]

private theorem map_result (trace : Visits .map cb s target plan out)
    (ok : Ordinary target) (bound : ∀ i ∈ plan, i < target.length)
    (success : out.result = .ok answer) :
    ∃ final, answer = .more final ∧ Ordinary final ∧ final.length = target.length ∧
      ∀ j, final.has (.nat j) = (target.has (.nat j) || out.calls.contains j) := by
  induction trace with
  | finished =>
    cases success
    exact ⟨_, rfl, ok, rfl, by intro j; simp⟩
  | skip _ _ ih => exact ih ok (fun j h => bound j (List.mem_cons_of_mem _ h)) success
  | abrupt => cases success
  | stop _ _ halt => cases halt
  | @more s t target i rest v next out _ _ again _ ih =>
    cases again
    have length := map_length ok (bound i List.mem_cons_self) v
    obtain ⟨final, same, valid, len, slots⟩ := ih (ok.put _ v)
      (fun j h => by rw [length]; exact bound j (List.mem_cons_of_mem _ h)) success
    refine ⟨final, same, valid, len.trans length, ?_⟩
    intro j
    rw [slots, map_slot]
    simp only [Trace.record, List.contains_cons, Bool.or_assoc]

theorem map_shape {answer : Result} (valid : Valid s.array)
    (success : (run .map cb s).result = .ok answer) :
    ∃ final, answer = .array final ∧ Ordinary final ∧ final.length = s.array.length ∧
      ∀ j, final.has (.nat j) = (run .map cb s).calls.contains j := by
  let trace := visits_walk .map cb s (blank s.array.length) (List.range' 0 s.array.length)
  change (walk .map cb s (blank s.array.length) (List.range' 0 s.array.length)).result.map _ =
    .ok answer at success
  cases h : (walk .map cb s (blank s.array.length) (List.range' 0 s.array.length)).result with
  | error => rw [h] at success; cases success
  | ok progress =>
    obtain ⟨final, rfl, ordinary, len, slots⟩ := map_result trace (blank_ordinary valid.length)
      (by intro j member; simpa [List.mem_range', blank] using member) h
    rw [h] at success
    cases success
    exact ⟨final, rfl, ordinary, len, fun j => slots j⟩

def Packed (a : State) : Prop := ∀ i, i < a.length → a.has (.nat i) = true

private theorem append_length (room : target.length < maxLength) (v : Value) :
    (target.put (.nat target.length) { value := v }).length = target.length + 1 := by
  simp [State.put, Key.bound, room]

private theorem Packed.append (packed : Packed target) (room : target.length < maxLength) (v : Value) :
    Packed (target.put (.nat target.length) { value := v }) := by
  intro i inside
  rw [append_length room] at inside
  rw [map_slot]
  by_cases same : i = target.length
  · simp [same]
  · rw [packed i (by omega), Bool.true_or]

private theorem filter_step (ok : Ordinary target) (packed : Packed target)
    (room : target.length < maxLength) {item response : Value} {i : Nat} {next : State}
    (continues : Method.filter.accept target i item response = .more next) :
    Ordinary next ∧ Packed next ∧ target.length ≤ next.length ∧ next.length ≤ target.length + 1 := by
  rw [Method.accept] at continues
  split at continues
  · cases continues
    exact ⟨ok.put .., packed.append room _, by rw [append_length room]; omega, Nat.le_of_eq (append_length room _)⟩
  · cases continues
    exact ⟨ok, packed, Nat.le_refl _, Nat.le_succ _⟩

private theorem filter_result (trace : Visits .filter cb s target plan out)
    (ok : Ordinary target) (packed : Packed target) (room : target.length + plan.length ≤ maxLength)
    (success : out.result = .ok answer) :
    ∃ final, answer = .more final ∧ Ordinary final ∧ Packed final ∧
      target.length ≤ final.length ∧ final.length ≤ target.length + out.calls.length := by
  induction trace with
  | finished =>
    cases success
    exact ⟨_, rfl, ok, packed, Nat.le_refl _, Nat.le_refl _⟩
  | skip _ _ ih => exact ih ok packed (by rw [List.length_cons] at room; omega) success
  | abrupt => cases success
  | stop _ _ halt => rw [Method.accept] at halt; split at halt <;> cases halt
  | more _ _ again _ ih =>
    rw [List.length_cons] at room
    obtain ⟨clear, dense, lo, hi⟩ := filter_step ok packed (by omega) again
    obtain ⟨final, same, valid, still, lower, upper⟩ := ih clear dense (by omega) success
    refine ⟨final, same, valid, still, Nat.le_trans lo lower, ?_⟩
    simp only [Trace.record, List.length_cons]
    omega

theorem filter_shape {answer : Result} (valid : Valid s.array)
    (success : (run .filter cb s).result = .ok answer) :
    ∃ final, answer = .array final ∧ Ordinary final ∧ Packed final ∧
      final.length ≤ (run .filter cb s).calls.length ∧
      (run .filter cb s).calls.length ≤ s.array.length := by
  let trace := visits_walk .filter cb s (blank 0) (List.range' 0 s.array.length)
  change (walk .filter cb s (blank 0) (List.range' 0 s.array.length)).result.map _ = .ok answer at success
  cases h : (walk .filter cb s (blank 0) (List.range' 0 s.array.length)).result with
  | error => rw [h] at success; cases success
  | ok progress =>
    obtain ⟨final, rfl, ordinary, packed, _, bound⟩ := filter_result trace
      (blank_ordinary (Nat.zero_le _)) (by intro i hi; exact False.elim (Nat.not_lt_zero i hi))
      (by simpa [blank] using valid.length) h
    rw [h] at success
    cases success
    have length := trace.ordered.length_le
    simp only [blank, Nat.zero_add] at bound
    rw [List.length_range'] at length
    exact ⟨final, rfl, ordinary, packed, bound, length⟩

end ECMA.Arrays.Sparse.Iteration
