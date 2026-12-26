import EcmaArraySparseIteration

namespace ECMA.Arrays.Sparse.Iteration
open Primitive
open Methods (Trace indices)

variable {σ : Type} {m : Method} {cb : Callback σ} {s : Receiver σ} {target : State}
  {plan : List Nat} {out : Segment σ}

theorem Visits.ordered (proof : Visits m cb s target plan out) : out.calls.Sublist plan := by
  induction proof with
  | finished => exact .slnil
  | skip _ _ ih => exact ih.cons _
  | abrupt | stop => exact List.Sublist.cons_cons _ (List.nil_sublist _)
  | more _ _ _ _ ih => exact ih.cons_cons _

theorem Visits.no_skips (proof : Visits m cb s target plan out) (all : m.skipHoles = false) :
    out.calls <+: plan := by
  induction proof with
  | finished => exact List.prefix_refl _
  | skip skip => simp [all] at skip
  | abrupt | stop => exact ⟨_, rfl⟩
  | more _ _ _ _ ih =>
    obtain ⟨later, order⟩ := ih
    exact ⟨later, congrArg (List.cons _) order⟩

theorem Visits.preserves (proof : Visits m cb s target plan out)
    (safety : ∀ s item i, Valid s.array → Valid (cb s item i).state.array)
    (valid : Valid s.array) : Valid out.state.array := by
  have preserved {u : Receiver σ} {item i t result} (good : Valid u.array)
      (reply : cb u item i = ⟨t, result⟩) : Valid t.array := by
    have property := safety u item i good
    rw [reply] at property
    exact property
  induction proof with
  | finished => exact valid
  | skip _ _ ih => exact ih valid
  | abrupt _ thrown => exact preserved valid thrown
  | stop _ ok _ => exact preserved valid ok
  | more _ ok _ _ ih => exact ih (preserved valid ok)

theorem run_ordered (m : Method) (cb : Callback σ) (s : Receiver σ) :
    (run m cb s).calls.Sublist (indices m.last s.array.length) := (visits_walk ..).ordered

theorem run_nodup (m : Method) (cb : Callback σ) (s : Receiver σ) :
    (run m cb s).calls.Nodup := by
  apply (run_ordered m cb s).nodup
  have all : (List.range' 0 s.array.length).Nodup := List.nodup_range'
  unfold indices
  split
  · exact (List.reverse_perm _).symm.nodup all
  · exact all

theorem run_bound {i : Nat} (called : i ∈ (run m cb s).calls) : i < s.array.length := by
  have scheduled := (run_ordered m cb s).subset called
  unfold indices at scheduled
  split at scheduled <;> simp [List.mem_range'] at scheduled <;> exact scheduled

theorem run_index {i : Nat} (valid : Valid s.array) (called : i ∈ (run m cb s).calls) :
    (JSNumber.fromBig i).index? = some i ∧
      (JSNumber.fromBig i).toBig? = some (Int.ofNat i) := by
  have small : i < 2 ^ 53 := Nat.lt_of_lt_of_le (run_bound called)
    (Nat.le_trans valid.length (by decide))
  exact ⟨JSNumber.length_index _ (Nat.le_of_lt small), JSNumber.length_conversion _ small⟩

theorem run_preserves (m : Method) (cb : Callback σ) (s : Receiver σ)
    (safety : ∀ s item i, Valid s.array → Valid (cb s item i).state.array)
    (valid : Valid s.array) : Valid (run m cb s).state.array :=
  (visits_walk ..).preserves safety valid

-- The continuation gets the final receiver and private output, never
-- the receiver's original value. Both a throw and a stop discard it.
def continueWith (first : Segment σ) (later : Receiver σ → State → Segment σ) : Segment σ :=
  match first.result with
  | .ok (.more a) =>
    let tail := later first.state a
    { tail with calls := first.calls ++ tail.calls }
  | _ => first

private theorem continue_record (i : Nat) (out : Segment σ)
    (later : Receiver σ → State → Segment σ) :
    continueWith (out.record i) later = (continueWith out later).record i := by
  cases out with
  | mk reply calls =>
    cases reply with
    | mk s answer =>
      cases answer with
      | error => rfl
      | ok progress => cases progress <;> rfl

theorem walk_append (m : Method) (cb : Callback σ) (s : Receiver σ) (target : State)
    (front rest : List Nat) : walk m cb s target (front ++ rest) =
      continueWith (walk m cb s target front) (fun t a => walk m cb t a rest) := by
  induction front generalizing s target with
  | nil => rfl
  | cons i front ih =>
    rw [List.cons_append, walk, walk]
    split
    · exact ih ..
    · simp only
      cases cb s (s.array.get (.nat i)) (.fromBig i) with
      | mk t answer =>
        cases answer with
        | error => rfl
        | ok v =>
          simp only
          cases m.accept target i (s.array.get (.nat i)) v with
          | stop => rfl
          | more => simp only [ih, continue_record]

theorem short_circuit {front : List Nat}
    (prefixRun : walk m cb s target front = out)
    (halt : ∀ a, out.result ≠ .ok (.more a)) (rest : List Nat) :
    walk m cb s target (front ++ rest) = out := by
  rw [walk_append, prefixRun, continueWith]
  cases h : out.result with
  | error => rfl
  | ok p =>
    cases p with
    | more a => exact False.elim (halt a h)
    | stop => rfl

theorem deleted_skipped {i : Nat} (skip : m.skipHoles = true)
    (deleted : s.array.slots (.nat i) = none) :
    walk m cb s target (i :: plan) = walk m cb s target plan := by
  simp [walk, skip, State.has, deleted]

theorem deleted_invoked {i : Nat} (all : m.skipHoles = false)
    (deleted : s.array.slots (.nat i) = none) :
    let out := walk m cb s target (i :: plan)
    out.calls.head? = some i ∧
    ∃ t v, cb s .undef (.fromBig i) = ⟨t, v⟩ ∧
      match v with
      | .error e => out = ⟨⟨t, .error e⟩, [i]⟩
      | .ok answer =>
        match m.accept target i .undef answer with
        | .stop x => out = ⟨⟨t, .ok (.stop x)⟩, [i]⟩
        | .more a => out = (walk m cb t a plan).record i := by
  have read : s.array.get (.nat i) = .undef := by simp [State.get, deleted]
  simp only [walk, all, Bool.false_and, Bool.false_eq_true, ite_false, read]
  cases cb s .undef (.fromBig i) with
  | mk t answer =>
    cases answer with
    | error e => exact ⟨rfl, _, _, rfl, rfl⟩
    | ok v =>
      simp only
      cases h : m.accept target i .undef v <;>
        refine ⟨rfl, t, .ok v, rfl, ?_⟩ <;> simp [h]

end ECMA.Arrays.Sparse.Iteration
