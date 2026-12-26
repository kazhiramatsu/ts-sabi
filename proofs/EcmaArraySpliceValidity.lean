import EcmaArraySpliceLaws

/- Invariants must survive abrupt exits too. No Ordinary hypothesis
   here. A non-extensible, pinned or read-only array may fail mid-loop. -/
namespace ECMA.Arrays.Sparse.Splice

variable {s : State}

private theorem bind_valid (out : Completion) (valid : Valid out.state)
    (next : State → Completion) (step : ∀ t, Valid t → Valid (next t).state) :
    Valid (out.bind next).state := by
  rw [Completion.bind]
  split
  · exact valid
  · exact step _ valid

theorem move_valid (valid : Valid s) (src dst : Nat) : Valid (move s src dst).state := by
  rw [move]
  split
  · exact valid.write _ _
  · exact valid.erase _

theorem left_valid (valid : Valid s) (src dst n : Nat) : Valid (left s src dst n).state := by
  induction n generalizing src dst s with
  | zero => exact valid
  | succ n ih =>
    rw [left]
    exact bind_valid _ (move_valid valid _ _) _ (fun _ h => ih h _ _)

theorem right_valid (valid : Valid s) (src dst n : Nat) : Valid (right s src dst n).state := by
  induction n generalizing s with
  | zero => exact valid
  | succ n ih =>
    rw [right]
    exact bind_valid _ (move_valid valid _ _) _ (fun _ h => ih h)

theorem trim_valid (valid : Valid s) (start n : Nat) : Valid (trim s start n).state := by
  induction n generalizing s with
  | zero => exact valid
  | succ n ih =>
    rw [trim]
    exact bind_valid _ (valid.erase _) _ (fun _ h => ih h)

theorem relocate_valid (valid : Valid s) (p : Plan) : Valid (relocate s p).state := by
  simp only [relocate]
  split
  · exact bind_valid _ (left_valid valid _ _ _) _ (fun _ h => trim_valid h _ _)
  split
  · exact right_valid valid _ _ _
  · exact valid

theorem prepare_valid (valid : Valid s) (p : Plan) : Valid (prepare s p).state :=
  bind_valid _ (relocate_valid valid p) _ (fun _ h => Stack.writes_valid h _ _)

theorem splice_valid (valid : Valid s) (args : Arguments) : Valid (splice s args).state := by
  simp only [splice, splicePlan]
  split
  · exact valid
  · exact bind_valid _ (prepare_valid valid _) _ (fun _ h => h.assignLength _)

theorem deleted_valid (valid : Valid s) (args : Arguments) :
    Ordinary (removed s (plan s.length args)) := by
  have h := plan_fits s.length args
  unfold Plan.fits at h
  apply fresh_ordinary
  have bound := valid.length
  omega

theorem failed_before_resize {p : Plan} {t : State} {e : Error}
    (safe : p.size s.length ≤ Stack.safeLength) (failedStep : prepare s p = failed t e) :
    splicePlan s p = ⟨t, .error e⟩ := by
  simp only [splicePlan, ite_eq_right (Nat.not_lt_of_ge safe), failedStep]
  rfl

theorem failed_length {p : Plan} {t : State} (safe : p.size s.length ≤ Stack.safeLength)
    (ready : prepare s p = done t) (readOnly : t.writable = false) :
    splicePlan s p = ⟨t, .error .typeError⟩ := by
  simp [splicePlan, Nat.not_lt_of_ge safe, ready, Completion.bind, done, State.assignLength, readOnly, failed]

end ECMA.Arrays.Sparse.Splice
