import AsyncArrayFoldResume

namespace ECMA.AsyncArrayFold
open Objects
open AsyncFunctions (Body runSegment advance)

section
variable {xs : List Int} {s t : AsyncFunctions.State} {i rem jobs : Nat}
    {item : Option Int} {k : Val → Body}

theorem continued_result :
    (continued xs s i rem item k).world.heap (wrapper xs.length (rem+1)) =
      ForAwait.Adapter.result (.prim (value item)) item.isNone :=
  put_here _ _ _

theorem continued_promises {p : Ref} (diff : p ≠ s.fresh) (next : p ≠ s.fresh+1) :
    (continued xs s i rem item k).world.promises p = s.world.promises p := by
  simp [continued,delivered,noticed,boxed,popped,AsyncFunctions.State.clear,waiting,
    waitingValue,AsyncFunctions.paused,AsyncFunctions.primitiveWorld,AsyncFunctions.State.save,
    Promises.State.objects,Promises.State.putStatus,Promises.State.record,Promises.State.mark,
    observed,ForAwait.changed,opened,diff,next]

theorem continued_cells {q : Nat} (diff : q ≠ s.world.next) (next : q ≠ s.world.next+1) :
    (continued xs s i rem item k).world.cells q = s.world.cells q := by
  simp [continued,delivered,noticed,boxed,popped,AsyncFunctions.State.clear,waiting,
    waitingValue,AsyncFunctions.paused,AsyncFunctions.primitiveWorld,AsyncFunctions.State.save,
    Promises.State.objects,Promises.State.putStatus,Promises.State.record,Promises.State.mark,
    observed,ForAwait.changed,opened,child,diff,next]

theorem continued_ready (item : Option Int) (k : Val → Body) (rem : Nat)
    (ready : Ready xs.length i s) : Ready xs.length (i+1) (continued xs s i rem item k) := by
  have before : base xs.length < s.fresh := ready.before
  have earlier : 0 < s.world.next := ready.earlier
  refine ⟨⟨?_, ?_, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt before)),
    Nat.lt_succ_of_lt (Nat.lt_succ_of_lt earlier), ?_, ?_, ?_, rfl⟩, ?_, ?_⟩
  · rw [continued_promises (p := (pair xs.length).promise)
      (Nat.ne_of_lt before) (Nat.ne_of_lt (Nat.lt_succ_of_lt before))]
    exact ready.pending
  · rw [continued_cells (q := (pair xs.length).cell)
      (Nat.ne_of_lt earlier) (Nat.ne_of_lt (Nat.lt_succ_of_lt earlier))]
    exact ready.unused
  · intro p lt
    change s.fresh+3 ≤ p at lt
    have h₁ : p ≠ s.fresh := Nat.ne_of_gt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt lt))
    have h₂ : p ≠ s.fresh+1 := Nat.ne_of_gt (Nat.lt_of_succ_lt lt)
    rw [continued_promises h₁ h₂]
    exact ready.refs p (Nat.le_of_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt lt)))
  · intro q lt
    change s.world.next+2 ≤ q at lt
    have h₁ : q ≠ s.world.next := by omega
    have h₂ : q ≠ s.world.next+1 := by omega
    rw [continued_cells h₁ h₂]
    exact ready.cells q (by omega)
  · intro q lt
    change s.nextTag+2 ≤ q at lt
    have h₁ : q ≠ s.nextTag := by omega
    have h₂ : q ≠ s.nextTag+1 := by omega
    simp [continued,delivered,boxed,popped,AsyncFunctions.State.clear,waiting,waitingValue,
      AsyncFunctions.paused,AsyncFunctions.State.save,observed,ForAwait.changed,opened,
      h₁,h₂,ready.tags q (by omega)]
  · intro p lt
    have h₁ : p ≠ s.fresh := Nat.ne_of_lt (Nat.lt_trans lt before)
    have h₂ : p ≠ s.fresh+1 := Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_trans lt before))
    rw [continued_promises h₁ h₂]
    exact ready.below p lt
  · have ne : 16 ≠ wrapper xs.length (rem+1) := by unfold wrapper; omega
    change index (put (pulled s.world.heap i item) (wrapper xs.length (rem+1)) _) = _
    simp only [index,put_other _ _ ne]
    exact cursor_advanced _ _ _

theorem continued_calls :
    cursorCalls (continued xs s i rem item k) = cursorCalls s ++ [(21,11)] := by
  simp [cursorCalls,continued,delivered,noticed,boxed,popped,AsyncFunctions.State.clear,
    waiting,waitingValue,AsyncFunctions.paused,AsyncFunctions.primitiveWorld,
    AsyncFunctions.State.save,Promises.State.objects,Promises.State.putStatus,
    Promises.State.record,Promises.State.mark,observed,ForAwait.changed,opened]

theorem two_jobs (ready : Ready xs.length i s) (found : xs[i]? = item)
    (bound : rem ≤ xs.length)
    (rest : (runSegment (config xs).host (pair xs.length) (k (.ref (wrapper xs.length (rem+1))))
      (continued xs s i rem item k) >>= advance (config xs).host jobs) = some t) :
    (runSegment (config xs).host (pair xs.length) (ForAwait.pull (config xs) record rem k) s >>=
      advance (config xs).host (jobs+2)) = some t := by
  obtain ⟨u, returned, rest⟩ := Option.bind_eq_some_iff.mp rest
  simp [pull_pauses rem k ready found,advance,resume_wrapper item k ready bound,
    resume_parent returned,rest]

end
end ECMA.AsyncArrayFold
