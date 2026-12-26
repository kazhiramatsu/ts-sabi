import AsyncArrayFoldAdvance

/- The runner supplies precisely one next() per element, then one final
   next() returning done. Its budget is derived from the input. -/
namespace ECMA.AsyncArrayFold
open Objects
open AsyncFunctions (Body runSegment advance)

def entered (n : Nat) : AsyncFunctions.State :=
  {world := {heap
             promises := fun p => if p = base n then some (.pending []) else none
             cells := fun k => if k = 0 then some (base n,false) else none
             next := 1}
   fresh := base n+1}

def acquired (n : Nat) : AsyncFunctions.State :=
  ForAwait.changed (entered n) heap [.call 20 (.ref 10) []]

theorem enter (n : Nat) : AsyncFunctions.allocate (initial n) = some (pair n,entered n) := by
  rfl'

theorem acquire_ready (n : Nat) : Ready n 0 (acquired n) := by
  refine ⟨⟨?_,rfl,Nat.lt_succ_self _,Nat.lt_succ_self _,?_,?_,fun _ _ => rfl,rfl⟩,?_,rfl⟩
  · simp [acquired,ForAwait.changed,entered,pair]
  · intro p hp
    change base n + 1 ≤ p at hp
    simp [acquired,ForAwait.changed,entered,Nat.ne_of_gt hp]
  · intro q hq
    change 1 ≤ q at hq
    simp [acquired,ForAwait.changed,entered,Nat.ne_of_gt hq]
  · intro p hp
    simp [acquired,ForAwait.changed,entered,Nat.ne_of_lt hp]

def iterate (xs : List Int) (step : Int → Int → Int) :=
  ForAwait.loop (config xs) record (visit step) finish

theorem acquire (xs : List Int) (step : Int → Int → Int) (a : Int) :
    runSegment (config xs).host (pair xs.length) (body xs step a) (entered xs.length) =
      runSegment (config xs).host (pair xs.length) (iterate xs step (xs.length+1) a)
        (acquired xs.length) := by
  rfl'

structure Returned (n : Nat) (s t : AsyncFunctions.State) (pulls : Nat) (y : Int) : Prop where
  settled : t.world.promises (base n) = some (.fulfilled (.big y))
  idle : t.world.jobs = []
  count : t.nextTag = s.nextTag + 2 * pulls
  calls : cursorCalls t = cursorCalls s ++ List.replicate pulls (21,11)

section
variable {xs : List Int} {s t : AsyncFunctions.State} {i rem : Nat}
    {item : Option Int} {k : Val → Body} {n pulls : Nat} {y : Int}

theorem Returned.extend (rest : Returned n (continued xs s i rem item k) t pulls y) :
    Returned n s t (pulls+1) y := by
  refine ⟨rest.settled,rest.idle,?_,?_⟩
  · have cnt : t.nextTag = s.nextTag+2+2*pulls := rest.count
    omega
  · rw [rest.calls,continued_calls,List.replicate_succ,List.append_assoc]
    rfl

theorem terminate (a : Int) (ready : Ready xs.length i s) :
    ∃ t, (runSegment (config xs).host (pair xs.length) (finish a) s >>=
      advance (config xs).host 0) = some t ∧ Returned xs.length s t 0 a := by
  have pending : (s.world.mark (pair xs.length) true).promises (base xs.length) =
      some (.pending []) := ready.pending
  rw [finish,Body.ret,runSegment,AsyncFunctions.exitOutcome,Promises.forward,
    Promises.resolve,Promises.claim_open _ ready.unused]
  change ∃ t, (Option.bind (Promises.settle (base xs.length) (.ok (.big a))
    (s.world.mark (pair xs.length) true)) _ >>= _) = some t ∧ _
  rw [Promises.settle_fifo _ pending]
  refine ⟨_,rfl,?_,?_,rfl,?_⟩
  · simp [Promises.State.record,Promises.Status.settled]
  · simp [Promises.State.mark,ready.idle]
  · simp [cursorCalls,Promises.State.record,Promises.State.putStatus,Promises.State.mark]

def inspect (xs : List Int) (step : Int → Int → Int) (rem : Nat) (a : Int) :=
  ForAwait.inspect (config xs) (finish a) fun v =>
    (visit step a v).exec (config xs) record (iterate xs step rem) finish

theorem iterate_step (xs : List Int) (step : Int → Int → Int) (rem : Nat) (a : Int) :
    iterate xs step (rem+1) a = ForAwait.pull (config xs) record rem (inspect xs step rem a) :=
  by rw [iterate,ForAwait.loop]; rfl

theorem at_end (step : Int → Int → Int) (a : Int)
    (here : s.world.heap (wrapper xs.length 1) = result none) :
    runSegment (config xs).host (pair xs.length)
      (inspect xs step 0 a (.ref (wrapper xs.length 1))) s =
      runSegment (config xs).host (pair xs.length) (finish a) s := by
  unfold result at here
  rw [inspect,ForAwait.done_stops _ (read_done (xs := xs) here) rfl,unchanged]

theorem on_value (step : Int → Int → Int) (a x : Int)
    (here : s.world.heap (wrapper xs.length (rem+1)) = result (some x)) :
    runSegment (config xs).host (pair xs.length)
      (inspect xs step rem a (.ref (wrapper xs.length (rem+1)))) s =
      runSegment (config xs).host (pair xs.length) (iterate xs step rem (step a x)) s := by
  unfold result at here
  rw [inspect,ForAwait.value_received _ (read_done (xs := xs) here) rfl
    (read_value (xs := xs) here),unchanged,unchanged]
  rfl

theorem iterate_total (step : Int → Int → Int) (a : Int) (rest : List Int)
    (ready : Ready xs.length i s) (suffix : xs.drop i = rest) :
    ∃ t, (runSegment (config xs).host (pair xs.length) (iterate xs step (rest.length+1) a) s >>=
      advance (config xs).host (turns rest.length)) = some t ∧
        Returned xs.length s t (rest.length+1) (rest.foldl step a) := by
  induction rest generalizing s i a with
  | nil =>
    have found : xs[i]? = none := by rw [← List.head?_drop,suffix]; rfl
    let k := inspect xs step 0 a
    obtain ⟨t,done,returned⟩ := terminate a (continued_ready none k 0 ready)
    refine ⟨t,?_,returned.extend⟩
    rw [iterate_step]
    simp only [List.length_nil]
    apply two_jobs (jobs := 0) ready found (Nat.zero_le _)
    rw [at_end step a continued_result]
    exact done
  | cons x rest ih =>
    have found : xs[i]? = some x := by rw [← List.head?_drop,suffix]; rfl
    have next : xs.drop (i+1) = rest := by rw [← List.tail_drop,suffix]; rfl
    have bound : rest.length+1 ≤ xs.length := by
      have h := congrArg List.length suffix
      rw [List.length_drop,List.length_cons] at h
      omega
    let k := inspect xs step (rest.length+1) a
    obtain ⟨t,done,returned⟩ :=
      ih (step a x) (continued_ready (some x) k (rest.length+1) ready) next
    refine ⟨t,?_,returned.extend⟩
    rw [List.length_cons,iterate_step,show turns (rest.length+1) = turns rest.length + 2 by
      unfold turns; omega]
    apply two_jobs ready found bound
    rw [on_value step a x continued_result]
    exact done

end

-- Observable result, exact number of resume tags, and calls including
-- the intrinsic sync iterator method followed by all next invocations.
def Execution (xs : List Int) (step : Int → Int → Int) (a y : Int) : Prop :=
  ∃ t, execute xs step a (turns xs.length) = some (base xs.length,t) ∧
    t.world.promises (base xs.length) = some (.fulfilled (.big y)) ∧ t.world.jobs = [] ∧
    t.nextTag = turns xs.length ∧
    cursorCalls t = (20,10) :: List.replicate (xs.length+1) (21,11)

theorem total (xs : List Int) (step : Int → Int → Int) (a : Int) :
    Execution xs step a (xs.foldl step a) := by
  obtain ⟨t,done,returned⟩ := iterate_total step a xs (xs := xs)
    (acquire_ready xs.length) List.drop_zero
  obtain ⟨u,paused,continued⟩ := Option.bind_eq_some_iff.mp done
  refine ⟨t,?_,returned.settled,returned.idle,?_,returned.calls⟩
  · simp [execute,AsyncFunctions.run,AsyncFunctions.start,enter,acquire,paused,continued]
    rfl
  · exact returned.count.trans (Nat.zero_add _)

theorem execution_iff {xs : List Int} {step : Int → Int → Int} {a y : Int} :
    Execution xs step a y ↔ y = xs.foldl step a := by
  constructor
  · rintro ⟨t,ran,settled,_⟩
    obtain ⟨u,same,actual,_⟩ := total xs step a
    rw [ran] at same
    cases same
    rw [settled] at actual
    cases actual
    rfl
  · rintro rfl
    exact total xs step a

theorem Execution.fifo {xs : List Int} {step : Int → Int → Int} {a y : Int}
    (exec : Execution xs step a y) :
    ∃ t seen, execute xs step a (turns xs.length) = some (base xs.length,t) ∧
      seen.length = turns xs.length ∧ Promises.QueueTrace (config xs).host
        (initial xs.length).world seen t.world := by
  obtain ⟨t,ran,_⟩ := exec
  obtain ⟨seen,count,trace⟩ := AsyncFunctions.run_trace ran
  exact ⟨t,seen,ran,count,trace⟩

end ECMA.AsyncArrayFold
