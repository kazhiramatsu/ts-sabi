import AsyncArrayFind

namespace ECMA.AsyncArrayFind
open Objects
open AsyncFunctions (Body runSegment advance)
open AsyncArrayFold (Ready base pair wrapper config record finish heap result
  continued cursorCalls index continued_result continued_ready two_jobs)

section
variable {xs : List Int} {s : AsyncFunctions.State} {i rem : Nat}
    {test : Int → Bool} {x : Int}

theorem at_end (mode : ExitMode) (test : Int → Bool) (a : Int)
    (here : s.world.heap (wrapper xs.length 1) = result none) :
    runSegment (config xs).host (pair xs.length)
      (inspect xs mode test 0 a (.ref (wrapper xs.length 1))) s =
      runSegment (config xs).host (pair xs.length) (finish a) s := by
  unfold result at here
  rw [inspect,ForAwait.done_stops _ (AsyncArrayFold.read_done (xs := xs) here) rfl,
    AsyncArrayFold.unchanged]

theorem on_match (mode : ExitMode) (a : Int) (hit : test x = true)
    (here : s.world.heap (wrapper xs.length (rem+1)) = result (some x)) :
    runSegment (config xs).host (pair xs.length)
      (inspect xs mode test rem a (.ref (wrapper xs.length (rem+1)))) s =
      runSegment (config xs).host (pair xs.length) (closing xs mode x) s := by
  unfold result at here
  rw [inspect,ForAwait.value_received _ (AsyncArrayFold.read_done (xs := xs) here) rfl
    (AsyncArrayFold.read_value (xs := xs) here),AsyncArrayFold.unchanged,AsyncArrayFold.unchanged]
  simp only [AsyncArrayFold.value,visit,hit,ite_true]
  cases mode <;> rfl'

theorem on_skip (mode : ExitMode) (a : Int) (skip : test x = false)
    (here : s.world.heap (wrapper xs.length (rem+1)) = result (some x)) :
    runSegment (config xs).host (pair xs.length)
      (inspect xs mode test rem a (.ref (wrapper xs.length (rem+1)))) s =
      runSegment (config xs).host (pair xs.length) (iterate xs mode test rem a) s := by
  unfold result at here
  rw [inspect,ForAwait.value_received _ (AsyncArrayFold.read_done (xs := xs) here) rfl
    (AsyncArrayFold.read_value (xs := xs) here),AsyncArrayFold.unchanged,AsyncArrayFold.unchanged]
  simp only [AsyncArrayFold.value,visit,skip,Bool.false_eq_true,ite_false]
  rfl'

theorem hit_counts (tail : List Int) (a : Int) (hit : test x = true) :
    pulls (x :: tail) test = 1 ∧ closes (x :: tail) test = 1 ∧
    turns (x :: tail) test = 3 ∧ output (x :: tail) test a = x := by
  simp [turns,pulls,closes,output,hit]

theorem skip_counts (tail : List Int) (a : Int) (skip : test x = false) :
    pulls (x :: tail) test = pulls tail test + 1 ∧ closes (x :: tail) test = closes tail test ∧
    turns (x :: tail) test = turns tail test + 2 ∧ output (x :: tail) test a = output tail test a := by
  simp [turns,pulls,closes,output,skip]
  omega

theorem iterate_total (mode : ExitMode) (test : Int → Bool) (a : Int) (rest : List Int)
    (ready : Ready xs.length i s) (pristine : s.world.heap 11 = heap 11)
    (suffix : xs.drop i = rest) :
    ∃ t, (runSegment (config xs).host (pair xs.length) (iterate xs mode test (rest.length+1) a) s >>=
      advance (config xs).host (turns rest test)) = some t ∧
        Returned xs.length i s t (pulls rest test) (closes rest test)
          (turns rest test) (output rest test a) := by
  induction rest generalizing s i with
  | nil =>
    have found : xs[i]? = none := by rw [← List.head?_drop,suffix]; rfl
    let k := inspect xs mode test 0 a
    obtain ⟨t,done,returned⟩ := terminate (xs := xs) a (continued_ready none k 0 ready)
    refine ⟨t,?_,returned.extend⟩
    rw [iterate_step,List.length_nil]
    apply two_jobs (jobs := 0) ready found (Nat.zero_le _)
    rw [at_end mode test a continued_result,done]
    rfl
  | cons x rest ih =>
    have found : xs[i]? = some x := by rw [← List.head?_drop,suffix]; rfl
    have next : xs.drop (i+1) = rest := by rw [← List.tail_drop,suffix]; rfl
    have bound : rest.length+1 ≤ xs.length := by
      have h := congrArg List.length suffix
      rw [List.length_drop,List.length_cons] at h
      omega
    let k := inspect xs mode test (rest.length+1) a
    have entered := continued_ready (some x) k (rest.length+1) ready
    have kept := continued_pristine (xs := xs) (i := i) (rem := rest.length+1)
      (item := some x) (k := k) pristine
    cases answer : test x with
    | true =>
      obtain ⟨reads,closed,jobs,out⟩ := hit_counts rest a answer
      obtain ⟨t,done,returned⟩ := close_returns (xs := xs) mode x entered kept
      rw [reads,closed,jobs,out]
      refine ⟨t,?_,returned.extend⟩
      rw [List.length_cons,iterate_step]
      apply two_jobs (jobs := 1) ready found bound
      rw [on_match mode a answer continued_result]
      exact done
    | false =>
      obtain ⟨reads,closed,jobs,out⟩ := skip_counts rest a answer
      obtain ⟨t,done,returned⟩ := ih entered kept next
      rw [reads,closed,jobs,out]
      refine ⟨t,?_,returned.extend⟩
      rw [List.length_cons,iterate_step]
      apply two_jobs ready found bound
      rw [on_skip mode a answer continued_result]
      exact done

end

def Execution (xs : List Int) (mode : ExitMode) (test : Int → Bool) (a y : Int) : Prop :=
  ∃ t, execute xs mode test a (turns xs test) = some (base xs.length,t) ∧
    t.world.promises (base xs.length) = some (.fulfilled (.big y)) ∧ t.world.jobs = [] ∧
    t.nextTag = turns xs test ∧
    cursorCalls t = (20,10) :: List.replicate (pulls xs test) (21,11) ∧
    index t.world.heap = some (pulls xs test) ∧ closeCount xs.length t = closes xs test

theorem total (xs : List Int) (mode : ExitMode) (test : Int → Bool) (a : Int) :
    Execution xs mode test a (output xs test a) := by
  obtain ⟨t,done,returned⟩ := iterate_total mode test a xs (xs := xs)
    (AsyncArrayFold.acquire_ready xs.length) rfl List.drop_zero
  obtain ⟨u,paused,continued⟩ := Option.bind_eq_some_iff.mp done
  refine ⟨t,?_,returned.settled,returned.idle,returned.count.trans (Nat.zero_add _),
    returned.calls,?_,returned.close.trans (Nat.zero_add _)⟩
  · simp [execute,AsyncFunctions.run,AsyncFunctions.start,AsyncArrayFold.enter,acquire,paused,continued]
    rfl
  · rw [returned.position,Nat.zero_add]

theorem execution_iff {xs : List Int} {mode : ExitMode} {test : Int → Bool} {a y : Int} :
    Execution xs mode test a y ↔ y = output xs test a := by
  constructor
  · rintro ⟨t,ran,settled,_⟩
    obtain ⟨u,same,actual,_⟩ := total xs mode test a
    rw [ran] at same
    cases same
    rw [settled] at actual
    cases actual
    rfl
  · rintro rfl
    exact total xs mode test a

end ECMA.AsyncArrayFind
