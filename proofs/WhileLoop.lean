import IndexLoop

/- A counted while has an explicit increment after the update. The only
   paths entering the next test have passed that increment. A successful
   exit exposes the final number counter to the return expression. -/
theorem JSNumber.counter_length (i n : Nat) (h : i < 4294967296) :
    (JSNumber.fromBig i).equalLength n = decide (i = n) := by
  rw [Bool.eq_iff_iff, JSNumber.equal_length_iff, ← JSNumber.position_iff,
    JSNumber.length_index i (by omega)]
  simp

namespace WhileLoop
open IndexLoop
variable {α β γ ι : Type} (counter : Counter ι)

def run (xs : List β) (step : α → β → Nat → Term α) :
    Nat → ι → α → Option (Except Fault (α × ι))
  | 0, _, _ => none
  | fuel + 1, index, state =>
    if counter.test index xs.length then
      match counter.key index, read counter xs index with
      | some i, .ok x =>
        match (step state x i).execute with
        | .error f => some (.error f)
        | .ok next => run xs step fuel (counter.increment index) next
      | _, .error f => some (.error f)
      | none, .ok _ => some (.error .bounds)
    else some (.ok (state, index))

-- Even for insufficient fuel the two machines agree on exhaustion.
-- Successful termination identifies the index exactly, including at 0.
theorem counter_at_exit (xs : List β) (step : α → β → Nat → Term α) (fuel i : Nat)
    (state : α) (valid : xs.length < NativeArray.limit) (live : i ≤ xs.length) :
    run counter xs step fuel (counter.encode i) state =
      (runAt counter xs step fuel (counter.encode i) state).map
        (Except.map (fun a => (a, counter.encode xs.length))) := by
  induction fuel generalizing i state with
  | zero => rfl
  | succ fuel ih =>
    have safe := Nat.lt_of_le_of_lt live valid
    rw [run, runAt, counter.compare _ _ safe valid]
    by_cases h : i < xs.length
    · simp only [decide_eq_true h, ↓reduceIte, counter.index _ safe]
      cases read counter xs (counter.encode i) with
      | error => rfl
      | ok x =>
        simp only
        cases (step state x i).execute with
        | error => rfl
        | ok next =>
          simp only [counter.advance _ safe]
          exact ih (i + 1) next h
    · have he : i = xs.length := by omega
      rw [decide_eq_false h, he]
      rfl

theorem complete (xs : List β) (step : α → β → Nat → Term α) (state : α)
    (valid : xs.length < NativeArray.limit) :
    run counter xs step (xs.length + 1) (counter.encode 0) state =
      some ((Term.reduceIndexed step state xs).execute.map
        (fun a => (a, counter.encode xs.length))) := by
  rw [counter_at_exit counter _ _ _ _ _ valid (Nat.zero_le _)]
  have h := suffixAt counter step state [] xs valid _ (Nat.lt_succ_self _)
  exact congrArg (Option.map (Except.map (fun a => (a, counter.encode xs.length)))) h

-- A successful computation includes one last comparison after visiting
-- every element. Faulty executions can finish earlier.
theorem needs_fuel (xs : List β) (step : α → β → Nat → Term α)
    (fuel i : Nat) (s : α) (valid : xs.length < NativeArray.limit)
    (short : i + fuel ≤ xs.length) (result : α × ι) :
    run counter xs step fuel (counter.encode i) s ≠ some (.ok result) := by
  induction fuel generalizing i s with
  | zero => intro h; contradiction
  | succ fuel ih =>
    have live : i < xs.length := by omega
    have safe := Nat.lt_trans live valid
    simp only [run, counter.compare _ _ safe valid, decide_eq_true live, ↓reduceIte,
      counter.index _ safe, counter.advance _ safe]
    cases read counter xs (counter.encode i) with
    | error => simp
    | ok x =>
      simp only
      cases (step s x i).execute with
      | error => simp
      | ok next => exact ih (i + 1) next (by omega)

theorem exact_fuel (xs : List β) (step : α → β → Nat → Term α)
    (s result : α) (valid : xs.length < NativeArray.limit)
    (success : (Term.reduceIndexed step s xs).execute = .ok result) (fuel : Nat) :
    run counter xs step fuel (counter.encode 0) s =
      some (.ok (result, counter.encode xs.length)) ↔ xs.length < fuel := by
  constructor
  · intro h
    by_cases enough : xs.length < fuel
    · exact enough
    · exact False.elim (needs_fuel counter xs step fuel 0 s valid (by omega) _ h)
  · intro enough
    rw [counter_at_exit counter _ _ _ _ _ valid (Nat.zero_le _)]
    have ran : runAt counter xs step fuel (counter.encode 0) s =
        some (Term.reduceIndexed step s xs).execute :=
      suffixAt counter step s [] xs valid fuel enough
    rw [ran, success]
    rfl

def start (xs : List β) (step : α → β → Nat → Term α) (seed : Term α) :
    Option (Except Fault (α × JSNumber)) :=
  match seed.execute with
  | .error f => some (.error f)
  | .ok a => run number xs step (xs.length + 1) (number.encode 0) a

def finish (xs : List β) (step : α → β → Nat → Term α)
    (seed : Term α) (post : α → JSNumber → Term γ) :=
  (start xs step seed).map fun r => r.bind fun p => (post p.1 p.2).execute

theorem finish_positions (xs : List β) (step : α → β → Nat → Term α)
    (seed : Term α) (post : α → JSNumber → Term γ) (valid : xs.length < NativeArray.limit) :
    finish xs step seed post = some
      (Term.bind (Term.bind seed (fun s => Term.reduceIndexed step s xs))
        (fun a => Term.bind (Term.unary (Term.ret xs) (fun vs => JSNumber.fromBig (Int.ofNat vs.length)))
          (fun i => post a i))).execute := by
  rw [finish, start, Term.execute_bind, Term.execute_bind]
  cases seed.execute with
  | error => rfl
  | ok a =>
    simp only [complete number xs step a valid, Except.bind, Option.map_some,
      Term.execute_bind, Term.execute_unary, Term.execute_ret, Except.map]
    cases (Term.reduceIndexed step a xs).execute <;> rfl

theorem finish_fold (xs : List β) (step : α → β → Term α)
    (seed : Term α) (post : α → JSNumber → Term γ) (valid : xs.length < NativeArray.limit) :
    finish xs (fun a x _ => step a x) seed post = some
      (Term.bind (Term.bind seed (fun s => Term.fold step s xs))
        (fun a => Term.bind (Term.unary (Term.ret xs) (fun vs => JSNumber.fromBig (Int.ofNat vs.length)))
          (fun i => post a i))).execute := by
  rw [finish_positions xs _ seed post valid]
  simp only [Term.execute_bind, Term.reduceIndexed, Term.reduceFrom_ignore, Term.reduce_eq_fold]

end WhileLoop
