import EndIndex
import Iteration
import IndexedReduction

/- The index in a JavaScript for loop is a binary64 number. Every native
   array length and every counter through the final failed test is exact.
   The operational loop evaluates the comparison, indexed access, body
   and increment in order, stopping immediately at the first fault. -/
namespace JSNumber

theorem add_integers (x y : Int) (hx : x.natAbs ≤ 2 ^ 53) (hy : y.natAbs ≤ 2 ^ 53) :
    (fromBig x).add (fromBig y) = fromBig (x + y) := by
  obtain ⟨a, ha, fa, ua⟩ := fromBig_exact x hx
  obtain ⟨b, hb, fb, ub⟩ := fromBig_exact y hy
  rw [add, ha, hb, rounded_fromBig (x + y)]
  simp only [JSNum.add, JSNum.addRanks, Nat.ne_of_lt fa, Nat.ne_of_lt fb,
    ↓reduceIte, ua, ub, Int.add_mul]
  have sign : (fromBig x).isNegZero = false := rfl
  rw [sign]
  simp [withSign]

theorem increment_index (i : Nat) (h : i < NativeArray.limit) :
    (fromBig i).add (fromBig 1) = fromBig (i + 1 : Nat) := by
  unfold NativeArray.limit at h
  rw [add_integers _ _ (by simpa using (show i ≤ 2 ^ 53 by omega)) (by decide)]
  rfl

theorem index_test (i n : Nat) (hi : i < NativeArray.limit) (hn : n < NativeArray.limit) :
    (fromBig i).lt (fromBig n) = decide (i < n) := by
  unfold NativeArray.limit at hi hn
  exact (Source.Scalar.Binary.length_length i n (by omega) (by omega) .lt).symm

end JSNumber

namespace IndexLoop
open JSNumber
variable {α β : Type}

structure Counter (ι : Type) where
  encode : Nat → ι
  test : ι → Nat → Bool
  key : ι → Option Nat
  increment : ι → ι
  compare (i n : Nat) : i < NativeArray.limit → n < NativeArray.limit →
    test (encode i) n = decide (i < n)
  index (i : Nat) : i < NativeArray.limit → key (encode i) = some i
  advance (i : Nat) : i < NativeArray.limit → increment (encode i) = encode (i + 1)

def number : Counter JSNumber where
  encode i := fromBig i
  test i n := i.lt (fromBig n)
  key := JSNumber.index?
  increment i := i.add (fromBig 1)
  compare := index_test
  index i small := length_index i (by unfold NativeArray.limit at small; omega)
  advance := increment_index

variable {ι : Type} (counter : Counter ι)

def read (xs : List β) (index : ι) :=
  Outcome.checked .bounds ((counter.key index).bind fun n => xs[n]?)

theorem read_number [Inhabited β] (xs : List β) (index : JSNumber) :
    (Term.byNumber (.ret xs) (.ret index)).execute = read number xs index := by
  rw [Term.execute_byNumber, Term.execute_ret, Term.execute_ret]
  rfl

-- The numeric counter reaches the body only after a successful index
-- conversion. This makes the position used by the body the exact index
-- that supplied its current element.
def runAt (xs : List β) (step : α → β → Nat → Term α) :
    Nat → ι → α → Option (Except Fault α)
  | 0, _, _ => none
  | fuel + 1, index, state =>
    if counter.test index xs.length then
      match read counter xs index with
      | .error f => some (.error f)
      | .ok x =>
        match counter.key index with
        | none => some (.error .bounds)
        | some i =>
          match (step state x i).execute with
          | .error f => some (.error f)
          | .ok next => runAt xs step fuel (counter.increment index) next
    else some (.ok state)

theorem read_current (seen : List β) (x : β) (tail : List β)
    (valid : (seen ++ x :: tail).length < NativeArray.limit) :
    read counter (seen ++ x :: tail) (counter.encode seen.length) = .ok x := by
  simp only [List.length_append, List.length_cons] at valid
  have index := counter.index seen.length (by omega)
  rw [read, index, Option.bind_some, List.getElem?_append_right (by omega), Nat.sub_self]
  rfl

theorem suffixAt (step : α → β → Nat → Term α) (state : α) (seen tail : List β)
    (valid : (seen ++ tail).length < NativeArray.limit) (fuel : Nat) (enough : tail.length < fuel) :
    runAt counter (seen ++ tail) step fuel (counter.encode seen.length) state =
      some (Term.reduceFrom step seen.length state tail).execute := by
  induction tail generalizing seen state fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [List.append_nil] at valid ⊢
      rw [runAt, counter.compare _ _ valid valid, decide_eq_false (Nat.lt_irrefl _)]
      rfl
  | cons x tail ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have live : seen.length < (seen ++ x :: tail).length := by simp
      have safe := Nat.lt_trans live valid
      simp only [runAt, counter.compare _ _ safe valid, decide_eq_true live, ↓reduceIte,
        read_current counter seen x tail valid, counter.index _ safe, Term.reduceFrom_cons]
      cases h : (step state x seen.length).execute with
      | error f => rfl
      | ok next =>
        simp only [Except.bind, counter.advance seen.length safe]
        have inductionStep := ih next (seen ++ [x]) (by simpa using valid) fuel (by simpa using enough)
        rw [List.length_append, List.length_singleton, List.append_assoc,
          List.singleton_append] at inductionStep
        exact inductionStep

def run (xs : List β) (step : α → β → Term α) :=
  runAt counter xs (fun s x _ => step s x)

theorem suffix (step : α → β → Term α) (state : α) (seen tail : List β)
    (valid : (seen ++ tail).length < NativeArray.limit) (fuel : Nat) (enough : tail.length < fuel) :
    run counter (seen ++ tail) step fuel (counter.encode seen.length) state =
      some (Term.fold step state tail).execute := by
  rw [run, suffixAt counter _ _ seen tail valid _ enough, Term.reduceFrom_ignore,
    Term.reduce_eq_fold]

theorem equivalent (step : α → β → Term α) (state : α) (xs : List β)
    (valid : xs.length < NativeArray.limit) :
    run number xs step (xs.length + 1) (number.encode 0) state = some (Term.fold step state xs).execute :=
  suffix number step state [] xs valid _ (Nat.lt_succ_self _)

def startAt (xs : List β) (step : α → β → Nat → Term α) (seed : Term α) :=
  match seed.execute with
  | .error f => some (Except.error f)
  | .ok state => runAt number xs step (xs.length + 1) (number.encode 0) state

theorem start_positions (xs : List β) (step : α → β → Nat → Term α) (seed : Term α)
    (valid : xs.length < NativeArray.limit) :
    startAt xs step seed =
      some (Term.bind seed (fun s => Term.reduceIndexed step s xs)).execute := by
  rw [startAt, Term.execute_bind]
  cases seed.execute with
  | error => rfl
  | ok state => exact suffixAt number step state [] xs valid _ (Nat.lt_succ_self _)

def finishAt {γ : Type} (xs : List β) (step : α → β → Nat → Term α)
    (seed : Term α) (post : α → Term γ) : Option (Except Fault γ) :=
  (startAt xs step seed).map (fun r => r.bind (fun s => (post s).execute))

theorem finish_positions {γ : Type} (xs : List β) (step : α → β → Nat → Term α)
    (seed : Term α) (post : α → Term γ) (valid : xs.length < NativeArray.limit) :
    finishAt xs step seed post = some
      (Term.bind (Term.bind seed (fun s => Term.reduceIndexed step s xs)) post).execute := by
  rw [finishAt, Term.execute_bind, start_positions xs step seed valid]
  rfl

-- The initializer is evaluated once, even on the empty array.
def start (xs : List β) (step : α → β → Term α) (seed : Term α) :=
  startAt xs (fun s x _ => step s x) seed

theorem start_fold (xs : List β) (step : α → β → Term α) (seed : Term α)
    (valid : xs.length < NativeArray.limit) :
    start xs step seed = some (Term.bind seed (fun s => Term.fold step s xs)).execute := by
  rw [start, start_positions xs _ seed valid, Term.execute_bind, Term.execute_bind]
  simp only [Term.reduceIndexed, Term.reduceFrom_ignore, Term.reduce_eq_fold]

def finish {γ : Type} (xs : List β) (step : α → β → Term α)
    (seed : Term α) (post : α → Term γ) : Option (Except Fault γ) :=
  (start xs step seed).map (fun r => r.bind (fun s => (post s).execute))

theorem finish_fold {γ : Type} (xs : List β) (step : α → β → Term α)
    (seed : Term α) (post : α → Term γ) (valid : xs.length < NativeArray.limit) :
    finish xs step seed post = some
      (Term.bind (Term.bind seed (fun s => Term.fold step s xs)) post).execute := by
  rw [finish, Term.execute_bind, start_fold xs step seed valid]
  rfl

end IndexLoop
