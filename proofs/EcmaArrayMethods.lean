import EcmaArray
import IndexedTransform

/- ECMA-262 (2025) §§23.1.3.8, 23.1.3.21, 23.1.3.24. This extension
   models dense arrays with unchanged elements, ordinary data properties
   and default species. The callback may change external state and throw.
   It receives the original array, value and exact JS Number position.
   The receiver, callable and optional thisArg are already evaluated.
   Closures may capture the thisArg, or lexical this for arrow functions.
   Output arrays stay private until successful completion. -/
namespace ECMA.Arrays.Methods
open Primitive

structure Argument (α : Type) where
  item : α
  index : JSNumber
  source : List α

structure Reply (σ ε α : Type) where
  state : σ
  result : Except ε α

structure Trace (σ ε α : Type) extends Reply σ ε α where
  calls : List Nat

variable {σ ε α β γ : Type}

def Trace.record (i : Nat) (out : Trace σ ε α) : Trace σ ε α :=
  { out with calls := i :: out.calls }

def Trace.map (f : α → β) (out : Trace σ ε α) : Trace σ ε β :=
  ⟨⟨out.state, out.result.map f⟩, out.calls⟩

abbrev Callback (σ ε α β : Type) := σ → Argument α → Reply σ ε β
abbrev Reducer (σ ε α β : Type) := σ → β → Argument α → Reply σ ε β

def call (xs : List α) (i : Nat) (x : α) : Argument α :=
  ⟨x, .fromBig i, xs⟩

def walk (step : Reducer σ ε α β) (source : List α) (s : σ) (acc : β)
    (i : Nat) : List α → Trace σ ε β
  | [] => ⟨⟨s, .ok acc⟩, []⟩
  | x :: rest =>
    match step s acc (call source i x) with
    | ⟨t, .error e⟩ => ⟨⟨t, .error e⟩, [i]⟩
    | ⟨t, .ok next⟩ => (walk step source t next (i + 1) rest).record i

-- Independent indexed rules look up each original own property. An
-- abrupt call commits the state it produced without touching the tail.
inductive Visits (step : Reducer σ ε α β) (xs : List α) :
    σ → β → Nat → Trace σ ε β → Prop
  | finished {s a i} (endOfInput : xs[i]? = none) :
      Visits step xs s a i ⟨⟨s, .ok a⟩, []⟩
  | abrupt {s t a i x e} (read : xs[i]? = some x)
      (thrown : step s a (call xs i x) = ⟨t, .error e⟩) :
      Visits step xs s a i ⟨⟨t, .error e⟩, [i]⟩
  | advance {s t a b i x out} (read : xs[i]? = some x)
      (returned : step s a (call xs i x) = ⟨t, .ok b⟩)
      (next : Visits step xs t b (i + 1) out) :
      Visits step xs s a i (out.record i)

def reduce (step : Reducer σ ε α β) (s : σ) (initial : β) (xs : List α) :=
  walk step xs s initial 0 xs

-- With no seed, the first element becomes the accumulator without an
-- invocation. An empty dense array fails before any callback.
def reduceUnseeded (step : Reducer σ Error α α) (s : σ) :
    List α → Trace σ Error α
  | [] => ⟨⟨s, .error .typeError⟩, []⟩
  | x :: rest => walk step (x :: rest) s x 1 rest

def collect (cb : Callback σ ε α β) (push : α → β → List γ → List γ) :
    Reducer σ ε α (List γ) := fun s acc arg =>
  let r := cb s arg
  ⟨r.state, r.result.map (fun y => push arg.item y acc)⟩

def map (cb : Callback σ ε α β) (s : σ) (xs : List α) : Trace σ ε (List β) :=
  (reduce (collect cb (fun _ => List.cons)) s [] xs).map List.reverse

def filter (cb : Callback σ ε α Value) (s : σ) (xs : List α) : Trace σ ε (List α) :=
  (reduce (collect cb (fun x v acc => if truthy v then x :: acc else acc)) s [] xs).map List.reverse

variable {step : Reducer σ ε α β} {xs : List α} {i : Nat} {a : β} {s : σ}
  {out other : Trace σ ε β}

theorem exact_index (limit : xs.length < NativeArray.limit) {x : α} (read : xs[i]? = some x) :
    (call xs i x).index.Valid ∧ (call xs i x).index.index? = some i ∧
      (call xs i x).index.toBig? = some (Int.ofNat i) := by
  have small := (List.getElem?_eq_some_iff.mp read).choose
  have room : i < 2 ^ 53 := by unfold NativeArray.limit at limit; omega
  exact ⟨JSNumber.valid_fromBig _, JSNumber.length_index i (Nat.le_of_lt room), JSNumber.length_conversion i room⟩

theorem Visits.unique (one : Visits step xs s a i out) (two : Visits step xs s a i other) :
    out = other := by
  induction one generalizing other with
  | finished => cases two <;> grind
  | abrupt => cases two <;> grind
  | advance found ok _ ih =>
    cases two with
    | finished | abrupt => grind
    | advance same good tail =>
      obtain rfl := Option.some.inj (found.symm.trans same)
      cases ok.symm.trans good
      exact congrArg (Trace.record _) (ih tail)

theorem visits_suffix (step : Reducer σ ε α β) (xs : List α) (s : σ) (a : β) (i : Nat)
    (rest : List α) (suffix : xs.drop i = rest) : Visits step xs s a i (walk step xs s a i rest) := by
  induction rest generalizing s a i with
  | nil =>
    apply Visits.finished
    simp [← List.head?_drop, suffix]
  | cons x rest ih =>
    have found : xs[i]? = some x := by simp [← List.head?_drop, suffix]
    have tail : xs.drop (i + 1) = rest := by rw [← List.drop_drop, suffix]; rfl
    rw [walk]
    cases answer : step s a (call xs i x) with
    | mk t result =>
      cases result with
      | error e => exact .abrupt found answer
      | ok b => exact .advance found answer (ih t b _ tail)

theorem visits_iff : Visits step xs s a i out ↔ out = walk step xs s a i (xs.drop i) := by
  constructor
  · exact fun ran => ran.unique (visits_suffix _ _ _ _ _ _ rfl)
  · rintro rfl
    exact visits_suffix _ _ _ _ _ _ rfl

theorem reduce_visits (step : Reducer σ ε α β) (s : σ) (a : β) (xs : List α) :
    Visits step xs s a 0 (reduce step s a xs) := visits_suffix _ _ _ _ _ _ rfl

theorem unseeded_visits (step : Reducer σ Error α α) (s : σ) (x : α) (xs : List α) :
    Visits step (x :: xs) s x 1 (reduceUnseeded step s (x :: xs)) :=
  visits_suffix _ _ _ _ _ _ rfl

def Trace.ordered (i length : Nat) (out : Trace σ ε β) : Prop :=
  ∃ n, n ≤ length ∧ out.calls = List.range' i n ∧
    match out.result with
    | .ok _ => n = length
    | .error _ => 0 < n

theorem Trace.ordered_map {length : Nat} (g : β → γ) (ok : out.ordered i length) :
    (out.map g).ordered i length := by
  obtain ⟨n, bound, order, status⟩ := ok
  refine ⟨n, bound, order, ?_⟩
  unfold Trace.map
  cases h : out.result <;> rw [h] at status <;> exact status

theorem walk_ordered (step : Reducer σ ε α β) (xs : List α) (s : σ) (a : β)
    (i : Nat) (rest : List α) : (walk step xs s a i rest).ordered i rest.length := by
  induction rest generalizing s a i with
  | nil => exact ⟨0, Nat.le_refl 0, rfl, rfl⟩
  | cons x rest ih =>
    rw [walk]
    cases step s a (call xs i x) with
    | mk t answer =>
      cases answer with
      | error e => exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), rfl, Nat.zero_lt_succ 0⟩
      | ok b =>
        obtain ⟨n, bound, order, status⟩ := ih t b (i + 1)
        refine ⟨n + 1, Nat.succ_le_succ bound, congrArg (List.cons i) order, ?_⟩
        change match (walk step xs t b (i + 1) rest).result with
          | .ok _ => n + 1 = rest.length + 1
          | .error _ => 0 < n + 1
        cases h : (walk step xs t b (i + 1) rest).result <;> rw [h] at status <;> simp_all

theorem map_ordered (cb : Callback σ ε α β) (s : σ) (xs : List α) :
    (map cb s xs).ordered 0 xs.length :=
  Trace.ordered_map List.reverse (walk_ordered _ _ _ _ _ _)

theorem filter_ordered (cb : Callback σ ε α Value) (s : σ) (xs : List α) :
    (filter cb s xs).ordered 0 xs.length :=
  Trace.ordered_map List.reverse (walk_ordered _ _ _ _ _ _)

theorem reduce_ordered (step : Reducer σ ε α β) (s : σ) (a : β) (xs : List α) :
    (reduce step s a xs).ordered 0 xs.length := walk_ordered _ _ _ _ _ _

def Trace.thenDo (first : Trace σ ε β) (later : σ → β → Trace σ ε β) : Trace σ ε β :=
  match first.result with
  | .error _ => first
  | .ok value =>
    let tail := later first.state value
    { tail with calls := first.calls ++ tail.calls }

private theorem record_then (i : Nat) (out : Trace σ ε β) (k : σ → β → Trace σ ε β) :
    (out.record i).thenDo k = (out.thenDo k).record i := by
  cases out with
  | mk reply calls =>
    cases reply with
    | mk state answer => cases answer <;> rfl

theorem walk_append (step : Reducer σ ε α β) (source : List α) (s : σ) (a : β)
    (i : Nat) (front rest : List α) :
    walk step source s a i (front ++ rest) =
      (walk step source s a i front).thenDo
        (fun t b => walk step source t b (i + front.length) rest) := by
  induction front generalizing s a i with
  | nil => rfl
  | cons x front ih =>
    rw [List.cons_append, walk, walk]
    cases step s a (call source i x) with
    | mk t answer =>
      cases answer with
      | error => rfl
      | ok =>
        simp only [record_then, ih, List.length_cons,
          show i + 1 + front.length = i + (front.length + 1) by omega]

-- Observe the callback's final state, the throwing position included,
-- and the absence of any further invocation.
theorem failure_at {front rest : List α} {t u : σ} {b : β} {x : α}
    {calls : List Nat} {e : ε}
    (prior : walk step xs s a i front = ⟨⟨t, .ok b⟩, calls⟩)
    (fault : step t b (call xs (i + front.length) x) = ⟨u, .error e⟩) :
    walk step xs s a i (front ++ x :: rest) =
      ⟨⟨u, .error e⟩, calls ++ [i + front.length]⟩ := by
  rw [walk_append, prior]
  simp only [Trace.thenDo, walk, fault]

end ECMA.Arrays.Methods
