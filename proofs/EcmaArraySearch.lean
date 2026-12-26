import EcmaArrayMethods

/- ECMA-262 (2025) §§23.1.3.6, 23.1.3.9–12, 23.1.3.29. The source
   is a dense ordinary array, unchanged during traversal. In this case
   every HasProperty succeeds and Get reads the original own property.
   Callability, receiver and thisArg resolution precede the operation.
   The closure can mutate external state, throw or return any primitive.
   Descending searches retain the original index and array argument. -/
namespace ECMA.Arrays.Methods
open Primitive

variable {σ ε α : Type}

abbrev Predicate (σ ε α : Type) := Callback σ ε α Value
abbrev Hit (α : Type) := Option (α × Nat)

def schedule (last : Bool) (xs : List α) : List (α × Nat) :=
  if last then xs.zipIdx.reverse else xs.zipIdx

def indices (last : Bool) (size : Nat) : List Nat :=
  if last then (List.range' 0 size).reverse else List.range' 0 size

theorem positions (last : Bool) (xs : List α) :
    (schedule last xs).map Prod.snd = indices last xs.length := by
  cases last <;> simp [schedule, indices, List.map_reverse, List.zipIdx_map_snd]

theorem scheduled {last : Bool} {xs : List α} {x : α} {i : Nat} :
    (x, i) ∈ schedule last xs ↔ xs[i]? = some x := by
  cases last <;> simp only [schedule, Bool.false_eq_true, ite_false, ite_true,
    List.mem_reverse, List.mem_zipIdx_iff_getElem?]

def scan (stop : Bool) (p : Predicate σ ε α) (xs : List α) (s : σ) :
    List (α × Nat) → Trace σ ε (Hit α)
  | [] => ⟨⟨s, .ok none⟩, []⟩
  | (x, i) :: rest =>
    match p s (call xs i x) with
    | ⟨t, .error e⟩ => ⟨⟨t, .error e⟩, [i]⟩
    | ⟨t, .ok v⟩ =>
      if truthy v = stop then ⟨⟨t, .ok (some (x, i))⟩, [i]⟩
      else (scan stop p xs t rest).record i

-- An independent indexed rule for each exit. Only the continuing case
-- has a premise about a later callback.
inductive Scans (stop : Bool) (p : Predicate σ ε α) (xs : List α) :
    σ → List Nat → Trace σ ε (Hit α) → Prop
  | exhausted {s} : Scans stop p xs s [] ⟨⟨s, .ok none⟩, []⟩
  | abrupt {s t i x e rest} (read : xs[i]? = some x)
      (thrown : p s (call xs i x) = ⟨t, .error e⟩) :
      Scans stop p xs s (i :: rest) ⟨⟨t, .error e⟩, [i]⟩
  | matched {s t i x v rest} (read : xs[i]? = some x)
      (returned : p s (call xs i x) = ⟨t, .ok v⟩) (finish : truthy v = stop) :
      Scans stop p xs s (i :: rest) ⟨⟨t, .ok (some (x, i))⟩, [i]⟩
  | advance {s t i x v rest out} (read : xs[i]? = some x)
      (returned : p s (call xs i x) = ⟨t, .ok v⟩) (skip : truthy v ≠ stop)
      (next : Scans stop p xs t rest out) :
      Scans stop p xs s (i :: rest) (out.record i)

def every (p : Predicate σ ε α) (s : σ) (xs : List α) : Trace σ ε Bool :=
  (scan false p xs s xs.zipIdx).map Option.isNone

def someIn (p : Predicate σ ε α) (s : σ) (xs : List α) : Trace σ ε Bool :=
  (scan true p xs s xs.zipIdx).map Option.isSome

def findViaPredicate (last : Bool) (p : Predicate σ ε α) (s : σ) (xs : List α) :=
  scan true p xs s (schedule last xs)

-- None is the no-match sentinel. If α itself includes undefined, a hit
-- containing undefined remains distinguishable by its index only.
def find (last : Bool) (p : Predicate σ ε α) (s : σ) (xs : List α) : Trace σ ε (Option α) :=
  (findViaPredicate last p s xs).map (Option.map Prod.fst)

def findIndex (last : Bool) (p : Predicate σ ε α) (s : σ) (xs : List α) : Trace σ ε JSNumber :=
  (findViaPredicate last p s xs).map fun hit => Locate.indexNumber (hit.map Prod.snd)

variable {stop : Bool} {p : Predicate σ ε α} {xs : List α} {s : σ} {plan : List Nat}
  {out other : Trace σ ε (Hit α)}

theorem Scans.unique (one : Scans stop p xs s plan out) (two : Scans stop p xs s plan other) :
    out = other := by
  induction one generalizing other with
  | exhausted => cases two; rfl
  | abrupt | matched => cases two <;> grind
  | advance read ok _ _ ih =>
    cases two with
    | abrupt | matched => grind
    | advance same good _ tail =>
      obtain rfl := Option.some.inj (read.symm.trans same)
      cases ok.symm.trans good
      exact congrArg (Trace.record _) (ih tail)

theorem scans_suffix (stop : Bool) (p : Predicate σ ε α) (xs : List α) (s : σ)
    (rest : List (α × Nat)) (original : ∀ x i, (x, i) ∈ rest → xs[i]? = some x) :
    Scans stop p xs s (rest.map Prod.snd) (scan stop p xs s rest) := by
  induction rest generalizing s with
  | nil => exact .exhausted
  | cons head rest ih =>
    obtain ⟨x, i⟩ := head
    have read := original x i List.mem_cons_self
    rw [scan]
    cases called : p s (call xs i x) with
    | mk t result =>
      cases result with
      | error => exact .abrupt read called
      | ok v =>
        simp only
        split
        · exact .matched read called (by assumption)
        · exact .advance read called (by assumption)
            (ih t fun y j mem => original y j (List.mem_cons_of_mem _ mem))

theorem scans (stop last : Bool) (p : Predicate σ ε α) (xs : List α) (s : σ) :
    Scans stop p xs s (indices last xs.length) (scan stop p xs s (schedule last xs)) := by
  rw [← positions last xs]
  exact scans_suffix _ _ _ _ _ fun _ _ => scheduled.mp

theorem scans_iff {last : Bool} :
    Scans stop p xs s (indices last xs.length) out ↔
      out = scan stop p xs s (schedule last xs) := by
  constructor
  · intro ran
    exact ran.unique (scans ..)
  · rintro rfl
    exact scans ..

theorem Scans.ordered (ran : Scans stop p xs s plan out) :
    out.calls <+: plan ∧
    match out.result with
    | .ok none => out.calls = plan
    | .ok (some (x, i)) => out.calls.getLast? = some i ∧ xs[i]? = some x
    | .error _ => out.calls ≠ [] := by
  induction ran with
  | exhausted => exact ⟨List.prefix_refl _, rfl⟩
  | abrupt read thrown => exact ⟨⟨_, rfl⟩, by simp⟩
  | matched read returned finish => exact ⟨⟨_, rfl⟩, rfl, read⟩
  | @advance s t i x v rest out read ok skip next ih =>
    obtain ⟨⟨later, order⟩, exits⟩ := ih
    refine ⟨⟨later, congrArg (List.cons i) order⟩, ?_⟩
    cases h : out.result with
    | error => simp [Trace.record, h]
    | ok hit =>
      rw [h] at exits
      cases hit with
      | none => simpa [Trace.record, h] using congrArg (List.cons i) exits
      | some pair =>
        obtain ⟨y, j⟩ := pair
        simp only at exits
        have nonempty : out.calls ≠ [] := by
          intro empty
          rw [empty] at exits
          cases exits.1
        simpa [Trace.record, h, List.getLast?_cons_of_ne_nil nonempty] using exits

-- Appending work after a decisive call cannot change the result, state
-- or trace. An inconclusive prefix passes its final state to the tail.
def Trace.continueSearch (first : Trace σ ε (Hit α))
    (later : σ → Trace σ ε (Hit α)) : Trace σ ε (Hit α) :=
  match first.result with
  | .ok none =>
    let tail := later first.state
    { tail with calls := first.calls ++ tail.calls }
  | _ => first

private theorem record_continue (i : Nat) (out : Trace σ ε (Hit α))
    (later : σ → Trace σ ε (Hit α)) :
    (out.record i).continueSearch later = (out.continueSearch later).record i := by
  cases out with
  | mk reply calls =>
    cases reply with
    | mk s result =>
      cases result with
      | error => rfl
      | ok hit => cases hit <;> rfl

theorem scan_append (stop : Bool) (p : Predicate σ ε α) (xs : List α)
    (s : σ) (front rest : List (α × Nat)) :
    scan stop p xs s (front ++ rest) =
      (scan stop p xs s front).continueSearch (fun t => scan stop p xs t rest) := by
  induction front generalizing s with
  | nil => rfl
  | cons head front ih =>
    obtain ⟨x, i⟩ := head
    rw [List.cons_append, scan, scan]
    cases p s (call xs i x) with
    | mk t answer =>
      cases answer with
      | error => rfl
      | ok v =>
        simp only
        split
        · rfl
        · rw [ih, record_continue]

variable {front rest : List (α × Nat)} {t u : σ} {x : α} {i : Nat} {v : Value} {e : ε}
  {calls : List Nat}

theorem short_circuit (prior : scan stop p xs s front = ⟨⟨t, .ok none⟩, calls⟩)
    (ok : p t (call xs i x) = ⟨u, .ok v⟩) (halt : truthy v = stop) :
    scan stop p xs s (front ++ (x, i) :: rest) =
      ⟨⟨u, .ok (some (x, i))⟩, calls ++ [i]⟩ := by
  rw [scan_append, prior]
  simp only [Trace.continueSearch, scan, ok, halt, ite_true]

theorem search_failure (prior : scan stop p xs s front = ⟨⟨t, .ok none⟩, calls⟩)
    (fault : p t (call xs i x) = ⟨u, .error e⟩) :
    scan stop p xs s (front ++ (x, i) :: rest) =
      ⟨⟨u, .error e⟩, calls ++ [i]⟩ := by
  rw [scan_append, prior]
  simp only [Trace.continueSearch, scan, fault]

theorem search_exact {last : Bool}
    (valid : xs.length < NativeArray.limit)
    (found : (findViaPredicate last p s xs).result = .ok (some (x, i))) :
    xs[i]? = some x ∧ (findViaPredicate last p s xs).calls.getLast? = some i ∧
      (find last p s xs).result = .ok (some x) ∧
      (findIndex last p s xs).result = .ok (JSNumber.fromBig i) ∧
      (JSNumber.fromBig i).toBig? = some (Int.ofNat i) := by
  have order := (scans true last p xs s).ordered.2
  unfold findViaPredicate at found
  rw [found] at order
  simp only at order
  refine ⟨order.2, order.1, ?_, ?_, (exact_index valid order.2).2.2⟩
  · simp [find, findViaPredicate, Trace.map, found, Except.map]
  · simp [findIndex, findViaPredicate, Trace.map, found, Except.map, Locate.indexNumber]

theorem search_miss {last : Bool}
    (missing : (findViaPredicate last p s xs).result = .ok none) :
    (findViaPredicate last p s xs).calls = indices last xs.length ∧
      (find last p s xs).result = .ok none ∧
      (findIndex last p s xs).result = .ok (JSNumber.ord (-0x3ff0000000000000)) := by
  have order := (scans true last p xs s).ordered.2
  unfold findViaPredicate at missing
  rw [missing] at order
  refine ⟨order, ?_, ?_⟩
  · simp [find, findViaPredicate, Trace.map, missing, Except.map]
  · simp [findIndex, findViaPredicate, Trace.map, missing, Except.map, Locate.indexNumber]

end ECMA.Arrays.Methods
