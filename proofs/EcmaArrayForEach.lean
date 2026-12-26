import EcmaArraySparseOrder
import EcmaArraySparseFile

/- A forEach callback contains strictly increasing literal index tests.
   The guarded edits may change future visits. The initial length is not
   recomputed. Compile the traversal to a finite sequence of guarded
   actions, proving equality of final state and error, not of call logs.
   This avoids iterating over billions of uninteresting array positions
   in the proof. Callback bodies have no other effects. -/
namespace ECMA.Arrays.Sparse.ForEach
open Primitive Iteration

structure Event where
  index : Literal
  edits : List Edit
  deriving DecidableEq

def sorted (start : Nat) : List Event → Bool
  | [] => true
  | e :: rest => decide (start ≤ e.index.val) && sorted (e.index.val + 1) rest

def dispatch (x : JSNumber) : List Event → List Edit
  | [] => []
  | e :: rest =>
    if x.eq (.fromBig e.index.val) then e.edits else dispatch x rest

def select (i : Nat) : List Event → List Edit
  | [] => []
  | e :: rest => if i = e.index.val then e.edits else select i rest

def callback (events : List Event) (v : Int) : Callback Unit := fun s _ x =>
  let out := Sparse.execute v s.array (dispatch x events)
  ⟨⟨out.state, ()⟩, match out.error with
    | none => .ok .undef
    | some error => .error error⟩

def finish (segment : Segment Unit) : Completion :=
  ⟨segment.state.array, match segment.result with
    | .ok _ => none
    | .error e => some e⟩

def actual (v : Int) (s : State) (events : List Event) : Completion :=
  finish (traverse .forEach (callback events v) ⟨s, ()⟩)

def step (v : Int) (s : State) (i : Nat) (edits : List Edit) : Completion :=
  if s.has (.nat i) then Sparse.execute v s edits else done s

def linear (v : Int) (s : State) (events : List Event) : List Nat → Completion
  | [] => done s
  | i :: rest => (step v s i (select i events)).bind (fun t => linear v t events rest)

def compact (bound : Nat) (v : Int) (s : State) : List Event → Completion
  | [] => done s
  | e :: rest =>
    if e.index.val < bound then
      (step v s e.index.val e.edits).bind (fun t => compact bound v t rest)
    else done s

theorem dispatch_exact (events : List Event) (i : Nat) (bound : i ≤ maxLength) :
    dispatch (.fromBig i) events = select i events := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    have exact : (JSNumber.fromBig i).eq (.fromBig e.index.val) = true ↔ i = e.index.val := by
      rw [numeric_eq _ _ (literal_bound e.index), Key.of_natural i
        (by unfold maxLength at bound; omega), Key.nat.injEq]
    simp only [dispatch, select, ih, exact]

theorem linear_walk (events : List Event) (v : Int) (s : State) (plan : List Nat)
    (bound : ∀ i ∈ plan, i ≤ maxLength) :
    finish (walk .forEach (callback events v) ⟨s, ()⟩ (blank 0) plan) =
      linear v s events plan := by
  induction plan generalizing s with
  | nil => rfl
  | cons i rest ih =>
    have later := fun t => ih t (fun j h => bound j (List.mem_cons_of_mem _ h))
    rw [walk, linear, step]
    cases has : s.has (.nat i) with
    | false =>
      simp only [Method.skipHoles, Bool.not_false, Bool.and_true, ite_true,
        Bool.false_eq_true, ite_false]
      exact later s
    | true =>
      simp only [Method.skipHoles, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ite_false, ite_true, callback, dispatch_exact _ _ (bound i List.mem_cons_self)]
      cases Sparse.execute v s (select i events) with
      | mk u error =>
        cases error with
        | none => exact later u
        | some => rfl

theorem sorted_cons (e : Event) (rest : List Event) (n : Nat) :
    sorted n (e :: rest) = true ↔ n ≤ e.index.val ∧ sorted (e.index.val + 1) rest = true := by
  simp [sorted]

theorem select_before (events : List Event) {i first : Nat} (before : i < first)
    (ordered : sorted first events = true) : select i events = [] := by
  induction events generalizing first with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨ge, later⟩ := (sorted_cons ..).mp ordered
    rw [select, ite_eq_right (by omega)]
    exact ih (by omega) later

theorem empty_step (v : Int) (s : State) (i : Nat) : step v s i [] = done s := by
  rw [step]
  split <;> rfl

theorem compact_linear (events pending : List Event) (v : Int) (s : State) (start count : Nat)
    (ordered : sorted start pending = true)
    (same : ∀ i, start ≤ i → select i events = select i pending) :
    linear v s events (List.range' start count) = compact (start + count) v s pending := by
  induction count generalizing start pending s with
  | zero =>
    cases pending with
    | nil => rfl
    | cons e rest =>
      obtain ⟨ge, later⟩ := (sorted_cons ..).mp ordered
      rw [compact, Nat.add_zero, ite_eq_right (Nat.not_lt_of_ge ge)]
      rfl
  | succ count ih =>
    rw [List.range'_succ, linear, same start (Nat.le_refl _)]
    have endEq : start + count.succ = start + 1 + count := by omega
    cases pending with
    | nil =>
      rw [select, empty_step]
      exact ih [] s _ rfl (fun i h => same i (by omega))
    | cons e rest =>
      obtain ⟨ge, later⟩ := (sorted_cons ..).mp ordered
      by_cases now : start = e.index.val
      · subst start
        rw [select, ite_eq_left rfl, compact, ite_eq_left (by omega), endEq]
        apply congrArg (Completion.bind _)
        funext t
        apply ih rest t _ later
        intro i h
        rw [same i (by omega), select, ite_eq_right (by omega)]
      · rw [select, ite_eq_right now, endEq]
        rw [select_before rest (by omega) later, empty_step]
        have next : sorted (start + 1) (e :: rest) = true :=
          (sorted_cons ..).mpr ⟨by omega, later⟩
        exact ih (e :: rest) s _ next (fun i h => same i (by omega))

theorem compact_iff (v : Int) (s : State) (events : List Event)
    (valid : Valid s) (ordered : sorted 0 events = true) :
    actual v s events = compact s.length v s events := by
  change finish (walk .forEach (callback events v) ⟨s, ()⟩ (blank 0)
    (List.range' 0 s.length)) = _
  rw [linear_walk, compact_linear events events v s 0 _ ordered (fun _ _ => rfl), Nat.zero_add]
  intro i member
  have inside : i < s.length := by simpa [List.mem_range'] using member
  exact Nat.le_trans (Nat.le_of_lt inside) valid.length

end ECMA.Arrays.Sparse.ForEach
