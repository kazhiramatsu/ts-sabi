import ObjectFactory

/- Histories run left to right. At each call the next free allocation
   region is determined by the number of completed calls. The client may
   retain and compare any earlier result, but cannot replace prototypes,
   alter methods or write to the region reserved for future calls. -/
namespace ECMA.Objects.Factory

def Program.runFrom (p : Program) (i : Nat) : List Int → Action (List Ref)
  | [] => ret []
  | x :: xs => do
    let r ← p.invoke i x
    let rest ← p.runFrom (i+1) xs
    ret (r :: rest)

def Program.run (p : Program) (xs : List Int) : Action (List Ref) :=
  fun s => p.runFrom 0 xs (p.start s)

def Program.final (p : Program) (s : Heap) (i : Nat) : List Int → Heap
  | [] => s
  | x :: xs => p.final (p.step s i x) (i+1) xs

def Program.trace (p : Program) (i : Nat) : List Int → List Event
  | [] => []
  | x :: xs => p.events i x ++ p.trace (i+1) xs

def outputs (i : Nat) : List Int → List Ref
  | [] => []
  | _ :: xs => obj i :: outputs (i+1) xs

def Program.outcome (p : Program) (s : Heap) (xs : List Int) : Finish (List Ref) :=
  ⟨p.final (p.start s) 0 xs, .ok (outputs 0 xs), p.trace 0 xs⟩

theorem Program.ran (p : Program) (s : Heap) (i : Nat) (xs : List Int) :
    p.runFrom i xs s = some ⟨p.final s i xs, .ok (outputs i xs), p.trace i xs⟩ := by
  induction xs generalizing s i with
  | nil => rfl
  | cons x xs ih =>
    simp only [runFrom, final, trace, outputs]
    apply bind_ok (p.executed s i x)
    have rest := ih (p.step s i x) (i+1)
    simpa only [List.append_nil] using
      (bind_ok (next := fun rs => ret (obj i :: rs)) (ys := [])
        (r := .ok (obj i :: outputs (i + 1) xs)) (u := p.final (p.step s i x) (i+1) xs) rest rfl)

theorem Program.executed_all (p : Program) (s : Heap) (xs : List Int) :
    p.run xs s = some (p.outcome s xs) := p.ran (p.start s) 0 xs

variable {s : Heap} {p : Program} {i j : Nat} {x y : Int}

theorem Valid.after (ok : Valid p s) (i : Nat) (xs : List Int) :
    Valid p (p.final s i xs) := by
  induction xs generalizing s i with
  | nil => exact ok
  | cons x xs ih => exact ih (ok.step i x).1 (i + 1)

theorem Live.survives (live : Live p s j y) (older : j < i) (xs : List Int) :
    Live p (p.final s i xs) j y := by
  induction xs generalizing s i with
  | nil => exact live
  | cons x xs ih => exact ih (live.preserve older x) (Nat.lt_succ_of_lt older)

theorem Valid.live (ok : Valid p s) (i : Nat) (xs : List Int) {k : Nat}
    (found : xs[k]? = some x) : Live p (p.final s i xs) (i + k) x := by
  induction xs generalizing s i k with
  | nil => simp at found
  | cons y xs ih =>
    obtain ⟨next, fresh⟩ := ok.step i y
    cases k with
    | zero =>
      simp at found
      subst x
      exact fresh.survives (Nat.lt_succ_self i) xs
    | succ k =>
      rw [List.getElem?_cons_succ] at found
      rw [show i + (k + 1) = i + 1 + k by omega]
      exact ih next _ found

theorem outputs_at (i : Nat) (xs : List Int) {k : Nat} (found : xs[k]? = some x) :
    (outputs i xs)[k]? = some (obj (i + k)) := by
  induction xs generalizing i k with
  | nil => simp at found
  | cons y xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.getElem?_cons_succ] at found
      rw [outputs, List.getElem?_cons_succ, show i + (k + 1) = i + 1 + k by omega]
      exact ih _ found

theorem Program.retained (p : Program) (ok : Locals.Realm s) (xs : List Int)
    (found : xs[i]? = some x) :
    (outputs 0 xs)[i]? = some (obj i) ∧ Live p (p.outcome s xs).heap i x := by
  simpa only [Nat.zero_add, outcome] using And.intro (outputs_at 0 xs found)
    ((p.valid_start ok).live 0 xs found)

theorem Program.distinct (p : Program) (xs : List Int) (a : xs[i]? = some x)
    (b : xs[j]? = some y) (diff : i ≠ j) :
    (outputs 0 xs)[i]? ≠ (outputs 0 xs)[j]? ∧
    (p.owner i = p.owner j ↔ p.form = .shared) := by
  have id := p.same_owner diff
  refine ⟨?_, by simpa [Program.shared] using id⟩
  rw [outputs_at 0 xs a, outputs_at 0 xs b]
  simp [obj]
  omega

-- A fresh receiver may be compared with any retained receiver in
-- either direction. The old value also remains readable.
theorem Program.compare (p : Program) (ok : Locals.Realm s) (xs : List Int)
    (a : xs[i]? = some x) (b : xs[j]? = some y) (diff : i ≠ j) (test : Test) :
    let t := (p.outcome s xs).heap
    readValue i t = some ⟨t, .ok (.big (p.value x)), [.call (getter (p.owner i)) (.ref (obj i)) []]⟩ ∧
    test.probe i j t = some ⟨t, .ok (.bool p.shared),
      [.call (test.fn (p.owner i)) (.ref (obj i)) [.ref (obj j)]]⟩ := by
  have left := (p.retained ok xs a).2
  have right := (p.retained ok xs b).2
  exact ⟨left.value, by simpa only [p.same_owner diff] using left.probe right test⟩

structure Observation where
  input : Int
  value : Int
  earlier : Bool
  same : Bool
  owns : Bool
  reverseSame : Bool
  reverseOwns : Bool
  deriving DecidableEq, Repr

def Program.observe (p : Program) (x : Int) (earlier : Bool) : Observation :=
  let shared := earlier && p.shared
  ⟨x, p.value x, earlier, shared, shared, shared, shared⟩

-- Evaluate all pure probes against the retained heap. Live.value and
-- Live.probe certify each probe leaves it unchanged. If there is no
-- earlier receiver the final four bits are absent, encoded as false.
private def probe (s : Heap) (i j : Nat) (test : Test) : Option Bool := do
  let .ok (.prim (.bool b)) := (← test.probe i j s).result | none
  return b

def extract (s : Heap) (x : Int) (i : Nat) (earlier : Option Nat) : Option Observation := do
  let .ok (.prim (.big n)) := (← readValue i s).result | none
  let .true ← probe s i i .same | none
  let .true ← probe s i i .owns | none
  match earlier with
  | none => return ⟨x, n, false, false, false, false, false⟩
  | some j => return ⟨x, n, true, ← probe s i j .same, ← probe s i j .owns,
      ← probe s j i .same, ← probe s j i .owns⟩

private theorem probed (a : Live p s i x) (b : Live p s j y) (test : Test) :
    probe s i j test = some (decide (p.owner i = p.owner j)) := by
  simp [probe, a.probe b, Val.bool]

theorem Live.alone (live : Live p s i x) :
    extract s x i none = some (p.observe x false) := by
  simp [extract, live.value, probed live live, Val.big, Program.observe]

theorem Live.earlier (live : Live p s i x) (old : Live p s j y) (before : j < i) :
    extract s x i (some j) = some (p.observe x true) := by
  simp [extract, live.value, probed live live, probed live old, probed old live,
    p.same_owner (Nat.ne_of_lt before), p.same_owner (Nat.ne_of_gt before),
    Val.big, Program.observe]

def Prior (i : Nat) : Option Nat → Prop
  | none => True
  | some j => j < i

theorem Program.observed (p : Program) (ok : Locals.Realm s) (xs : List Int)
    (found : xs[i]? = some x) {earlier : Option Nat} (allowed : Prior i earlier) :
    extract (p.outcome s xs).heap x i earlier = some (p.observe x earlier.isSome) := by
  have live := (p.retained ok xs found).2
  cases earlier with
  | none => exact live.alone
  | some j =>
    have before : j < i := allowed
    have bound : j < xs.length := Nat.lt_trans before (List.getElem?_eq_some_iff.mp found).choose
    exact live.earlier (p.retained ok xs (List.getElem?_eq_getElem bound)).2 before

end ECMA.Objects.Factory
