import ObjectCollections

/- Conditional length contracts compare the number of enumerable own
   strings, all own keys, output items and zero. The verifier uses the
   ranks of these four quantities. It does not bound the actual heap,
   chain depth or property count by the finite search domain. -/
namespace ECMA.Objects.Collections

inductive Metric where
  | zero | own | all | result
  deriving DecidableEq

def Metric.eval (c : Counts) : Metric → Nat
  | .zero => 0
  | .own => c.own
  | .all => c.all
  | .result => c.result

inductive Relation where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq

structure Atom where
  a : Metric
  rel : Relation
  b : Metric
  deriving DecidableEq

def Atom.eval (c : Counts) (test : Atom) : Bool :=
  let a := test.a.eval c
  let b := test.b.eval c
  match test.rel with
  | .eq => a == b
  | .ne => a != b
  | .lt => a < b
  | .le => a ≤ b
  | .gt => b < a
  | .ge => b ≤ a

inductive Contract where
  | test (a : Atom)
  | conditional (guard yes no : Atom)
  deriving DecidableEq

def Contract.eval (spec : Contract) (c : Counts) : Bool :=
  match spec with
  | .test t => t.eval c
  | .conditional guard yes no => if guard.eval c then yes.eval c else no.eval c

private def below (x n : Nat) := if x < n then 1 else 0

private theorem count_le (x : Nat) {m n : Nat} (h : m < n) : below x m ≤ below x n := by
  unfold below
  split <;> split <;> omega

private def rank (c : Counts) (n : Nat) :=
  below 0 n + below c.own n + below c.all n + below c.result n

def Counts.small (c : Counts) : Counts := ⟨rank c c.own, rank c c.all, rank c c.result⟩

private theorem rank_lt (c : Counts) (a : Metric) (n : Nat) (h : a.eval c < n) :
    rank c (a.eval c) < rank c n := by
  have h0 := count_le 0 h
  have h1 := count_le c.own h
  have h2 := count_le c.all h
  have h3 := count_le c.result h
  have strict : below (a.eval c) (a.eval c) < below (a.eval c) n := by simp [below, h]
  cases a <;> simp only [Metric.eval, rank] at * <;> omega

private theorem metric_rank (a : Metric) (c : Counts) :
    a.eval c.small = rank c (a.eval c) := by
  cases a with
  | zero => simp [Metric.eval, rank, below]
  | _ => rfl

private theorem less (a b : Metric) (c : Counts) :
    a.eval c.small < b.eval c.small ↔ a.eval c < b.eval c := by
  rw [metric_rank, metric_rank]
  refine ⟨fun h => ?_, rank_lt c a _⟩
  rcases Nat.lt_trichotomy (a.eval c) (b.eval c) with lt | eq | gt
  · exact lt
  · rw [eq] at h
    exact (Nat.lt_irrefl _ h).elim
  · exact (Nat.lt_asymm h (rank_lt c b _ gt)).elim

private theorem same (a b : Metric) (c : Counts) :
    a.eval c.small = b.eval c.small ↔ a.eval c = b.eval c := by
  have := less a b c
  have := less b a c
  omega

private theorem atMost (a b : Metric) (c : Counts) :
    a.eval c.small ≤ b.eval c.small ↔ a.eval c ≤ b.eval c := by
  have := less b a c
  omega

theorem Counts.valid_small (c : Counts) (op : Op) :
    Valid op c.small ↔ Valid op c := by
  have h1 := atMost .own .all c
  have h2 := same .result .own c
  have h3 := same .result .all c
  have h4 := atMost .own .result c
  have h5 := atMost .result .all c
  simp only [Metric.eval] at *
  cases op <;> simp [Valid, h1, h2, h3, h4, h5]

theorem Atom.small (test : Atom) (c : Counts) : test.eval c.small = test.eval c := by
  obtain ⟨a, r, b⟩ := test
  apply Bool.eq_iff_iff.mpr
  cases r <;> simp [eval, same, less, atMost]

theorem Contract.small (spec : Contract) (c : Counts) :
    spec.eval c.small = spec.eval c := by
  cases spec <;> simp [Contract.eval, Atom.small]

def samples : List Counts :=
  (List.range 4).flatMap fun own =>
    (List.range 4).flatMap fun all =>
      (List.range 4).map fun result => ⟨own, all, result⟩

theorem Counts.represented (c : Counts) : c.small ∈ samples := by
  have bound (m n : Nat) : below m n ≤ 1 := by unfold below; split <;> decide
  have limit (n : Nat) (self : n = c.own ∨ n = c.all ∨ n = c.result) : rank c n < 4 := by
    have a := bound 0 n
    have b := bound c.own n
    have d := bound c.all n
    have e := bound c.result n
    have z : below n n = 0 := by simp [below]
    unfold rank
    rcases self with rfl | rfl | rfl <;> omega
  exact List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (limit c.own (by simp)),
    List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (limit c.all (by simp)),
      List.mem_map.mpr ⟨_, List.mem_range.mpr (limit c.result (by simp)), rfl⟩⟩⟩

def Contract.counterexample (spec : Contract) (op : Op) : Option Counts :=
  samples.find? fun c => decide (Counts.Valid op c) && !spec.eval c

def Contract.verify (spec : Contract) (op : Op) := (spec.counterexample op).isNone

theorem Contract.counterexample_valid {spec : Contract} {op : Op} {c : Counts}
    (hit : spec.counterexample op = some c) :
    Counts.Valid op c ∧ spec.eval c = false := by
  have := List.find?_some hit
  simpa using this

theorem Contract.verify_iff (spec : Contract) (op : Op) :
    spec.verify op = true ↔ ∀ c, Counts.Valid op c → spec.eval c = true := by
  simp only [verify, counterexample, Option.isNone_iff_eq_none, List.find?_eq_none,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · intro clean c valid
    have no := clean c.small c.represented
    rw [Counts.valid_small, Contract.small] at no
    cases result : spec.eval c
    · exact (no ⟨valid, result⟩).elim
    · rfl
  · rintro all c _ ⟨valid, bad⟩
    rw [all c valid] at bad
    contradiction

end ECMA.Objects.Collections
