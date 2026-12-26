import EcmaArraySparseRules

/- Assignment, delete and length writes on a fresh spread copy of a
   dense readonly bigint array. Undefined is a value. A missing property
   is different. The observation index never affects mutation. -/
namespace ECMA.Arrays.Sparse
open Primitive

abbrev Literal := Fin NativeArray.limit

theorem literal_bound (n : Literal) : n.val ≤ maxLength := Nat.le_of_lt_succ n.isLt

def box : Option Int → Value
  | some x => .big x
  | none => .undef

inductive Input where
  | supplied
  | literal (x : Int)
  | undef
  deriving DecidableEq

def Input.eval (v : Int) : Input → Option Int
  | .supplied => some v
  | .literal x => some x
  | .undef => none

inductive Edit where
  | write (n : Literal) (value : Input)
  | erase (n : Literal)
  | length (n : Literal)
  deriving DecidableEq

def Edit.run (v : Int) (s : State) : Edit → Completion
  | .write n arg => s.write (.numeric (.fromBig n.val)) (box (arg.eval v))
  | .erase n => s.erase (.numeric (.fromBig n.val))
  | .length n => s.assignLength (.fromBig n.val)

def execute (v : Int) (s : State) : List Edit → Completion
  | [] => done s
  | cmd :: rest => (cmd.run v s).bind (fun t => execute v t rest)

-- A typed observation of one property. The outer option tracks
-- presence. The inner option tracks bigint versus undefined.
structure Observation where
  length : Nat
  slot : Option (Option Int)
  deriving DecidableEq, Repr

def Observation.has (o : Observation) := o.slot.isSome

def Observation.get (o : Observation) := o.slot.join

def original (xs : List Int) (k : Key) : Observation :=
  ⟨xs.length, match k with
    | .nat i => xs[i]?.map some
    | .other _ => none⟩

def Edit.observe (v : Int) (k : Key) (o : Observation) : Edit → Observation
  | .write n arg =>
    ⟨if n.val < maxLength then max o.length (n.val + 1) else o.length,
     if k = .nat n.val then some (arg.eval v) else o.slot⟩
  | .erase n => ⟨o.length, if k = .nat n.val then none else o.slot⟩
  | .length n => ⟨n.val, if k.bound ≤ n.val then o.slot else none⟩

def observe (v : Int) (k : Key) (o : Observation) : List Edit → Observation
  | [] => o
  | cmd :: rest => observe v k (cmd.observe v k o) rest

structure Ordinary (s : State) : Prop extends Valid s where
  writable : s.writable = true
  extensible : s.extensible = true
  clear : s.barrier = 0
  plain : ∀ k c, s.slots k = some c → c.writable = true ∧ c.configurable = true

def Represents (s : State) (k : Key) (o : Observation) : Prop :=
  s.length = o.length ∧ s.has k = o.has ∧ s.get k = box o.get

def copy (xs : List Int) : State := State.dense (xs.map Value.big)

variable {s : State} {k : Key} {o : Observation} {xs : List Int}

theorem copy_ordinary (valid : xs.length < NativeArray.limit) : Ordinary (copy xs) := by
  refine ⟨dense_valid _ (by simpa using valid), rfl, rfl, rfl, ?_⟩
  intro j c read
  cases j with
  | other => cases read
  | nat i =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp read
    exact ⟨rfl, rfl⟩

theorem copy_original (xs : List Int) (k : Key) : Represents (copy xs) k (original xs k) := by
  cases k with
  | other => exact ⟨List.length_map _, rfl, rfl⟩
  | nat i =>
    simp only [Represents, copy, State.dense, original, State.has, State.get, Observation.has,
      Observation.get, List.length_map, List.getElem?_map]
    cases xs[i]? <;> exact ⟨trivial, rfl, rfl⟩

theorem Ordinary.write (ok : Ordinary s) (j : Key) (v : Value) :
    s.write j v = done (s.put j { value := v }) := by
  rw [State.write]
  simp only [ok.writable, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
  cases read : s.slots j with
  | none => simp [ok.extensible]
  | some cell =>
    obtain ⟨w, c⟩ := ok.plain j cell read
    simp [w, c]

theorem Ordinary.erase (ok : Ordinary s) (j : Key) :
    s.erase j = done (s.replace j none) := by
  rw [State.erase]
  cases read : s.slots j with
  | none => rfl
  | some c => simp [(ok.plain j c read).2]

theorem Ordinary.length_write (ok : Ordinary s) (n : Literal) {key : JSNumber}
    (converted : length? key = some n.val) :
    s.assignLength key = done (s.cut n.val false) := by
  simp [State.assignLength, State.defineLength, ok.writable, converted,
    State.resize, ok.clear, Nat.not_lt_of_ge (literal_bound n)]

theorem Ordinary.put (ok : Ordinary s) (j : Key) (v : Value) :
    Ordinary (s.put j { value := v }) := by
  have valid := ok.toValid.write j v
  rw [ok.write] at valid
  refine ⟨valid, ok.writable, ok.extensible, ok.clear, ?_⟩
  intro k c read
  by_cases eq : k = j
  · simp [State.put, State.replace, eq] at read
    subst c
    exact ⟨rfl, rfl⟩
  · exact ok.plain k c (by simpa [State.put, State.replace, eq] using read)

theorem Ordinary.remove (ok : Ordinary s) (j : Key) : Ordinary (s.replace j none) := by
  have valid := ok.toValid.erase j
  rw [ok.erase] at valid
  refine ⟨valid, ok.writable, ok.extensible, ok.clear, ?_⟩
  intro k c read
  simp [State.replace] at read
  exact ok.plain k c read.2

theorem Ordinary.cut (ok : Ordinary s) (n : Literal) : Ordinary (s.cut n.val false) := by
  refine ⟨ok.toValid.cut (literal_bound n) (by simp [ok.clear]) _,
    by simp [State.cut, ok.writable], ok.extensible, ok.clear, ?_⟩
  intro k c read
  simp [State.cut] at read
  exact ok.plain k c read.2

theorem literal_key (n : Literal) : Key.numeric (.fromBig n.val) = .nat n.val := by
  have bound := literal_bound n
  apply Key.of_natural
  unfold maxLength at bound
  omega

theorem Represents.write (agree : Represents s k o) (j : Key) (v : Option Int) :
    Represents (s.put j { value := box v }) k
      ⟨max o.length j.bound, if k = j then some v else o.slot⟩ := by
  obtain ⟨len, has, get⟩ := agree
  refine ⟨congrArg (max · j.bound) len, ?_, ?_⟩
  · by_cases same : k = j
    · simp [State.put, State.replace, State.has, Observation.has, same]
    · simpa [State.put, State.replace, State.has, Observation.has, same] using has
  · by_cases same : k = j
    · simp [State.put, State.replace, State.get, Observation.get, same]
    · simpa [State.put, State.replace, State.get, Observation.get, same] using get

theorem Represents.erase (agree : Represents s k o) (j : Key) :
    Represents (s.replace j none) k ⟨o.length, if k = j then none else o.slot⟩ := by
  obtain ⟨len, has, get⟩ := agree
  refine ⟨len, ?_, ?_⟩
  · by_cases same : k = j
    · simp [State.replace, State.has, Observation.has, same]
    · simpa [State.replace, State.has, Observation.has, same] using has
  · by_cases same : k = j
    · simp [State.replace, State.get, Observation.get, same, box]
    · simpa [State.replace, State.get, Observation.get, same] using get

theorem Represents.cut (agree : Represents s k o) (n : Nat) :
    Represents (s.cut n false) k ⟨n, if k.bound ≤ n then o.slot else none⟩ := by
  obtain ⟨_, has, get⟩ := agree
  refine ⟨rfl, ?_, ?_⟩
  · by_cases keep : k.bound ≤ n
    · simpa [State.cut, State.has, Observation.has, keep] using has
    · simp [State.cut, State.has, Observation.has, keep]
  · by_cases keep : k.bound ≤ n
    · simpa [State.cut, State.get, Observation.get, keep] using get
    · simp [State.cut, State.get, Observation.get, keep, box]

theorem Edit.executes (cmd : Edit) (v : Int) (ok : Ordinary s) (agree : Represents s k o) :
    ∃ t, cmd.run v s = done t ∧ Ordinary t ∧ Represents t k (cmd.observe v k o) := by
  cases cmd with
  | write n arg =>
    rw [run, literal_key, ok.write]
    refine ⟨_, rfl, ok.put _ _, ?_⟩
    have matchWrite := agree.write (.nat n.val) (arg.eval v)
    rw [Key.bound] at matchWrite
    rw [observe]
    split
    next h => simpa [h] using matchWrite
    next h => simpa [h] using matchWrite
  | erase n =>
    rw [run, literal_key, ok.erase]
    exact ⟨_, rfl, ok.remove _, agree.erase _⟩
  | length n =>
    rw [run, ok.length_write n (natural_length n.val (literal_bound n))]
    exact ⟨_, rfl, ok.cut n, agree.cut n.val⟩

theorem execution (edits : List Edit) (v : Int) (ok : Ordinary s) (agree : Represents s k o) :
    ∃ t, execute v s edits = done t ∧ Ordinary t ∧ Represents t k (observe v k o edits) := by
  induction edits generalizing s o with
  | nil => exact ⟨s, rfl, ok, agree⟩
  | cons cmd rest ih =>
    obtain ⟨t, performed, next, same⟩ := cmd.executes v ok agree
    rw [execute, performed]
    exact ih next same

-- Every observation refers to the same resulting array. The program
-- has no access to the specification's choice of numeric key.
theorem all_keys (edits : List Edit) (xs : List Int) (v : Int)
    (valid : xs.length < NativeArray.limit) :
    ∃ t, execute v (copy xs) edits = done t ∧ Ordinary t ∧
      ∀ k, Represents t k (observe v k (original xs k) edits) := by
  obtain ⟨t, ran, ok, _⟩ := execution edits v (copy_ordinary valid) (copy_original xs (.nat 0))
  refine ⟨t, ran, ok, ?_⟩
  intro k
  obtain ⟨u, same, _, agreement⟩ := execution edits v (copy_ordinary valid) (copy_original xs k)
  have eq : t = u := congrArg Completion.state (ran.symm.trans same)
  exact eq.symm ▸ agreement

end ECMA.Arrays.Sparse
