import EcmaArraySparseProgram
import LengthComparison

/- A specification observes length, own property presence and the value
   at a freely chosen Number key. Since this key is unused by the body,
   the universal proof describes every numeric property of one array.
   Tests may inspect the original array, compare the key to a literal,
   and restrict an existing input property to a prefix. -/
namespace ECMA.Arrays.Sparse
open Primitive

inductive Size where
  | original
  | literal (n : Literal)
  | atLeast (n : Literal)
  deriving DecidableEq

def Size.eval (length : Nat) : Size → Nat
  | .original => length
  | .literal n => n.val
  | .atLeast n => max length n.val

def Size.number (length : JSNumber) : Size → JSNumber
  | .original => length
  | .literal n => .fromBig n.val
  | .atLeast n => if length.lt (.fromBig n.val) then .fromBig n.val else length

inductive Test where
  | constant (b : Bool)
  | own
  | retained (n : Literal)
  | equal (n : Literal)
  | not (p : Test)
  | and (l r : Test)
  | or (l r : Test)
  deriving DecidableEq

def Key.before (n : Nat) : Key → Bool
  | .nat i => i < n
  | .other _ => false

def Test.eval (k : Key) (prior : Observation) : Test → Bool
  | .constant b => b
  | .own => prior.has
  | .retained n => prior.has && k.before n.val
  | .equal n => decide (k = .nat n.val)
  | .not p => !(p.eval k prior)
  | .and l r => l.eval k prior && r.eval k prior
  | .or l r => l.eval k prior || r.eval k prior

def Test.run (source : State) (key : JSNumber) : Test → Bool
  | .constant b => b
  | .own => source.has (.numeric key)
  | .retained n => source.has (.numeric key) && key.lt (.fromBig n.val)
  | .equal n => key.eq (.fromBig n.val)
  | .not p => !(p.run source key)
  | .and l r => l.run source key && r.run source key
  | .or l r => l.run source key || r.run source key

inductive Expected where
  | old
  | input (arg : Input)
  | branch (c : Test) (yes no : Expected)
  deriving DecidableEq

def Expected.eval (v : Int) (k : Key) (prior : Observation) : Expected → Option Int
  | .old => prior.get
  | .input arg => arg.eval v
  | .branch c yes no => if c.eval k prior then yes.eval v k prior else no.eval v k prior

def Expected.run (v : Int) (source : State) (key : JSNumber) : Expected → Value
  | .old => source.get (.numeric key)
  | .input arg => box (arg.eval v)
  | .branch c yes no => if c.run source key then yes.run v source key else no.run v source key

structure Contract where
  length : Size
  owns : Test
  value : Expected
  deriving DecidableEq

def Contract.run (spec : Contract) (source : State) (v : Int) (key : JSNumber)
    (result : State) : Bool :=
  result.number.eq (spec.length.number source.number) &&
    (result.has (.numeric key) == spec.owns.run source key) &&
    strict (result.get (.numeric key)) (spec.value.run v source key)

def Contract.eval (spec : Contract) (prior : Observation) (v : Int) (k : Key)
    (result : Observation) : Bool :=
  (result.length == spec.length.eval prior.length) &&
    (result.has == spec.owns.eval k prior) && (result.get == spec.value.eval v k prior)

variable {xs : List Int} {s : State} {o : Observation}

private theorem small {n : Nat} (h : n ≤ maxLength) : n ≤ 2 ^ 53 := by
  unfold maxLength at h
  omega

theorem Size.bounded (size : Size) {n : Nat} (h : n ≤ maxLength) :
    size.eval n ≤ maxLength := by
  cases size with
  | original => exact h
  | literal z => exact literal_bound z
  | atLeast z => exact Nat.max_le.mpr ⟨h, literal_bound z⟩

theorem Size.agrees (size : Size) {n : Nat} (h : n ≤ maxLength) :
    size.number (.fromBig n) = .fromBig (size.eval n) := by
  cases size with
  | original | literal => rfl
  | atLeast z =>
    have lt : (JSNumber.fromBig n).lt (.fromBig z.val) = decide (n < z.val) :=
      (Source.Scalar.Binary.length_length n z.val (small h) (small (literal_bound z)) .lt).symm
    rw [number, lt, eval]
    by_cases less : n < z.val
    · simp [less, Nat.max_eq_right (Nat.le_of_lt less)]
    · simp [less, Nat.max_eq_left (Nat.le_of_not_lt less)]

theorem before_exact (x : JSNumber) (n : Literal) (xs : List Int) :
    ((original xs (.numeric x)).has && x.lt (.fromBig n.val)) =
    ((original xs (.numeric x)).has && (Key.numeric x).before n.val) := by
  rw [← JSNumber.before_length x n.val (small (literal_bound n))]
  cases k : Key.numeric x with
  | other => rfl
  | nat i =>
    have pos := Key.at_index.mp k
    have idx := (JSNumber.position_iff ..).mpr pos
    obtain ⟨r, raw, nonneg, finite, _⟩ := pos
    simp [JSNumber.before, raw, Int.not_lt.mpr nonneg, finite, JSNumber.index_value _ idx, Key.before]

theorem Test.agrees (test : Test) (xs : List Int) (x : JSNumber) :
    test.run (copy xs) x = test.eval (.numeric x) (original xs (.numeric x)) := by
  induction test with
  | constant => rfl
  | own => exact (copy_original xs _).2.1
  | retained n => rw [run, (copy_original xs _).2.1, before_exact]; rfl
  | equal n => rw [run, eval, Bool.eq_iff_iff, numeric_eq x _ (literal_bound n), decide_eq_true_eq]
  | not _ ih => rw [run, eval, ih]
  | and _ _ l r | or _ _ l r => rw [run, eval, l, r]

theorem Expected.agrees (expected : Expected) (v : Int) (xs : List Int) (x : JSNumber) :
    expected.run v (copy xs) x =
      box (expected.eval v (.numeric x) (original xs (.numeric x))) := by
  induction expected with
  | old => exact (copy_original xs _).2.2
  | input => rfl
  | branch c _ _ yes no =>
    rw [run, eval, c.agrees]
    split <;> assumption

theorem strict_box (a b : Option Int) : strict (box a) (box b) = (a == b) := by
  cases a <;> cases b <;> rfl

theorem Contract.agrees (spec : Contract) (v : Int) (x : JSNumber)
    (legal : xs.length < NativeArray.limit) (ok : Valid s)
    (same : Represents s (.numeric x) o) :
    spec.run (copy xs) v x s = spec.eval (original xs (.numeric x)) v (.numeric x) o := by
  have bound : xs.length ≤ maxLength := Nat.le_of_lt_succ legal
  have inputLength : (copy xs).length = xs.length := List.length_map _
  have outputLength : o.length ≤ maxLength := same.1 ▸ ok.length
  have len : (JSNumber.fromBig o.length).eq (.fromBig (spec.length.eval xs.length)) =
      (o.length == spec.length.eval xs.length) :=
    (Source.Scalar.Binary.length_length _ _ (small outputLength)
      (small (spec.length.bounded bound)) .eq).symm
  rw [run, State.number, State.number, inputLength, spec.length.agrees bound, same.1, len,
    same.2.1, same.2.2, spec.owns.agrees, spec.value.agrees, strict_box]
  rfl

end ECMA.Arrays.Sparse
