import EcmaArrayStackWrites

/- ECMA-262 (2025) §§23.1.3.31, 23.1.3.35. The receiver is an actual
   ordinary Array with numeric data properties. No accessors, indexed
   prototype properties, custom species, proxies or overridden methods.
   Start and count are primitive Numbers after conversion. Thus an
   explicit undefined argument is represented by NaN, while an omitted
   count is a separate case. Conversion cannot run user code. -/
namespace ECMA.Arrays.Sparse.Splice
open Primitive

inductive Arguments where
  | omitted
  | fromIndex (start : JSNumber)
  | replace (start count : JSNumber) (values : List Value)

structure Plan where
  start : Nat
  remove : Nat
  insert : List Value

def Plan.fits (p : Plan) (length : Nat) := p.start + p.remove ≤ length

def Plan.kept (p : Plan) (length : Nat) := length - (p.start + p.remove)

def Plan.size (p : Plan) (length : Nat) := length - p.remove + p.insert.length

def startIndex (length : Nat) (x : JSNumber) :=
  match x.offset with
  | .below => 0
  | .above => length
  | .integer n => if n < 0 then ((length : Int) + n).toNat else min n.toNat length

def count (available : Nat) (x : JSNumber) :=
  match x.offset with
  | .below => 0
  | .above => available
  | .integer n => min n.toNat available

def plan (length : Nat) : Arguments → Plan
  | .omitted => ⟨0,0,[]⟩
  | .fromIndex x =>
    let i := startIndex length x
    ⟨i, length - i, []⟩
  | .replace x y items =>
    let i := startIndex length x
    ⟨i, count (length-i) y, items⟩

theorem start_bound (len : Nat) (x : JSNumber) : startIndex len x ≤ len := by
  rw [startIndex]
  split <;> first | omega | split <;> omega

theorem count_bound (len : Nat) (x : JSNumber) : count len x ≤ len := by
  rw [count]
  split <;> omega

theorem plan_fits (len : Nat) (args : Arguments) : (plan len args).fits len := by
  cases args with
  | omitted => exact Nat.zero_le _
  | fromIndex start =>
    have h := start_bound len start
    simp only [plan, Plan.fits]
    omega
  | replace start del _ =>
    have h := start_bound len start
    have k := count_bound (len - startIndex len start) del
    simp only [plan, Plan.fits]
    omega

private theorem start_integer (length i : Nat) (x : JSNumber)
    (eq : x.offset = .integer i) : startIndex length x = min i length := by
  rw [startIndex, eq]
  simp only [ite_eq_right (Int.not_lt.mpr (Int.natCast_nonneg i)), Int.toNat_natCast]

private theorem count_integer (length i : Nat) (x : JSNumber)
    (eq : x.offset = .integer i) : count length x = min i length := by
  rw [count, eq]
  simp only [Int.toNat_natCast]

theorem start_nat (length i : Nat) (small : i ≤ maxLength) :
    startIndex length (.fromBig i) = min i length := by
  have exact := JSNumber.length_index i (by unfold maxLength at small; omega)
  exact start_integer _ _ _ (JSNumber.offset_position _ _ ((JSNumber.position_iff _ _).mp exact))

theorem count_nat (length i : Nat) (small : i ≤ maxLength) :
    count length (.fromBig i) = min i length := by
  have exact := JSNumber.length_index i (by unfold maxLength at small; omega)
  exact count_integer _ _ _ (JSNumber.offset_position _ _ ((JSNumber.position_iff _ _).mp exact))

theorem Plan.segments {p : Plan} {len : Nat} (fit : p.fits len) :
    p.size len = p.start + p.insert.length + p.kept len := by
  unfold fits at fit
  unfold size kept
  omega

-- New empty or filled arrays can be materialized directly, since the
-- ordinary constructor and CreateDataProperty cannot be intercepted.
def fresh (length : Nat) (slot : Nat → Option Value) : State where
  length := length
  slots
    | .nat i => if i < length then (slot i).map fun v => { value := v } else none
    | .other _ => none

def present (s : State) (i : Nat) := (s.slots (.nat i)).map Cell.value

def removed (s : State) (p : Plan) : State := fresh p.remove fun i => present s (p.start + i)

def selected (s : State) (p : Plan) (i : Nat) : Option Value :=
  if i < p.start then present s i
  else if i < p.start + p.insert.length then p.insert[i - p.start]?
  else present s (i - p.insert.length + p.remove)

def updated (s : State) (p : Plan) : State := fresh (p.size s.length) (selected s p)

def copied (s : State) (p : Plan) : State :=
  fresh (p.size s.length) fun i => some ((selected s p i).getD .undef)

theorem fresh_ordinary {n : Nat} (small : n ≤ maxLength) (f : Nat → Option Value) :
    Ordinary (fresh n f) := by
  have props : ∀ k c, (fresh n f).slots k = some c →
      k.bound ≤ n ∧ c.writable = true ∧ c.configurable = true := by
    intro k c read
    cases k with
    | other => cases read
    | nat i =>
      simp only [fresh] at read
      split at read
      next h =>
        obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp read
        exact ⟨by rw [Key.bound]; split <;> omega, rfl,rfl⟩
      next => contradiction
  refine ⟨⟨small, fun k c h => (props k c h).1, Nat.zero_le _, ?_,
    fun ne => False.elim (ne rfl)⟩,rfl,rfl,rfl,fun k c h => (props k c h).2⟩
  intro k c h frozen
  rw [(props k c h).2.2] at frozen
  contradiction

theorem fresh_read {n i : Nat} (h : i < n) (f : Nat → Option Value) :
    present (fresh n f) i = f i := by
  simp only [present, fresh, ite_eq_left h]
  cases f i <;> rfl

theorem removed_read (s : State) (p : Plan) {i : Nat} (h : i < p.remove) :
    present (removed s p) i = present s (p.start + i) := fresh_read h _

theorem copied_read (s : State) (p : Plan) {i : Nat} (h : i < p.size s.length) :
    present (copied s p) i = some ((selected s p i).getD .undef) := fresh_read h _

theorem updated_read (s : State) (p : Plan) {i : Nat} (h : i < p.size s.length) :
    present (updated s p) i = selected s p i := fresh_read h _

end ECMA.Arrays.Sparse.Splice
