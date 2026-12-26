import RegExpPositionOrigin
import LengthComparison

namespace ECMA.RegExp.Position
open JSText Index

/- The -1 sentinel distinguishes absence from a successful empty match at
   0. A program may ask about success or about the absolute start. Preserve
   the exact source comparison and prove its interpretation using binary64. -/
inductive Condition where
  | nonnegative
  | negative
  | failed
  | success
  | zero
  | nonzero
  deriving DecidableEq, Repr

def Condition.atStart : Condition → Bool
  | .zero | .nonzero => true
  | _ => false

def Condition.inverted : Condition → Bool
  | .negative | .failed | .nonzero => true
  | _ => false

def Condition.numeric (out : JSNumber) : Condition → Bool
  | .nonnegative => (JSNumber.fromBig 0).le out
  | .negative => out.lt (.fromBig 0)
  | .failed => out.eq (.fromBig (-1))
  | .success => !(out.eq (.fromBig (-1)))
  | .zero => out.eq (.fromBig 0)
  | .nonzero => !(out.eq (.fromBig 0))

def Condition.observe (c : Condition) (i : Int) : Bool :=
  if c.atStart then decide (i = 0) else decide (0 ≤ i)

open Source.Scalar

theorem minus_one : JSNumber.fromBig (-1) = .ord (-4607182418800017408) := by decide +kernel

theorem zero_rank : JSNumber.fromBig 0 = .ord 0 := by decide +kernel

theorem Condition.miss (c : Condition) :
    c.numeric (.fromBig (-1)) = (c.observe (-1) != c.inverted) := by
  cases c <;> simp only [numeric,minus_one,zero_rank] <;> decide +kernel

theorem Condition.hit (c : Condition) (n : Nat) (small : n ≤ 2^53) :
    c.numeric (.fromBig n) = (c.observe n != c.inverted) := by
  have ok : (JSNumber.fromBig n).eq (.fromBig (-1)) = false := by
    obtain ⟨rank,eq,_⟩ := JSNumber.length_rank n small
    rw [eq,minus_one]
    simp only [JSNumber.eq,JSNumber.raw_ord,JSNum.eq_ord,beq_eq_false_iff_ne]
    omega
  have cmp := Binary.length_length n 0 small (Nat.zero_le _) .lt
  have le := Binary.length_length 0 n (Nat.zero_le _) small .le
  have eq := Binary.length_length n 0 small (Nat.zero_le _) .eq
  simp only [Binary.numeric,Binary.natTest,Int.natCast_zero] at cmp le eq
  cases c <;> simp only [numeric,observe,atStart,inverted,ok,← cmp,← le,← eq] <;> simp

theorem Condition.exact (c : Condition) (r : Literal) (method : Method)
    (xs : Units) (legal : Valid xs) :
    c.numeric (.fromBig (r.index method xs)) =
      (c.observe (r.index method xs) != c.inverted) := by
  have bound := r.bounds method xs
  generalize r.index method xs = i at bound ⊢
  rcases bound with h | ⟨hn,hi⟩
  · rw [h,c.miss]
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hn
    change xs.length < 2 ^ 53 at legal
    exact c.hit n (by omega)

/- A leading positive lookbehind can be consumed as an ordinary prefix
   when only existence matters. The returned position and the absolute
   start comparison must keep the original expression. -/
def presence (q : Query) : Query :=
  match q.pattern with
  | .seq (.behind true p) t => {q with pattern := .seq (.regular p) t}
  | _ => q

theorem presence_test (q : Query) (xs : Units) :
    (presence q).test xs = q.test xs := by
  unfold presence
  split
  · rename_i p t eq
    simp only [Query.test,eq,Look.test_behind]
  · rfl

def Condition.query (c : Condition) (r : Literal) : Query :=
  if c.atStart then r.startQuery else presence r.query

theorem Condition.observed (c : Condition) (r : Literal) (method : Method) (xs : Units) :
    c.observe (r.index method xs) = (c.query r).test xs := by
  unfold observe query
  split
  · exact r.index_zero method xs
  · rw [presence_test]
    exact r.index_found method xs


theorem Literal.small_index (r : Literal) (method : Method) (xs : Units) (legal : Valid xs) :
    r.index method xs = -1 ∨ ∃ n : Nat, r.index method xs = n ∧ n ≤ 2 ^ 53 := by
  have bound := r.bounds method xs
  generalize r.index method xs = i at bound ⊢
  change xs.length < 2 ^ 53 at legal
  rcases bound with miss | ⟨nonneg,le⟩
  · exact .inl miss
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le nonneg
    exact .inr ⟨n,rfl,by omega⟩

theorem Literal.index_eq (r s : Literal) (method other : Method) (xs : Units) (legal : Valid xs) :
    (JSNumber.fromBig (r.index method xs)).eq (.fromBig (s.index other xs)) =
      decide (r.index method xs = s.index other xs) := by
  rcases r.small_index method xs legal with miss | ⟨i,hit,hi⟩ <;>
    rcases s.small_index other xs legal with no | ⟨j,yes,hj⟩
  · rw [miss,no,minus_one]
    decide +kernel
  · obtain ⟨rank,eq,_⟩ := JSNumber.length_rank j hj
    rw [miss,yes,minus_one,eq]
    rw [Bool.eq_iff_iff]
    simp only [JSNumber.eq,JSNumber.raw_ord,JSNum.eq_ord,beq_iff_eq,decide_eq_true_eq]
    omega
  · obtain ⟨rank,eq,_⟩ := JSNumber.length_rank i hi
    rw [hit,no,minus_one,eq]
    rw [Bool.eq_iff_iff]
    simp only [JSNumber.eq,JSNumber.raw_ord,JSNum.eq_ord,beq_iff_eq,decide_eq_true_eq]
    omega
  · rw [hit,yes]
    have eq := Binary.length_length i j hi hj .eq
    simp only [Binary.numeric,Binary.natTest] at eq
    rw [← eq,decide_eq_decide]
    omega

end ECMA.RegExp.Position
