import RegExpCase
import RegExpClasses

namespace ECMA.RegExp
open JSText

/- The supported ranges do not require a full Unicode table. A range
   may contain ASCII, UTF-16 surrogates, uncased emoji or whitespace.
   The two additional Unicode word characters are permitted singly.
   Unsupported letter ranges are rejected before a search begins. -/
def Flags.projectWord (f : Flags) : Bool := f.unicode && f.ignoreCase

def Case.mapPoint (unicode : Bool) (n : Nat) : Nat := if unicode then point n else n

def Case.lower (n : Nat) : Nat :=
  if 65 ≤ n ∧ n ≤ 90 then n + 32 else n

def Case.flip (n : Nat) : Nat :=
  if 65 ≤ n ∧ n ≤ 90 then n + 32 else
  if 97 ≤ n ∧ n ≤ 122 then n - 32 else n

-- We use a lowercase representative for both modes. The ECMAScript
-- legacy uppercase rule induces the same pairs for ASCII, and rejects
-- a mapping that would bring a non-ASCII code unit into ASCII.
def Case.key (unicode : Bool) (n : Nat) : Nat := lower (mapPoint unicode n)

def Case.supported (lo hi : Nat) : Bool :=
  lo ≤ hi && (hi < 128 || (lo == hi && (Class.space.accepts lo || lo == 0x17f || lo == 0x212a)) ||
    (0x2000 ≤ lo && hi ≤ 0x200a) || (0x2028 ≤ lo && hi ≤ 0x2029) || (0xd800 ≤ lo && hi ≤ 0xdfff) ||
    (0x1f300 ≤ lo && hi ≤ 0x1faff))

def Class.addRange (cls : Class) (lo hi : Nat) : Class :=
  if lo ≤ hi then .union cls (.range lo hi) else cls

def Class.closeAscii (lo hi : Nat) : Class :=
  let c := (Class.range lo hi).addRange (max lo 65 + 32) (min hi 90 + 32)
  c.addRange (max lo 97 - 32) (min hi 122 - 32)

def Class.foldCase (unicode : Bool) : Class → Option Class
  | .empty => some .empty
  | .range lo hi => do
      _root_.guard (Case.supported lo hi)
      return closeAscii (Case.mapPoint unicode lo) (Case.mapPoint unicode hi)
  | .neg p => do return .neg (← p.foldCase unicode)
  | .union p q => do return .union (← p.foldCase unicode) (← q.foldCase unicode)

def Class.Folded (unicode : Bool) (n : Nat) : Class → Prop
  | .empty => False
  | .range lo hi => ∃ a, lo ≤ a ∧ a ≤ hi ∧ Case.key unicode n = Case.key unicode a
  | .neg p => ¬p.Folded unicode n
  | .union p q => p.Folded unicode n ∨ q.Folded unicode n

theorem Case.flip_iff (x y : Nat) :
    lower x = lower y ↔ x = y ∨ flip x = y := by
  unfold lower flip
  split <;> split <;> (try split) <;> omega

theorem Class.addRange_iff (p : Class) (lo hi n : Nat) :
    (p.addRange lo hi).accepts n = true ↔ p.accepts n = true ∨ lo ≤ n ∧ n ≤ hi := by
  unfold addRange
  split
  · simp only [accepts,Bool.or_eq_true,decide_eq_true_eq]
  · exact ⟨Or.inl,fun h => h.elim id (by omega)⟩

theorem Class.closeAscii_iff (lo hi x : Nat) :
    (closeAscii lo hi).accepts x = true ↔
      (lo ≤ x ∧ x ≤ hi) ∨ (lo ≤ Case.flip x ∧ Case.flip x ≤ hi) := by
  simp only [closeAscii,addRange_iff,accepts,decide_eq_true_eq]
  unfold Case.flip
  split
  · omega
  · split <;> omega

theorem Case.image (u : Bool) (lo hi n : Nat) (allowed : supported lo hi = true) :
    (mapPoint u lo ≤ n ∧ n ≤ mapPoint u hi) ↔
      ∃ k, lo ≤ k ∧ k ≤ hi ∧ mapPoint u k = n := by
  by_cases eq : lo = hi
  · subst hi
    exact ⟨fun h => ⟨lo,by omega,by omega,by omega⟩, by
      rintro ⟨k,a,b,h⟩
      obtain rfl := Nat.le_antisymm a b
      omega⟩
  have fixedOn (k : Nat) (left : lo ≤ k) (right : k ≤ hi) : mapPoint u k = k := by
    simp only [supported,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at allowed
    unfold mapPoint point
    split
    · split <;> (try split) <;> omega
    · rfl
  have le := of_decide_eq_true ((Bool.and_eq_true ..).mp allowed).1
  rw [fixedOn lo (by omega) le,fixedOn hi le (by omega)]
  constructor
  · exact fun h => ⟨n,h.1,h.2,fixedOn n h.1 h.2⟩
  · rintro ⟨k,l,r,h⟩
    rw [fixedOn k l r] at h
    omega

theorem Class.foldCase_iff {c ci : Class} (u : Bool) (n : Nat) (ok : c.foldCase u = some ci) :
    ci.accepts (Case.mapPoint u n) = true ↔ c.Folded u n := by
  induction c generalizing ci with
  | empty => simp [foldCase] at ok; subst ci; simp [accepts,Folded]
  | range lo hi =>
    by_cases allowed : Case.supported lo hi = true
    · simp [foldCase,allowed,_root_.guard] at ok
      subst ci
      rw [closeAscii_iff, Case.image u lo hi _ allowed,Case.image u lo hi _ allowed,Folded]
      simp only [Case.key,Case.flip_iff]
      constructor
      · rintro (⟨k,a,b,h⟩|⟨k,a,b,h⟩)
        · exact ⟨k,a,b,.inl h.symm⟩
        · exact ⟨k,a,b,.inr h.symm⟩
      · rintro ⟨k,a,b,h|h⟩
        · exact .inl ⟨k,a,b,h.symm⟩
        · exact .inr ⟨k,a,b,h.symm⟩
    · simp [foldCase,allowed,_root_.guard,failure] at ok
  | neg p ih =>
    simp only [foldCase,bind,Option.bind_eq_some_iff,Option.some.injEq,pure] at ok
    obtain ⟨q,h,rfl⟩ := ok
    simp [accepts,Folded,← ih h]
  | union p q ih jh =>
    simp only [foldCase,bind,Option.bind_eq_some_iff,Option.some.injEq,pure] at ok
    obtain ⟨r,h,s,k,rfl⟩ := ok
    simp [accepts,Folded,ih h,jh k]


/- The input preprocessing agrees pointwise with character comparison,
   including unmatched surrogates. It also preserves the multiline
   observation and extends the word observation in Unicode mode. -/
theorem Case.decoded (unicode : Bool) (xs : Units) :
    decode unicode (input unicode xs) = (decode unicode xs).map (mapPoint unicode) := by
  cases unicode
  · change decode false xs = (decode false xs).map id
    simp
  · exact decode_input true xs

theorem Case.mark_iff (unicode multiline : Bool) (n : Nat) :
    mark multiline (mapPoint unicode n) =
      ⟨multiline && Class.terminator.accepts n,
       Class.word.accepts n || (unicode && (n == 0x17f || n == 0x212a))⟩ := by
  cases unicode
  · simp [mapPoint,mark]
  · have edge : Class.terminator.accepts (point n) = Class.terminator.accepts n := by
      unfold point
      split
      · rename_i h; subst n; rfl
      split
      · rename_i h; subst n; rfl
      · rfl
    simp [mapPoint,mark,word,edge,Bool.or_assoc]

theorem Class.foldCase_stream {c ci : Class} (u : Bool) (xs : Units)
    (ok : c.foldCase u = some ci) (i n : Nat) (at_i : (decode u xs)[i]? = some n) :
    ∃ k, (decode u (Case.input u xs))[i]? = some k ∧
      (ci.accepts k = true ↔ c.Folded u n) ∧ (k < 65536 ↔ n < 65536) := by
  refine ⟨Case.mapPoint u n,?_,foldCase_iff u n ok,?_⟩
  · rw [Case.decoded,List.getElem?_map,at_i]
    rfl
  · unfold Case.mapPoint Case.point
    split <;> (try split) <;> (try split) <;> omega

end ECMA.RegExp
