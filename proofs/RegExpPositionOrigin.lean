import RegExpPositionRuntime

namespace ECMA.RegExp.Position
open JSText Index

/- An absolute beginning cannot be encoded by ^ when the multiline
   flag is set. A negative lookbehind for one arbitrary character is
   independent of line breaks and holds only at position zero. -/
def origin : Look := .behind false (.atom .any)

theorem atom_progress {m : Bool} {cls : Class} {a b : Context} {s t : Codes}
    (h : Run m (.atom cls) a s b t) : t.length < s.length := by
  cases h
  simp

theorem no_previous (m : Bool) (pre tail : Codes) :
    Back.found m (.atom .any) outside (pre ++ tail) (cursor m outside pre) tail ↔ pre ≠ [] := by
  rw [Back.found_iff]
  constructor
  · intro run empty
    subst pre
    cases run with
    | seq first last =>
        obtain ⟨_,eq⟩ := first.unchanged last.le
        have len := congrArg List.length eq
        have lt := atom_progress last
        simp only [List.nil_append] at len
        omega
  · intro nonempty
    obtain ⟨u,h⟩ := Option.ne_none_iff_exists'.mp
      (mt List.getLast?_eq_none_iff.mp nonempty)
    obtain ⟨head,rfl⟩ := List.getLast?_eq_some_iff.mp h
    rw [List.append_assoc]
    have ctx : cursor m outside (head ++ [u]) = mark m u := by simp [cursor]
    rw [ctx]
    exact .seq (skip_run m outside head (u :: tail)) (.atom rfl)

theorem origin_match (m : Bool) (head tail : Codes) (z : Context) (r : Codes) :
    origin.Matches m outside (head ++ tail) (cursor m outside head) tail z r ↔
      head = [] ∧ outside = z ∧ tail = r := by
  rw [origin,Look.Matches,no_previous]
  simp only [Bool.false_eq_true,iff_false,Decidable.not_not]
  constructor
  · rintro ⟨rfl,h,k⟩
    exact ⟨rfl,h,k⟩
  · rintro ⟨rfl,h,k⟩
    exact ⟨rfl,h,k⟩

theorem anchored (p : Look) (m : Bool) (xs : Codes) :
    (Look.seq origin p).Hit m xs ↔ ∃ b rest, p.Matches m outside xs outside xs b rest := by
  constructor
  · rintro ⟨head,tail,b,rest,rfl,run⟩
    rw [Look.Matches] at run
    obtain ⟨z,r,start,last⟩ := run
    obtain ⟨rfl,rfl,rfl⟩ := (origin_match ..).mp start
    exact ⟨b,rest,last⟩
  · rintro ⟨b,rest,h⟩
    refine ⟨[],xs,b,rest,rfl,?_⟩
    rw [Look.Matches]
    exact ⟨outside,xs,(origin_match m [] xs outside xs).mpr ⟨rfl,rfl,rfl⟩,h⟩

theorem units_zero (xs : Codes) : units xs = 0 ↔ xs = [] := by
  cases xs with
  | nil => simp [units]
  | cons u tail =>
      rw [units,width]
      split <;> simp

def Literal.startQuery (r : Literal) : Query :=
  { r.query with pattern := .seq origin r.plan.erase }

theorem Literal.starts_zero (r : Literal) (xs : Units) :
    r.startQuery.test xs = true ↔ r.Starts xs 0 := by
  simp only [startQuery,query,Query.test,Bool.bne_false,Look.testWith_iff,anchored]
  constructor
  · rintro ⟨b,t,h⟩
    exact ⟨[],_,b,t,rfl,rfl,h⟩
  · rintro ⟨head,tail,b,t,eq,zero,run⟩
    obtain rfl := (units_zero head).mp zero
    exact ⟨b,t,by rw [← List.nil_append tail,← eq] at run; exact run⟩

theorem Literal.index_zero (r : Literal) (method : Method) (xs : Units) :
    decide (r.index method xs = 0) = r.startQuery.test xs := by
  rw [Bool.eq_iff_iff,decide_eq_true_eq,r.starts_zero]
  rcases r.returns method xs with ⟨neg,none⟩ | ⟨i,eq,found,minimal⟩
  · rw [neg]
    exact ⟨by simp, fun h => False.elim (none _ h)⟩
  · constructor
    · intro h
      obtain rfl : i = 0 := by omega
      exact found
    · intro h
      have le := minimal 0 h
      omega

end ECMA.RegExp.Position
