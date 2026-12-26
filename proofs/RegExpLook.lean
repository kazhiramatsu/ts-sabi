import RegExpStream
import RegExpBehind

namespace ECMA.RegExp
open JSText

/- Positive and negative lookaround outside quantified subexpressions.
   A lookahead checks its body on the present suffix but returns the
   original cursor unchanged. There are no observable captures or
   backreferences, so the existence of a successful path is sufficient. -/
inductive Look where
  | regular (p : Pattern)
  | alt (left right : Look)
  | seq (first second : Look)
  | ahead (positive : Bool) (body : Look)
  | behind (positive : Bool) (body : Pattern)
  deriving DecidableEq, Repr

def Look.Matches (m : Bool) (origin : Context) (full : Codes) : Look → Context → Codes → Context → Codes → Prop
  | .regular p, a, xs, b, t => Run m p a xs b t
  | .alt p q, a, xs, b, t => p.Matches m origin full a xs b t ∨ q.Matches m origin full a xs b t
  | .seq p q, a, xs, b, t =>
      ∃ z r, p.Matches m origin full a xs z r ∧ q.Matches m origin full z r b t
  | .ahead positive p, a, xs, b, t =>
      ((∃ z r, p.Matches m origin full a xs z r) ↔ positive = true) ∧ a = b ∧ xs = t
  | .behind positive p, a, xs, b, t =>
      (Back.found m p origin full a xs ↔ positive = true) ∧ a = b ∧ xs = t

def Look.Hit (m : Bool) (p : Look) (xs : Codes) : Prop :=
  ∃ (head tail : Codes) (b : Context) (rest : Codes),
    xs = head ++ tail ∧ p.Matches m outside xs (cursor m outside head) tail b rest

-- A regular prefix can be folded into the first regular matcher in the
-- continuation. Splits are needed only at a logical assertion or choice.
def link (p : Pattern) : Tracker → Tracker
  | .basic [q] => .basic [.seq p q]
  | .split [q] seed .nil => .split [.seq p q] seed .nil
  | other => .split [p] other .nil

def anySuffix : Tracker := .basic [Pattern.skip]

def Look.compile : Look → Tracker → Tracker
  | .regular p, next => link p next
  | .alt p q, next => .either (p.compile next) (q.compile next)
  | .seq p q, next => p.compile (q.compile next)
  | .ahead positive p, next =>
      let probe := p.compile anySuffix
      .both (if positive then probe else .negate probe) next
  | .behind positive p, next => .both (.behind positive [.seq .skip p]) next

def Look.search (p : Look) : Tracker := link Pattern.skip (p.compile anySuffix)

def Look.initialWith (p : Look) (unicode multiline : Bool) : State :=
  Core.lift ⟨outside,.regular p.search,multiline⟩ unicode

def Look.testWith (p : Look) (unicode multiline : Bool) (xs : Units) : Bool :=
  ((p.initialWith unicode multiline).walk xs).accept

variable {origin : Context} {full : Codes}

theorem anySuffix_holds (m : Bool) (a : Context) (xs : Codes) :
    anySuffix.Holds m origin full a xs := by
  have h := skip_run m a xs []
  rw [List.append_nil] at h
  exact ⟨_,.head _,_,h⟩

theorem link_iff (p : Pattern) (t : Tracker) (m : Bool) (a : Context) (xs : Codes) :
    (link p t).Holds m origin full a xs ↔ ∃ b tail, Run m p a xs b tail ∧ t.Holds m origin full b tail := by
  unfold link
  split
  · rename_i q
    simp only [Tracker.Holds, List.mem_singleton, exists_eq_left, Whole]
    constructor
    · rintro ⟨b, h⟩
      cases h with
      | seq first last => exact ⟨_,_,first,_,last⟩
    · rintro ⟨_,_,first,_,last⟩
      exact ⟨_,Run.seq first last⟩
  · rename_i q seed
    simp only [Tracker.Holds, Pending.Holds, List.mem_singleton, exists_eq_left, or_false]
    constructor
    · rintro ⟨b,tail,h,rest⟩
      cases h with
      | seq first last => exact ⟨_,_,first,_,_,last,rest⟩
    · rintro ⟨_,_,first,_,_,last,rest⟩
      exact ⟨_,_,Run.seq first last,rest⟩
  · simp only [Tracker.Holds, Pending.Holds, List.mem_singleton, exists_eq_left, or_false]


theorem Look.compile_iff (p : Look) (next : Tracker) (m : Bool) (a : Context) (xs : Codes) :
    (p.compile next).Holds m origin full a xs ↔
      ∃ b tail, p.Matches m origin full a xs b tail ∧ next.Holds m origin full b tail := by
  induction p generalizing next a xs with
  | regular p => exact link_iff p next m a xs
  | alt p q ih jh =>
      simp only [compile, Tracker.Holds, ih, jh, Matches]
      constructor
      · rintro (⟨b,t,h,r⟩ | ⟨b,t,h,r⟩)
        · exact ⟨b,t,.inl h,r⟩
        · exact ⟨b,t,.inr h,r⟩
      · rintro ⟨b,t,(h | h),r⟩
        · exact .inl ⟨b,t,h,r⟩
        · exact .inr ⟨b,t,h,r⟩
  | seq p q ih jh =>
      simp only [compile, ih, jh, Matches]
      constructor
      · rintro ⟨c,r,left,b,t,right,finish⟩
        exact ⟨b,t,⟨c,r,left,right⟩,finish⟩
      · rintro ⟨b,t,⟨c,r,left,right⟩,finish⟩
        exact ⟨c,r,left,b,t,right,finish⟩
  | ahead positive p ih =>
      have probe : (p.compile anySuffix).Holds m origin full a xs ↔ ∃ b t, p.Matches m origin full a xs b t := by
        rw [ih]
        simp only [anySuffix_holds, and_true]
      simp only [compile, Tracker.Holds, Matches]
      have ok : (if positive then p.compile anySuffix else (p.compile anySuffix).negate).Holds
          m origin full a xs ↔ ((∃ z r, p.Matches m origin full a xs z r) ↔ positive = true) := by
        cases positive <;> simp [Tracker.Holds, probe]
      rw [ok]
      constructor
      · rintro ⟨h,rest⟩
        exact ⟨a,xs,⟨h,rfl,rfl⟩,rest⟩
      · rintro ⟨b,t,⟨h,rfl,rfl⟩,rest⟩
        exact ⟨h,rest⟩

  | behind positive p =>
      simp only [compile,Tracker.Holds,Matches,List.mem_singleton,exists_eq_left,Back.found_iff]
      constructor
      · rintro ⟨h,rest⟩
        exact ⟨a,xs,⟨h,rfl,rfl⟩,rest⟩
      · rintro ⟨b,t,⟨h,rfl,rfl⟩,rest⟩
        exact ⟨h,rest⟩

theorem Look.search_iff (p : Look) (m : Bool) (xs : Codes) :
    p.search.Holds m outside xs outside xs ↔ p.Hit m xs := by
  rw [search, link_iff]
  simp only [compile_iff, anySuffix_holds, and_true]
  constructor
  · rintro ⟨a,tail,skip,b,rest,run⟩
    obtain ⟨head, rfl, rfl⟩ := skip.suffix
    exact ⟨head,tail,b,rest,rfl,run⟩
  · rintro ⟨head,tail,b,rest,rfl,run⟩
    exact ⟨_,_,skip_run m outside head tail,b,rest,run⟩

theorem Look.testWith_iff (p : Look) (unicode multiline : Bool) (xs : Units) :
    p.testWith unicode multiline xs = true ↔ p.Hit multiline (decode unicode xs) := by
  rw [testWith, initialWith, Core.stream, Core.walk_iff]
  exact p.search_iff ..

theorem regular_test (p : Pattern) (unicode multiline : Bool) (xs : Units) :
    (Look.regular p).testWith unicode multiline xs = p.testWith unicode multiline xs := rfl


/- Stateful searches need to evaluate a probe at a cursor that may
   already be well inside the input. Pre-feed that exact prefix without
   consuming a single character of the expression itself. -/
def Tracker.prime (m : Bool) : Tracker → Context → Codes → Tracker
  | t, _, [] => t
  | t, a, u :: tail => (t.remember a (mark m u) u).prime m (mark m u) tail

theorem Tracker.prime_iff (t : Tracker) (m : Bool) (a : Context) (head tail : Codes) :
    (t.prime m a head).Holds m (cursor m a head) tail (cursor m a head) tail ↔
    t.Holds m a (head ++ tail) (cursor m a head) tail := by
  induction head generalizing t a with
  | nil => rfl
  | cons u xs ih =>
      rw [prime,show cursor m a (u :: xs) = cursor m (mark m u) xs from rfl,ih]
      exact t.remember_iff m a u (xs ++ tail) _ tail (by simp)

theorem Tracker.prime_basic (ps : List Pattern) (m : Bool) (a : Context) (head : Codes) :
    (Tracker.basic ps).prime m a head = .basic ps := by
  induction head generalizing a with
  | nil => rfl
  | cons u xs ih => exact ih (mark m u)


/- In an unanchored Boolean search a leading positive lookbehind
   may be consumed in advance. The end cursor remains the same. The
   position at which a match starts is not observed by this equivalence. -/
theorem Look.positive_behind_iff (m : Bool) (p : Pattern) (q : Look) (xs : Codes) :
    (Look.seq (.behind true p) q).Hit m xs ↔
      (Look.seq (.regular p) q).Hit m xs := by
  simp only [Hit,Matches,Back.found,back_iff,iff_true]
  constructor
  · rintro ⟨head,tail,b,rest,_,z,r,⟨⟨pre,start,eq,h⟩,rfl,rfl⟩,run⟩
    exact ⟨pre,start,b,rest,eq,_,_,h,run⟩
  · rintro ⟨head,tail,b,rest,eq,z,r,h,run⟩
    obtain ⟨taken, consumed, ctx⟩ := h.suffix
    have join : z = cursor m outside (head ++ taken) := by
      rw [ctx]; simp [cursor]
    refine ⟨head ++ taken,r,b,rest,by rw [eq,consumed,List.append_assoc],z,r,?_,run⟩
    exact ⟨⟨head,tail,eq,join ▸ h⟩,join.symm,rfl⟩

theorem Look.test_behind (unicode m : Bool) (p : Pattern) (q : Look) (xs : Units) :
    (Look.seq (.behind true p) q).testWith unicode m xs =
      (Look.seq (.regular p) q).testWith unicode m xs := by
  rw [Bool.eq_iff_iff,testWith_iff,testWith_iff,positive_behind_iff]

end ECMA.RegExp
