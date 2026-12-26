import RegExpIndexOrder
import RegExpLook

namespace ECMA.RegExp.Index
open JSText

/- Preserve priority in the consuming expressions. The presence of a
   match is sufficient *inside* lookahead, since no captures or
   backreferences are observable. Lookahead starts at the current position
   and retains its left context for anchors and word-boundary checks. -/
inductive Ordered where
  | plain (p : Plan)
  | seq (first second : Ordered)
  | alt (left right : Ordered)
  | ahead (positive : Bool) (body : Look)
  | behind (positive : Bool) (body : Pattern)
  deriving DecidableEq, Repr

def Ordered.erase : Ordered → Look
  | .plain p => .regular p.erase
  | .seq p q => .seq p.erase q.erase
  | .alt p q => .alt p.erase q.erase
  | .ahead positive p => .ahead positive p

  | .behind positive p => .behind positive p

def Pos.Valid (m : Bool) (full : Codes) (s : Pos) : Prop :=
  ∃ head, full = head ++ s.tail ∧ s.start = cursor m outside head

theorem Pos.Valid.advance {m : Bool} {full : Codes} {s t : Pos}
    (ok : s.Valid m full) (step : ∃ head, s.tail = head ++ t.tail ∧
      t.start = cursor m s.start head) : t.Valid m full := by
  obtain ⟨xs,h,ha⟩ := ok
  obtain ⟨ys,h',hb⟩ := step
  exact ⟨xs ++ ys, by rw [h,h',List.append_assoc], by rw [hb,ha]; simp [cursor]⟩

def probe (p : Look) (m : Bool) (full : Codes) (s : Pos) : Bool :=
  let head := full.take (full.length - s.tail.length)
  let tracker := (p.compile anySuffix).prime m outside head
  (Core.walk ⟨s.start,.regular tracker,m⟩ s.tail).accept

def Ordered.ends (m : Bool) (full : Codes) : Ordered → Pos → List Pos
  | .plain p, s => p.ends m s
  | .seq p q, s => (p.ends m full s).flatMap (q.ends m full)
  | .alt p q, s => p.ends m full s ++ q.ends m full s
  | .ahead positive p, s => if probe p m full s == positive then [s] else []
  | .behind positive p, s => if probe (.behind true p) m full s == positive then [s] else []

def Path (m : Bool) (full : Codes) (p : Look) (s t : Pos) : Prop :=
  p.Matches m outside full s.start s.tail t.start t.tail

theorem probe_iff (p : Look) (m : Bool) (full : Codes) (s : Pos) (ok : s.Valid m full) :
    probe p m full s = true ↔ ∃ b tail, p.Matches m outside full s.start s.tail b tail := by
  obtain ⟨head,rfl,ctx⟩ := ok
  simp only [probe,List.length_append,Nat.add_sub_cancel,List.take_left,ctx,Core.walk_iff,Engine.Holds]
  rw [Tracker.prime_iff]
  simp only [Look.compile_iff, anySuffix_holds, and_true]

theorem probe_behind (p : Pattern) (m : Bool) (full : Codes) (s : Pos) (ok : s.Valid m full) :
    probe (.behind true p) m full s = true ↔ Back.found m p outside full s.start s.tail := by
  simp [probe_iff _ _ _ _ ok,Look.Matches]

theorem Path.suffix {m : Bool} {full : Codes} {p : Look} {s t : Pos} (h : Path m full p s t) :
    ∃ head, s.tail = head ++ t.tail ∧ t.start = cursor m s.start head := by
  induction p generalizing s t with
  | regular p => exact Run.suffix h
  | alt p q ih jh => exact Or.elim h ih jh
  | seq p q ih jh =>
      rw [Path, Look.Matches] at h
      obtain ⟨z,r,first,second⟩ := h
      obtain ⟨xs,left,mid⟩ := ih (s := s) (t := ⟨z,r⟩) first
      obtain ⟨ys,right,last⟩ := jh (s := ⟨z,r⟩) (t := t) second
      refine ⟨xs ++ ys,?_,?_⟩
      · rw [left,right,List.append_assoc]
      · rw [last, mid]
        simp [cursor]
  | ahead positive body ih | behind positive body =>
      rw [Path, Look.Matches] at h
      exact ⟨[], h.2.2, h.2.1.symm⟩


theorem assertion_iff (value positive : Bool) (s t : Pos) :
    t ∈ (if value == positive then [s] else []) ↔
      (value = true ↔ positive = true) ∧ s.start = t.start ∧ s.tail = t.tail := by
  rw [← check_polarity]
  split
  · rename_i ok
    rw [List.mem_singleton]
    exact ⟨by rintro rfl; exact ⟨ok,rfl,rfl⟩, fun h => (Pos.ext h.2.1 h.2.2).symm⟩
  · rename_i miss
    constructor
    · simp
    · exact fun h => False.elim (miss h.1)

theorem Ordered.ends_iff (p : Ordered) (m : Bool) (full : Codes) (s t : Pos)
    (ok : s.Valid m full) :
    t ∈ p.ends m full s ↔ Path m full p.erase s t := by
  induction p generalizing s t with
  | plain plan => exact plan.ends_iff m s t
  | alt p q ih jh => rw [ends, List.mem_append, ih s t ok, jh s t ok]; rfl
  | seq p q ih jh =>
      simp only [ends, List.mem_flatMap, erase, Path, Look.Matches]
      constructor
      · rintro ⟨mid, first, last⟩
        have run := (ih s mid ok).mp first
        exact ⟨mid.start,mid.tail,run,(jh mid t (ok.advance run.suffix)).mp last⟩
      · rintro ⟨a,tail,first,last⟩
        have run : Path m full p.erase s ⟨a,tail⟩ := first
        exact ⟨⟨a,tail⟩,(ih _ _ ok).mpr run,(jh _ _ (ok.advance run.suffix)).mpr last⟩
  | ahead positive body =>
      rw [ends, erase, Path, Look.Matches, ← probe_iff _ _ _ _ ok]
      exact assertion_iff ..
  | behind positive body =>
      rw [ends, erase, Path, Look.Matches, ← probe_behind _ _ _ _ ok]
      exact assertion_iff ..

end ECMA.RegExp.Index
