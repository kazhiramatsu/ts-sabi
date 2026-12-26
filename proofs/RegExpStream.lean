import RegExpSurrogate

namespace ECMA.RegExp
open JSText

/- The product always consumes one UTF-16 unit on both sides. A Unicode
   matcher can buffer a high surrogate. Canonicalizing it is justified by
   the projected cuts for its current residuals, including the singleton
   cut of each high-surrogate row that straddles a character boundary. -/
structure State where
  core : Core
  unicode : Bool
  pending : Option UInt16
  deriving DecidableEq, Repr

def Core.lift (c : Core) (unicode : Bool) : State := ⟨c, unicode, none⟩

def Core.feed (c : Core) (unicode : Bool) (u : UInt16) : State :=
  if unicode && highSurrogate u.toNat then
    ⟨c, unicode, some (canonical (utfCuts c.cuts) u)⟩
  else (c.step u.toNat).lift unicode

def State.flush (s : State) : Core :=
  match s.pending with
  | none => s.core
  | some u => s.core.step u.toNat

def State.step (s : State) (u : UInt16) : State :=
  match s.pending with
  | none => s.core.feed s.unicode u
  | some h =>
      if s.unicode && highSurrogate h.toNat && lowSurrogate u.toNat then
        (s.core.step (combine h.toNat u.toNat)).lift s.unicode
      else s.flush.feed s.unicode u

def State.accept (s : State) : Bool := s.flush.accept

def State.walk (s : State) (xs : Units) : State := xs.foldl step s

def State.cuts (s : State) : List Nat :=
  match s.pending with
  | none => if s.unicode then utfCuts s.core.cuts else s.core.cuts
  | some _ => utfCuts s.core.cuts ++ utfCuts s.flush.cuts

theorem Core.feed_congr (c : Core) (unicode : Bool) {u v : UInt16}
    (h : SameCell u.toNat v.toNat (utfCuts c.cuts)) : c.feed unicode u = c.feed unicode v := by
  rw [feed, feed, h.high, canonical_congr h, c.step_congr h.bmp]

theorem State.step_congr (s : State) {u v : UInt16}
    (h : SameCell u.toNat v.toNat s.cuts) : s.step u = s.step v := by
  rw [cuts] at h
  rw [step, step]
  cases he : s.pending with
  | none =>
      rw [he] at h
      cases hu : s.unicode with
      | false =>
          rw [hu] at h
          change SameCell _ _ s.core.cuts at h
          simp [Core.feed, s.core.step_congr h]
      | true =>
          rw [hu] at h
          exact s.core.feed_congr true h
  | some x =>
      rw [he] at h
      change SameCell _ _ (utfCuts s.core.cuts ++ utfCuts s.flush.cuts) at h
      simp only [h.left.low]
      split
      · rename_i paired
        have high := (Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp paired).1
        have low := ((Bool.and_eq_true ..).mp paired).2
        rw [← h.left.low] at low
        have self : SameCell x.toNat x.toNat (utfCuts s.core.cuts) := fun _ _ => Iff.rfl
        rw [s.core.step_congr (self.combined h.left high.2 low)]
      · exact s.flush.feed_congr _ h.right

theorem Core.feed_flush (c : Core) (unicode : Bool) (u : UInt16) :
    (c.feed unicode u).flush = c.step u.toNat := by
  rw [feed]
  split
  · exact (c.step_congr (canonical_cell u (utfCuts c.cuts)).2.bmp).symm
  · rfl

theorem Core.feed_pair (c : Core) (unicode : Bool) (u v : UInt16)
    (paired : (unicode && highSurrogate u.toNat && lowSurrogate v.toNat) = true) :
    (c.feed unicode u).step v = (c.step (combine u.toNat v.toNat)).lift unicode := by
  obtain ⟨start, low⟩ := (Bool.and_eq_true ..).mp paired
  have high := ((Bool.and_eq_true ..).mp start).2
  have canon := (canonical_cell u (utfCuts c.cuts)).2
  have self : SameCell v.toNat v.toNat (utfCuts c.cuts) := fun _ _ => Iff.rfl
  rw [feed, ite_eq_left start]
  simp only [State.step, ← canon.high, paired, ite_true]
  rw [c.step_congr (canon.combined self high low)]

theorem Core.feed_single (c : Core) (unicode : Bool) (u v : UInt16)
    (single : ¬(unicode && highSurrogate u.toNat && lowSurrogate v.toNat) = true) :
    (c.feed unicode u).step v = (c.step u.toNat).feed unicode v := by
  have flush := c.feed_flush unicode u
  rw [feed] at flush ⊢
  split
  · rename_i start
    rw [ite_eq_left start] at flush
    have canon := (canonical_cell u (utfCuts c.cuts)).2
    simp only [State.step, ← canon.high, ite_eq_right single, flush]
  · rfl


theorem Core.stream (c : Core) (unicode : Bool) (xs : Units) :
    ((c.lift unicode).walk xs).accept = (c.walk (decode unicode xs)).accept := by
  match xs with
  | [] => rfl
  | [u] =>
      change (c.feed unicode u).flush.accept = (c.step u.toNat).accept
      rw [feed_flush]
  | u :: v :: tail =>
      change (((c.feed unicode u).step v).walk tail).accept =
        (c.walk (decode unicode (u :: v :: tail))).accept
      rw [decode]
      split
      · rename_i paired
        rw [feed_pair c unicode u v paired]
        exact (c.step (combine u.toNat v.toNat)).stream unicode tail
      · rename_i single
        rw [feed_single c unicode u v single]
        exact (c.step u.toNat).stream unicode (v :: tail)
termination_by structural xs

def Pattern.initialWith (p : Pattern) (unicode multiline : Bool) : State :=
  (p.core multiline).lift unicode

def Pattern.initial (p : Pattern) : State := p.initialWith false false

def Pattern.testWith (p : Pattern) (unicode multiline : Bool) (xs : Units) : Bool :=
  ((p.initialWith unicode multiline).walk xs).accept

def Pattern.test (p : Pattern) (xs : Units) : Bool := p.testWith false false xs

theorem Pattern.testWith_iff (p : Pattern) (unicode multiline : Bool) (xs : Units) :
    p.testWith unicode multiline xs = true ↔ Hit multiline p (decode unicode xs) := by
  rw [testWith, initialWith, Core.stream]
  exact p.testCodes_iff multiline _

theorem Pattern.test_iff (p : Pattern) (xs : Units) :
    p.test xs = true ↔ Hit false p (xs.map UInt16.toNat) := by
  rw [test, testWith_iff, decode_plain]

end ECMA.RegExp
