import RegExpMatch

namespace ECMA.RegExp
open JSText

/- ECMA-262 (2025), §22.2.2.3, §22.2.2.4. A lookbehind checks
   its body backwards, starting at the current position. Sequence tries
   its right operand first, and an atom restores the previous code and
   context. The input arguments are suffixes of the same whole text.
   Anchors still refer to their original left and right neighbours.

   Only success is observed. Numbered captures are never read, and there
   is no backreference. Under these conditions the inverse relation of a
   forward match gives exactly the possible backwards matches. -/
inductive Back (m : Bool) : Pattern → Context → Codes → Context → Codes → Prop where
  | eps : Back m .eps a s a s
  | begin (ok : a.edge = true) : Back m .begin a s a s
  | finish (ok : (endHint m s).edge = true) : Back m .finish a s a s
  | wordBoundary (ok : boundary positive a (endHint m s) = true) :
      Back m (.wordBoundary positive) a s a s
  | atom (matched : cls.accepts u = true) : Back m (.atom cls) (mark m u) s a (u :: s)
  | left (run : Back m p b t a s) : Back m (.alt p q) b t a s
  | right (run : Back m q b t a s) : Back m (.alt p q) b t a s
  | seq (last : Back m q c r b t) (first : Back m p b t a s) : Back m (.seq p q) c r a s
  | stop : Back m (.star p) a s a s
  | more (last : Back m p c r b t) (progress : r.length < t.length)
      (rest : Back m (.star p) b t a s) : Back m (.star p) c r a s

variable {m : Bool} {p : Pattern} {a b c : Context} {s t r : Codes}

theorem Back.push (tail : Back m (.star p) c r b t) (first : Back m p b t a s)
    (progress : t.length < s.length) : Back m (.star p) c r a s := by
  generalize eq : Pattern.star p = q at tail
  induction tail with
  | stop =>
      cases eq
      exact .more first progress .stop
  | more last le _ _ ih =>
      cases eq
      exact .more last le (ih first progress rfl)
  | _ => contradiction

theorem Run.push (head : Run m (.star p) a s b t) (last : Run m p b t c r)
    (progress : r.length < t.length) : Run m (.star p) a s c r := by
  generalize eq : Pattern.star p = q at head
  induction head with
  | stop =>
      cases eq
      exact .more last progress .stop
  | more first le _ _ ih =>
      cases eq
      exact .more first le (ih last progress rfl)
  | _ => contradiction

theorem back_iff (m : Bool) (p : Pattern) (a b : Context) (s t : Codes) :
    Back m p b t a s ↔ Run m p a s b t := by
  constructor
  · intro h
    induction h with
    | eps => exact .eps
    | begin ok => exact .begin ok
    | finish ok => exact .finish ok
    | wordBoundary ok => exact .wordBoundary ok
    | atom ok => exact .atom ok
    | left _ ih => exact .left ih
    | right _ ih => exact .right ih
    | seq _ _ last first => exact .seq first last
    | stop => exact .stop
    | more _ le _ last ih => exact ih.push last le
  · intro h
    induction h with
    | eps => exact .eps
    | begin ok => exact .begin ok
    | finish ok => exact .finish ok
    | wordBoundary ok => exact .wordBoundary ok
    | atom ok => exact .atom ok
    | left _ ih => exact .left ih
    | right _ ih => exact .right ih
    | seq _ _ first last => exact .seq last first
    | stop => exact .stop
    | more _ le _ first ih => exact ih.push first le

def Back.found (m : Bool) (p : Pattern) (origin : Context) (full : Codes)
    (a : Context) (xs : Codes) : Prop :=
  ∃ head start, full = head ++ start ∧ Back m p a xs (cursor m origin head) start

theorem Back.found_iff (m : Bool) (p : Pattern) (origin : Context) (full : Codes)
    (a : Context) (xs : Codes) :
    Back.found m p origin full a xs ↔ Run m (.seq .skip p) origin full a xs := by
  simp only [found,back_iff]
  constructor
  · rintro ⟨head,start,rfl,h⟩
    exact .seq (skip_run m origin head start) h
  · intro h
    cases h with
    | seq pre last =>
        obtain ⟨head, rfl, rfl⟩ := pre.suffix
        exact ⟨head,_,rfl,last⟩

end ECMA.RegExp
