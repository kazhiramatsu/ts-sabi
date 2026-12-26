import RegExpSyntax

namespace ECMA.RegExp
open JSText

/- Relational matching semantics. The context remembers whether the
   previous character was a line terminator or a word character. A run
   leaves an unconsumed suffix. Repetition cannot
   recurse after matching the empty string, as in RepeatMatcher. Only the
   Boolean result of test is observed, so either successful alternative suffices. -/
inductive Run (m : Bool) : Pattern → Context → Codes → Context → Codes → Prop where
  | eps : Run m .eps a s a s
  | begin (ok : a.edge = true) : Run m .begin a s a s
  | finish (ok : (endHint m s).edge = true) : Run m .finish a s a s
  | wordBoundary (ok : boundary positive a (endHint m s) = true) :
      Run m (.wordBoundary positive) a s a s
  | atom (matched : cls.accepts u = true) : Run m (.atom cls) a (u :: s) (mark m u) s
  | left (run : Run m p a s b t) : Run m (.alt p q) a s b t
  | right (run : Run m q a s b t) : Run m (.alt p q) a s b t
  | seq (first : Run m p a s b t) (second : Run m q b t c r) : Run m (.seq p q) a s c r
  | stop : Run m (.star p) a s a s
  | more (first : Run m p a s b t) (progress : t.length < s.length)
      (rest : Run m (.star p) b t c r) : Run m (.star p) a s c r

def Whole (m : Bool) (p : Pattern) (a : Context) (s : Codes) : Prop := ∃ b, Run m p a s b []

def Hit (m : Bool) (p : Pattern) (s : Codes) : Prop :=
  ∃ (before tail : Codes) (b : Context) (after : Codes), s = before ++ tail ∧ Run m p (cursor m outside before) tail b after

variable {m : Bool} {p q : Pattern} {a b : Context} {s t : Codes}

theorem Run.suffix (run : Run m p a s b t) :
    ∃ head : Codes, s = head ++ t ∧ b = cursor m a head := by
  induction run with
  | eps | begin | finish | wordBoundary | stop => exact ⟨[], rfl, rfl⟩
  | @atom _ _ u _ _ => exact ⟨[u], rfl, rfl⟩
  | left _ ih | right _ ih => exact ih
  | seq _ _ ih jh | more _ _ _ ih jh =>
      obtain ⟨x, rfl, rfl⟩ := ih
      obtain ⟨y, rfl, rfl⟩ := jh
      exact ⟨x ++ y, by simp, by simp [cursor]⟩

theorem Run.le (run : Run m p a s b t) : t.length ≤ s.length := by
  obtain ⟨x, rfl, _⟩ := run.suffix
  simp

theorem Run.unchanged (run : Run m p a s b t) (h : s.length ≤ t.length) : a = b ∧ s = t := by
  obtain ⟨x, rfl, rfl⟩ := run.suffix
  cases x <;> simp [cursor] at h ⊢ <;> omega

theorem run_nullable (m : Bool) (p : Pattern) (a : Context) (s : Codes) :
    Run m p a s a s ↔ p.nullable a (endHint m s) = true := by
  induction p with
  | eps => exact ⟨fun _ => rfl, fun _ => .eps⟩
  | begin =>
      constructor
      · intro h; cases h with | begin valid => exact valid
      · exact fun valid => .begin valid
  | finish =>
      constructor
      · intro h
        cases h with | finish valid => exact valid
      · exact fun valid => .finish valid
  | wordBoundary _ =>
      constructor
      · intro h; cases h with | wordBoundary valid => exact valid
      · exact fun valid => .wordBoundary valid
  | atom _ =>
      constructor
      · intro h
        cases h
      · simp [Pattern.nullable]
  | alt p q ih jh =>
      rw [Pattern.nullable, Bool.or_eq_true, ← ih, ← jh]
      constructor
      · intro h; cases h with
        | left l => exact .inl l
        | right r => exact .inr r
      · rintro (l | r)
        · exact .left l
        · exact .right r
  | seq p q ih jh =>
      rw [Pattern.nullable, Bool.and_eq_true, ← ih, ← jh]
      constructor
      · intro h
        cases h with
        | seq l r =>
            obtain ⟨rfl, rfl⟩ := l.unchanged r.le
            exact ⟨l, r⟩
      · exact fun ⟨l,r⟩ => .seq l r
  | star => exact ⟨fun _ => rfl, fun _ => .stop⟩


theorem skip_run (m : Bool) (a : Context) (head tail : Codes) :
    Run m Pattern.skip a (head ++ tail) (cursor m a head) tail := by
  induction head generalizing a with
  | nil => exact .stop
  | cons u xs ih =>
      exact .more (.atom rfl) (by simp) (ih (mark m u))

theorem hit_iff (m : Bool) (p : Pattern) (s : Codes) : Hit m p s ↔ Whole m p.search outside s := by
  constructor
  · rintro ⟨head, tail, b, rest, rfl, h⟩
    have suffixRun := skip_run m b rest []
    rw [List.append_nil] at suffixRun
    exact ⟨_, .seq (skip_run m outside head tail) (.seq h suffixRun)⟩
  · rintro ⟨b, run⟩
    cases run with
    | seq skip run =>
        cases run with
        | seq middle _ =>
            obtain ⟨head, rfl, rfl⟩ := skip.suffix
            exact ⟨head, _, _, _, rfl, middle⟩

end ECMA.RegExp
