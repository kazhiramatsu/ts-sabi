import RegExpMatch

namespace ECMA.RegExp.Index
open JSText

/- Ordered alternatives and quantifier preference are visible through
   lastIndex even though they disappear from the Boolean language.
   Mandatory copies in a bounded repeat are ordinary concatenations.
   The optional tail must reject a zero-width repetition before trying the
   next alternative, just as RepeatMatcher does when its minimum is zero. -/
inductive Plan where
  | eps
  | begin
  | finish
  | wordBoundary (positive : Bool)
  | atom (cls : Class)
  | alt (left right : Plan)
  | seq (first second : Plan)
  | many (greedy : Bool) (body : Plan)
  | atMost (greedy : Bool) (count : Nat) (body : Plan)
  deriving DecidableEq, Repr

def bounded (p : Pattern) : Nat → Pattern
  | 0 => .eps
  | n + 1 => .alt (.seq p (bounded p n)) .eps

def Plan.erase : Plan → Pattern
  | .eps => .eps
  | .begin => .begin
  | .finish => .finish
  | .wordBoundary positive => .wordBoundary positive
  | .atom cls => .atom cls
  | .alt p q => .alt p.erase q.erase
  | .seq p q => .seq p.erase q.erase
  | .many _ p => .star p.erase
  | .atMost _ n p => bounded p.erase n

@[ext] structure Pos where
  start : Context
  tail : Codes
  deriving DecidableEq, Repr

def Pos.next (m : Bool) (u : Nat) (xs : Codes) : Pos := ⟨mark m u, xs⟩

-- Each list is in ECMAScript backtracking order. Equal ending positions
-- have identical future behavior since the model exposes no captures.
def prefer (greedy : Bool) (more : List Pos) (now : Pos) : List Pos :=
  if greedy then more ++ [now] else now :: more

def repeatAt (step : Pos → List Pos) (greedy : Bool) : Nat → Pos → List Pos
  | 0, s => [s]
  | n + 1, s =>
      let next := (step s).filter fun t => t.tail.length < s.tail.length
      prefer greedy (next.flatMap (repeatAt step greedy n)) s

def Plan.ends (m : Bool) : Plan → Pos → List Pos
  | .eps, s => [s]
  | .begin, s => if s.start.edge then [s] else []
  | .finish, s => if (endHint m s.tail).edge then [s] else []
  | .wordBoundary positive, s =>
      if boundary positive s.start (endHint m s.tail) then [s] else []
  | .atom cls, ⟨_, u :: tail⟩ => if cls.accepts u then [.next m u tail] else []
  | .atom _, ⟨_, []⟩ => []
  | .alt p q, s => p.ends m s ++ q.ends m s
  | .seq p q, s => (p.ends m s).flatMap (q.ends m)
  | .many greedy p, s => repeatAt (p.ends m) greedy s.tail.length s
  | .atMost greedy n p, s => repeatAt (p.ends m) greedy n s

def Matches (m : Bool) (p : Pattern) (s t : Pos) : Prop :=
  Run m p s.start s.tail t.start t.tail

variable {m g : Bool} {p : Pattern} {s t : Pos} {step : Pos → List Pos}

theorem repeatAt_succ (step : Pos → List Pos) (g : Bool) (n : Nat) (s t : Pos) :
    t ∈ repeatAt step g (n+1) s ↔
      t = s ∨ ∃ middle ∈ step s, middle.tail.length < s.tail.length ∧
        t ∈ repeatAt step g n middle := by
  rw [repeatAt]
  cases g <;> simp [prefer, List.mem_flatMap, and_assoc, or_comm]

theorem repeatAt_mono (n : Nat) (member : t ∈ repeatAt step g n s) :
    t ∈ repeatAt step g (n + 1) s := by
  induction n generalizing s with
  | zero =>
      rw [repeatAt_succ]
      exact .inl (List.mem_singleton.mp member)
  | succ n ih =>
      rw [repeatAt_succ] at member ⊢
      rcases member with eq | ⟨mid, first, lt, rest⟩
      · exact .inl eq
      · exact .inr ⟨mid, first, lt, ih rest⟩

theorem Matches.seq (left : Matches m p s t) {q : Pattern} {r : Pos}
    (right : Matches m q t r) : Matches m (.seq p q) s r := Run.seq left right

theorem Matches.unchanged (h : Matches m p s t) (le : s.tail.length ≤ t.tail.length) : s = t :=
  Pos.ext (Run.unchanged h le).1 (Run.unchanged h le).2


theorem eps_iff : Matches m .eps s t ↔ t = s := by
  constructor
  · intro h; cases s; cases t; cases h; rfl
  · rintro rfl; exact Run.eps

theorem alt_iff {q : Pattern} :
    Matches m (.alt p q) s t ↔ Matches m p s t ∨ Matches m q s t := by
  constructor
  · intro h
    cases h with
    | left l => exact .inl l
    | right r => exact .inr r
  · rintro (l | r)
    · exact Run.left l
    · exact Run.right r

theorem seq_iff {q : Pattern} :
    Matches m (.seq p q) s t ↔ ∃ mid, Matches m p s mid ∧ Matches m q mid t := by
  constructor
  · intro h
    cases h with
    | @seq _ _ _ a tail _ _ _ first second => exact ⟨⟨a,tail⟩, first, second⟩
  · rintro ⟨_, l, r⟩; exact l.seq r

theorem star_iff :
    Matches m (.star p) s t ↔
      t = s ∨ ∃ mid, Matches m p s mid ∧ mid.tail.length < s.tail.length ∧
        Matches m (.star p) mid t := by
  constructor
  · intro h
    cases s; cases t
    cases h with
    | stop => exact .inl rfl
    | @more _ _ _ a tail _ _ first lt rest => exact .inr ⟨⟨a, tail⟩, first, lt, rest⟩
  · rintro (rfl | ⟨_, first, lt, rest⟩)
    · exact Run.stop
    · exact Run.more first lt rest

theorem repeat_bounded (stepOk : ∀ a b, b ∈ step a ↔ Matches m p a b) (n : Nat) (s t : Pos) :
    t ∈ repeatAt step g n s ↔ Matches m (bounded p n) s t := by
  induction n generalizing s with
  | zero => exact List.mem_singleton.trans eps_iff.symm
  | succ n ih =>
      rw [repeatAt_succ, bounded, alt_iff, eps_iff, seq_iff]
      constructor
      · rintro (eq | ⟨mid, first, _, rest⟩)
        · exact .inr eq
        · exact .inl ⟨mid, (stepOk _ _).mp first, (ih _).mp rest⟩
      · rintro (⟨mid, first, rest⟩ | eq)
        · by_cases lt : mid.tail.length < s.tail.length
          · exact .inr ⟨mid, (stepOk _ _).mpr first, lt, (ih _).mpr rest⟩
          · obtain rfl := first.unchanged (Nat.le_of_not_gt lt)
            exact (repeatAt_succ ..).mp (repeatAt_mono n ((ih _).mpr rest))
        · exact .inl eq

theorem repeat_many (stepOk : ∀ a b, b ∈ step a ↔ Matches m p a b) (n : Nat) (s t : Pos)
    (enough : s.tail.length ≤ n) :
    t ∈ repeatAt step g n s ↔ Matches m (.star p) s t := by
  induction n generalizing s with
  | zero =>
      rw [repeatAt, List.mem_singleton, star_iff]
      constructor
      · exact Or.inl
      · rintro (eq | ⟨mid, _, lt, _⟩)
        · exact eq
        · omega
  | succ n ih =>
      rw [repeatAt_succ, star_iff]
      constructor
      · rintro (eq | ⟨mid, first, lt, rest⟩)
        · exact .inl eq
        · exact .inr ⟨mid, (stepOk _ _).mp first, lt, (ih _ (by omega)).mp rest⟩
      · rintro (eq | ⟨mid, first, lt, rest⟩)
        · exact .inl eq
        · exact .inr ⟨mid, (stepOk _ _).mpr first, lt, (ih _ (by omega)).mpr rest⟩


theorem Plan.ends_iff (plan : Plan) (m : Bool) (s t : Pos) :
    t ∈ plan.ends m s ↔ Matches m plan.erase s t := by
  induction plan generalizing s t with
  | eps => exact List.mem_singleton.trans eps_iff.symm
  | begin =>
      rw [ends, erase]
      constructor
      · split
        · rename_i ok
          intro h
          obtain rfl := List.mem_singleton.mp h
          exact Run.begin ok
        · simp
      · intro h
        cases s; cases t
        cases h with
        | begin ok => simp; exact ok
  | wordBoundary positive =>
      rw [ends, erase]
      constructor
      · split
        · rename_i ok
          intro h
          obtain rfl := List.mem_singleton.mp h
          exact Run.wordBoundary ok
        · simp
      · intro h
        cases s; cases t
        cases h with
        | wordBoundary ok => simp [ok]
  | finish =>
      rw [ends, erase]
      constructor
      · split
        · rename_i ok
          intro h
          obtain rfl := List.mem_singleton.mp h
          exact Run.finish ok
        · simp
      · intro h
        cases s; cases t
        cases h with
        | finish ok => simp [ok]
  | atom cls =>
      cases s with
      | mk start tail =>
          cases t
          cases tail with
          | nil =>
              constructor
              · simp [ends]
              · intro h; cases h
          | cons u xs =>
              rw [ends, erase]
              constructor
              · split
                · rename_i ok
                  intro h
                  have eq := List.mem_singleton.mp h
                  cases eq
                  exact Run.atom ok
                · simp
              · intro h
                cases h with
                | atom ok => cases m <;> simp [ok, Pos.next, mark]
  | alt p q ih jh => rw [ends, erase, alt_iff, List.mem_append, ih, jh]
  | seq p q ih jh => simp only [ends, erase, seq_iff, List.mem_flatMap, ih, jh]
  | many greedy p ih => exact repeat_many ih _ s t (Nat.le_refl _)
  | atMost greedy n p ih => exact repeat_bounded ih n s t

end ECMA.RegExp.Index
