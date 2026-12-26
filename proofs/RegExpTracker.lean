import RegExpDerivative

namespace ECMA.RegExp
open JSText

/- Search states for regular assertions. Each pending child represents a
   suffix that started at a successful split. Every step advances all such
   children on the same next character, keeping only distinct states. No
   input lookahead bound or sample cutoff is used. -/
mutual
  inductive Tracker where
    | basic (ps : List Pattern)
    | behind (positive : Bool) (ps : List Pattern)
    | constant (value : Bool)
    | both (p q : Tracker)
    | either (p q : Tracker)
    | negate (p : Tracker)
    | split (prefixes : List Pattern) (seed : Tracker) (active : Pending)
    deriving DecidableEq, Repr

  inductive Pending where
    | nil
    | cons (first : Tracker) (rest : Pending)
    deriving DecidableEq, Repr
end

def ready (ps : List Pattern) (a z : Context) : Bool :=
  ps.any fun p => p.nullable a z

def advance (ps : List Pattern) (a z : Context) (u : Nat) : List Pattern :=
  (ps.flatMap fun p => p.derive a z u).eraseDups

-- A negative assertion may still succeed when its sublanguage dies.
-- Prune only the constructors whose impossibility is directly provable.
def Tracker.dead : Tracker → Bool
  | .basic ps => ps.isEmpty
  | .constant b => !b
  | .both p q => p.dead || q.dead
  | .either p q => p.dead && q.dead
  | .split [] _ .nil => true
  | _ => false

def Pending.insertUnique (t : Tracker) : Pending → Pending
  | .nil => .cons t .nil
  | .cons h tail =>
      if t = h then .cons h tail else .cons h (tail.insertUnique t)

def Pending.insert (t : Tracker) (active : Pending) : Pending :=
  if t.dead then active else active.insertUnique t

/- A split continuation can contain lookbehind long before it is started.
   Advance those left-context recognizers on every character, while leaving
   the rightward expressions dormant. For example, in a(?<=a)b the 'a'
   is consumed before (?<=a) is reached. This traversal also reaches any
   nested lookahead that asks about the earlier prefix. -/
mutual
  def Tracker.remember (a z : Context) (u : Nat) : Tracker → Tracker
    | .basic ps => .basic ps
    | .behind positive ps => .behind positive (advance ps a z u)
    | .constant b => .constant b
    | .both p q => .both (p.remember a z u) (q.remember a z u)
    | .either p q => .either (p.remember a z u) (q.remember a z u)
    | .negate p => .negate (p.remember a z u)
    | .split ps seed active => .split ps (seed.remember a z u) (active.remember a z u)

  def Pending.remember (a z : Context) (u : Nat) : Pending → Pending
    | .nil => .nil
    | .cons h tail => .cons (h.remember a z u) (tail.remember a z u)
end

mutual
  def Tracker.step (a z : Context) (u : Nat) : Tracker → Tracker
    | .basic ps => .basic (advance ps a z u)
    | .behind positive ps => .constant (ready ps a z == positive)
    | .constant b => .constant b
    | .both p q => .both (p.step a z u) (q.step a z u)
    | .either p q => .either (p.step a z u) (q.step a z u)
    | .negate p => .negate (p.step a z u)
    | .split ps seed active =>
        let next := active.step a z u
        .split (advance ps a z u) (seed.remember a z u)
          (if ready ps a z then next.insert (seed.step a z u) else next)

  def Pending.step (a z : Context) (u : Nat) : Pending → Pending
    | .nil => .nil
    | .cons h tail => (tail.step a z u).insert (h.step a z u)
end

mutual
  def Tracker.accept (a : Context) : Tracker → Bool
    | .basic ps => ready ps a outside
    | .behind positive ps => ready ps a outside == positive
    | .constant b => b
    | .both p q => p.accept a && q.accept a
    | .either p q => p.accept a || q.accept a
    | .negate p => !p.accept a
    | .split ps seed active => (ready ps a outside && seed.accept a) || active.accept a

  def Pending.accept (a : Context) : Pending → Bool
    | .nil => false
    | .cons h tail => h.accept a || tail.accept a
end

mutual
  def Tracker.cuts : Tracker → List Nat
    | .basic ps | .behind _ ps => ps.flatMap Pattern.cuts
    | .constant _ => []
    | .both p q | .either p q => p.cuts ++ q.cuts
    | .negate p => p.cuts
    | .split ps seed active => ps.flatMap Pattern.cuts ++ seed.cuts ++ active.cuts

  def Pending.cuts : Pending → List Nat
    | .nil => []
    | .cons h tail => h.cuts ++ tail.cuts
end

/- `origin, full` describe the original input while `a, xs` describe
   the current suffix. A lookbehind succeeds exactly when a match
   starting from the origin finishes at the current position. Its
   initial language is a skip of arbitrary length followed by its body. -/
mutual
  def Tracker.Holds (m : Bool) (origin : Context) (full : Codes) :
      Tracker → Context → Codes → Prop
    | .basic ps, a, xs => ∃ p ∈ ps, Whole m p a xs
    | .behind positive ps, a, xs => (∃ p ∈ ps, Run m p origin full a xs) ↔ positive = true
    | .constant b, _, _ => b = true
    | .both p q, a, xs => p.Holds m origin full a xs ∧ q.Holds m origin full a xs
    | .either p q, a, xs => p.Holds m origin full a xs ∨ q.Holds m origin full a xs
    | .negate p, a, xs => ¬p.Holds m origin full a xs
    | .split ps seed active, a, xs =>
        (∃ p ∈ ps, ∃ b tail, Run m p a xs b tail ∧ seed.Holds m origin full b tail) ∨
          active.Holds m origin full a xs

  def Pending.Holds (m : Bool) (origin : Context) (full : Codes) :
      Pending → Context → Codes → Prop
    | .nil, _, _ => False
    | .cons h tail, a, xs => h.Holds m origin full a xs ∨ tail.Holds m origin full a xs
end

end ECMA.RegExp
