import NativeText

namespace ECMA.RegExp
open JSText

/- Regular-expression language for the core of
   ECMAScript 2025 §22.2. No backreferences, lookaround or stateful flags.
   A character is one UTF-16 unit or, with u, a decoded code point.
   In either case a lone surrogate is representable. -/
abbrev Codes := List Nat

structure Flags where
  unicode : Bool := false
  multiline : Bool := false
  dotAll : Bool := false
  ignoreCase : Bool := false
  deriving DecidableEq, Repr

inductive Class where
  | empty
  | range (lo hi : Nat)
  | union (left right : Class)
  | neg (arg : Class)
  deriving DecidableEq, Repr

def Class.any : Class := .neg .empty

def Class.accepts : Class → Nat → Bool
  | .empty, _ => false
  | .range lo hi, u => decide (lo ≤ u ∧ u ≤ hi)
  | .union p q, u => p.accepts u || q.accepts u
  | .neg p, u => !p.accepts u

def Class.cuts : Class → List Nat
  | .empty => []
  | .range lo hi => [lo, hi + 1]
  | .union p q => p.cuts ++ q.cuts
  | .neg p => p.cuts

def Class.single (k : Nat) : Class := .range k k

def Class.digit : Class := .range 48 57

def Class.word : Class :=
  .union digit (.union (.range 65 90) (.union (.single 95) (.range 97 122)))

def Class.terminator : Class :=
  .union (.range 10 10) (.union (.range 13 13) (.range 0x2028 0x2029))

/- The adjacent character carries two independent observations. At the
   outer edge of the input the line assertion succeeds and IsWordChar is
   false. The word class is [A-Za-z0-9_] after the optional
   Unicode ignore-case projection (see RegExpCase). -/
structure Context where
  edge : Bool
  word : Bool
  deriving DecidableEq, Repr

def outside : Context := ⟨true,false⟩

def mark (m : Bool) (u : Nat) : Context :=
  ⟨m && Class.terminator.accepts u, Class.word.accepts u⟩

def endHint (m : Bool) : Codes → Context
  | [] => outside
  | u :: _ => mark m u

def boundary (positive : Bool) (before after : Context) : Bool :=
  (before.word != after.word) == positive

def cursor (m : Bool) (a : Context) (xs : Codes) : Context :=
  xs.foldl (fun _ u => mark m u) a

inductive Pattern where
  | eps
  | begin
  | finish
  | wordBoundary (positive : Bool)
  | atom (cls : Class)
  | alt (left right : Pattern)
  | seq (first second : Pattern)
  | star (body : Pattern)
  deriving DecidableEq, Repr

def Pattern.skip : Pattern := .star (.atom Class.any)

def Pattern.search (p : Pattern) : Pattern := .seq skip (.seq p skip)

def Pattern.nullable : Pattern → Context → Context → Bool
  | .eps, _, _ => true
  | .begin, a, _ => a.edge
  | .finish, _, z => z.edge
  | .wordBoundary positive, a, z => boundary positive a z
  | .atom _, _, _ => false
  | .alt p q, a, z => p.nullable a z || q.nullable a z
  | .seq p q, a, z => p.nullable a z && q.nullable a z
  | .star _, _, _ => true

def Pattern.derive : Pattern → Context → Context → Nat → List Pattern
  | .atom cls, _, _, u => if cls.accepts u then [.eps] else []
  | .alt p q, a, z, u => p.derive a z u ++ q.derive a z u
  | .seq p q, a, z, u =>
      (p.derive a z u).map (fun e => .seq e q) ++
        if p.nullable a z then q.derive a z u else []
  | .star p, a, z, u => (p.derive a z u).map fun e => .seq e (.star p)
  | _, _, _, _ => []

def Pattern.cuts : Pattern → List Nat
  | .atom cls => cls.cuts
  | .alt p q | .seq p q => p.cuts ++ q.cuts
  | .star p => p.cuts
  | _ => []

end ECMA.RegExp
