import RegExpFold

namespace ECMA.RegExp
open JSText

namespace Reader

/- Expand counted repetition into concatenation, ordered choice and star.
   Keep track of the expanded syntax size so a compact nested count cannot
   force unbounded allocation while parsing. Nothing is silently truncated. -/
structure Term where
  pattern : Pattern
  size : Nat

def classSize : Class → Nat
  | .empty | .range _ _ => 1
  | .neg cls => classSize cls + 1
  | .union p q => classSize p + classSize q + 1

def piece (p : Pattern) : Term :=
  match p with
  | .atom cls => ⟨p, classSize cls + 1⟩
  | _ => ⟨p, 1⟩

def concat (p q : Term) : Term := ⟨.seq p.pattern q.pattern, p.size + q.size + 1⟩

def choose (p q : Term) : Term := ⟨.alt p.pattern q.pattern, p.size + q.size + 1⟩

def starred (p : Term) : Term := ⟨.star p.pattern, p.size + 1⟩

def maybe (p : Term) : Term := choose p (piece .eps)

def mandatory (p : Term) : Nat → Term → Term
  | 0, tail => tail
  | n + 1, tail => mandatory p n (concat p tail)

def optionalCopies (p : Term) : Nat → Term
  | 0 => piece .eps
  | n + 1 => maybe (concat p (optionalCopies p n))

/- These are recognition limits on the expression, never on the tested
   strings. Refuse oversized source bodies before recursive class parsing,
   and count all expanded pattern and class nodes before automaton search.
   A rejection is a parse failure, never evidence of equivalence. -/
abbrev sourceLimit : Nat := 1024
abbrev expansionLimit : Nat := 128

def number (src : List Nat) : Option (Nat × List Nat) := do
  let digits := src.takeWhile Source.decimalDigit
  _root_.guard (!digits.isEmpty)
  let value := digits.foldl (fun n d => 10 * n + (d - 48)) 0
  return (value, src.drop digits.length)

def counted (p : Term) (src : List Nat) : Option (Term × List Nat) := do
  let (lo, rest) ← number src
  _root_.guard (lo * p.size ≤ expansionLimit)
  match rest with
  | 125 :: tail => return (mandatory p lo (piece .eps), tail)
  | 44 :: 125 :: tail => return (mandatory p lo (starred p), tail)
  | 44 :: more => do
      let (hi, 125 :: tail) ← number more | none
      _root_.guard (lo ≤ hi && hi * p.size ≤ expansionLimit)
      return (mandatory p lo (optionalCopies p (hi - lo)), tail)
  | _ => none

def repetition (p : Term) : List Nat → Option (Term × List Nat)
  | 42 :: tail => some (starred p, tail)
  | 43 :: tail => some (concat p (starred p), tail)
  | 63 :: tail => some (maybe p, tail)
  | 123 :: tail => counted p tail
  | _ => none

-- A lazy suffix affects which successful match is chosen, invisible to test.
def quantified (p : Term) (src : List Nat) : Option (Term × List Nat) := do
  if !src.head?.any (fun c => c == 42 || c == 43 || c == 63 || c == 123) then
    return (p, src)
  let (q, rest) ← repetition p src
  _root_.guard (q.size ≤ expansionLimit)
  match rest with
  | 63 :: tail => return (q, tail)
  | _ => return (q, rest)

def rawAtom (flags : Flags) : List Nat → Option (Term × List Nat)
  | [] => none
  | 46 :: tail => some (piece (.atom (.dot flags.dotAll)), tail)
  | 91 :: tail => do
      let (cls, rest) ← bracket flags.unicode tail
      return (piece (.atom cls), rest)
  | 92 :: tail => do
      let (cls, rest) ← escape flags.unicode false tail
      return (piece (.atom cls), rest)
  | c :: tail => do
      _root_.guard (![36,40,41,42,43,47,63,93,94,123,124,125].contains c)
      return (piece (.atom (.single c)), tail)

def atom (flags : Flags) (src : List Nat) : Option (Term × List Nat) := do
  let (p,rest) ← rawAtom flags src
  if !flags.ignoreCase then return (p,rest)
  let .atom cls := p.pattern | none
  let folded ← cls.foldCase flags.unicode
  return (piece (.atom folded),rest)

/- A stack frame represents a disjunction of finished alternatives followed
   by the current sequence. Lists are reversed until the frame is closed. -/
structure Frame where
  alts : List Term := []
  parts : List Term := []

def Frame.sequence (f : Frame) : Term :=
  match f.parts with
  | [] => piece .eps
  | p :: ps => ps.foldl (fun r l => concat l r) p

def Frame.term (f : Frame) : Term := f.alts.foldl (fun r l => choose l r) f.sequence

def Frame.next (f : Frame) : Frame := { alts := f.sequence :: f.alts }

def Frame.push (f : Frame) (p : Term) : Frame := { f with parts := p :: f.parts }

def parseBody (flags : Flags) :
    Nat → Frame → List Frame → List Nat → Option Pattern
  | 0, _, _, _ => none
  | _ + 1, f, [], [] => do
      let term := f.term
      _root_.guard (term.size ≤ expansionLimit)
      return term.pattern
  | _ + 1, _, _ :: _, [] => none
  | n + 1, f, stack, 40 :: 63 :: 58 :: tail => parseBody flags n {} (f :: stack) tail
  | _ + 1, _, _, 40 :: 63 :: _ => none
  | n + 1, f, stack, 40 :: tail => parseBody flags n {} (f :: stack) tail
  | _ + 1, _, [], 41 :: _ => none
  | n + 1, f, outer :: stack, 41 :: tail => do
      let (p, rest) ← quantified f.term tail
      parseBody flags n (outer.push p) stack rest
  | n + 1, f, stack, 124 :: tail => parseBody flags n f.next stack tail
  | n + 1, f, stack, 92 :: 98 :: tail =>
      parseBody flags n (f.push (piece (.wordBoundary true))) stack tail
  | n + 1, f, stack, 92 :: 66 :: tail =>
      parseBody flags n (f.push (piece (.wordBoundary false))) stack tail
  | n + 1, f, stack, 94 :: tail => parseBody flags n (f.push (piece .begin)) stack tail
  | n + 1, f, stack, 36 :: tail => parseBody flags n (f.push (piece .finish)) stack tail
  | n + 1, f, stack, src => do
      let (p, after) ← atom flags src
      let (q, rest) ← quantified p after
      parseBody flags n (f.push q) stack rest

def unitCodes (c : Nat) : List Nat :=
  if c < 0x10000 then [c] else
    [0xd800 + (c - 0x10000) / 1024, 0xdc00 + (c - 0x10000) % 1024]

def sourceChar (c : Nat) : Bool :=
  !Source.lineEnd c && c < 0x110000 && (c < 0xd800 || 0xdfff < c)

def scanBody (inside : Bool) (rev : List Nat) : List Nat → Option (List Nat × List Nat)
  | [] => none
  | 92 :: d :: tail => do
      _root_.guard (sourceChar d)
      scanBody inside (d :: 92 :: rev) tail
  | 47 :: tail =>
      if inside then scanBody inside (47 :: rev) tail else some (rev.reverse, tail)
  | c :: tail => do
      _root_.guard (sourceChar c)
      scanBody (c == 91 || (inside && c != 93)) (c :: rev) tail

def readFlags (flags : Flags) : List Nat → Option (Flags × List Nat)
  | 105 :: more => if flags.ignoreCase then none else readFlags {flags with ignoreCase := true} more
  | 109 :: more => if flags.multiline then none else readFlags {flags with multiline := true} more
  | 115 :: more => if flags.dotAll then none else readFlags {flags with dotAll := true} more
  | 117 :: more => if flags.unicode then none else readFlags {flags with unicode := true} more
  | rest => if rest.head?.any Source.wordUnit then none else some (flags, rest)

def scanLiteral (src : List Nat) : Option (Pattern × Flags × List Nat) := do
  let 47 :: tail := src | none
  _root_.guard (!tail.head?.any (fun c => c == 47 || c == 42))
  let (body, after) ← scanBody false [] tail
  _root_.guard (body.length ≤ sourceLimit)
  let (flags, rest) ← readFlags {} after
  -- Raw Pattern consumers do not project Unicode word characters.
  _root_.guard (!flags.projectWord)
  let chars := if flags.unicode then body else body.flatMap unitCodes
  let p ← parseBody flags (chars.length + 1) {} [] chars
  return (p, flags, rest)

-- Unflagged interface for users of Pattern.test. The i and s flags have already
-- been compiled into the dot classes. u and m require the flagged matcher.
def literal (src : List Nat) : Option (Pattern × List Nat) := do
  let (p, flags, rest) ← scanLiteral src
  _root_.guard (!flags.unicode && !flags.multiline)
  return (p, rest)

end Reader

end ECMA.RegExp
