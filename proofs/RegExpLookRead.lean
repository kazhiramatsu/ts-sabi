import RegExpParse
import RegExpLook

namespace ECMA.RegExp
open JSText

/- The regular sublanguage keeps its existing quantifiers. A subexpression
   containing lookaround cannot be quantified
   in this reader. Ordinary groups and disjunctions may surround lookahead,
   and lookahead bodies may themselves contain lookaround. Lookbehind
   accepts any regular body, including alternatives, word boundaries,
   multiline anchors and variable-length repetition. Capturing parentheses
   are erased, since all references and capture observations are excluded. -/
def Look.cost : Look → Nat → Nat
  | .regular _, n => n + 1
  | .seq p q, n => p.cost (q.cost n)
  | .alt p q, n => p.cost n + q.cost n + 1
  | .ahead _ p, n => p.cost 1 + n + 2
  | .behind _ _, n => n + 2

inductive Reader.Assertion where
  | ahead (positive : Bool)
  | behind (positive : Bool)

namespace AheadReader

structure Term where
  expr : Look
  size : Nat

def regular (t : Reader.Term) : Term := ⟨.regular t.pattern,t.size⟩

def concat (p q : Term) : Term :=
  let body := match p.expr, q.expr with
    | .regular a, .regular b => Look.regular (.seq a b)
    | a, b => Look.seq a b
  ⟨body,p.size+q.size+1⟩

def choice (p q : Term) : Term :=
  let body := match p.expr, q.expr with
    | .regular a, .regular b => Look.regular (.alt a b)
    | a, b => Look.alt a b
  ⟨body,p.size+q.size+1⟩

def quantified (p : Term) (src : List Nat) : Option (Term × List Nat) := do
  match p.expr with
  | .regular q => do
      let (t,rest) ← Reader.quantified ⟨q,p.size⟩ src
      return (regular t,rest)
  | _ => do
      _root_.guard (!src.head?.any fun c => c == 42 || c == 43 || c == 63 || c == 123)
      return (p,src)

structure Frame where
  assertion : Option Reader.Assertion := none
  alts : List Term := []
  parts : List Term := []

def Frame.sequence (f : Frame) : Term :=
  match f.parts with
  | [] => regular (Reader.piece .eps)
  | p :: ps => ps.foldl (fun r l => concat l r) p

def Frame.term (f : Frame) : Option Term := do
  let body := f.alts.foldl (fun r l => choice l r) f.sequence
  match f.assertion with
  | none => return body
  | some (.ahead positive) => return ⟨.ahead positive body.expr,body.size+1⟩
  | some (.behind positive) => do
      let .regular p := body.expr | none
      return ⟨.behind positive p,body.size+1⟩

def Frame.next (f : Frame) : Frame :=
  { f with alts := f.sequence :: f.alts, parts := [] }

def Frame.push (f : Frame) (p : Term) : Frame := { f with parts := p :: f.parts }

def Frame.assert (f : Frame) (p : Pattern) : Frame := f.push (regular (Reader.piece p))

def parseBody (flags : Flags) : Nat → Frame → List Frame → List Nat → Option Look
  | 0, _, _, _ => none
  | _ + 1, f, [], [] => do
      let t ← f.term
      -- Also bound continuation duplication across alternative paths.
      _root_.guard (t.size ≤ Reader.expansionLimit && t.expr.cost 1 ≤ Reader.expansionLimit)
      return t.expr
  | _ + 1, _, _ :: _, [] => none
  | n + 1, f, stack, 40 :: 63 :: 60 :: 61 :: tail =>
      parseBody flags n {assertion := some (.behind true)} (f :: stack) tail
  | n + 1, f, stack, 40 :: 63 :: 60 :: 33 :: tail =>
      parseBody flags n {assertion := some (.behind false)} (f :: stack) tail
  | n + 1, f, stack, 40 :: 63 :: 61 :: tail =>
      parseBody flags n {assertion := some (.ahead true)} (f :: stack) tail
  | n + 1, f, stack, 40 :: 63 :: 33 :: tail =>
      parseBody flags n {assertion := some (.ahead false)} (f :: stack) tail
  | n + 1, f, stack, 40 :: 63 :: 58 :: tail => parseBody flags n {} (f :: stack) tail
  | _ + 1, _, _, 40 :: 63 :: _ => none
  | n + 1, f, stack, 40 :: tail => parseBody flags n {} (f :: stack) tail
  | _ + 1, _, [], 41 :: _ => none
  | n + 1, f, outer :: stack, 41 :: tail => do
      let (p, rest) ← quantified (← f.term) tail
      parseBody flags n (outer.push p) stack rest
  | n + 1, f, stack, 124 :: tail => parseBody flags n f.next stack tail
  | n + 1, f, stack, 92 :: 98 :: tail =>
      parseBody flags n (f.assert (.wordBoundary true)) stack tail
  | n + 1, f, stack, 92 :: 66 :: tail =>
      parseBody flags n (f.assert (.wordBoundary false)) stack tail
  | n + 1, f, stack, 94 :: tail => parseBody flags n (f.assert .begin) stack tail
  | n + 1, f, stack, 36 :: tail => parseBody flags n (f.assert .finish) stack tail
  | n + 1, f, stack, src => do
      let (p, after) ← Reader.atom flags src
      let (q, rest) ← Reader.quantified p after
      parseBody flags n (f.push (regular q)) stack rest

def literal (src : List Nat) : Option (Look × Flags × List Nat) := do
  let 47 :: tail := src | none
  _root_.guard (!tail.head?.any (fun c => c == 47 || c == 42))
  let (body, after) ← Reader.scanBody false [] tail
  _root_.guard (body.length ≤ Reader.sourceLimit)
  let (flags, rest) ← Reader.readFlags {} after
  let chars := if flags.unicode then body else body.flatMap Reader.unitCodes
  let p ← parseBody flags (chars.length + 1) {} [] chars
  return (p, flags, rest)

end AheadReader


/- The caller observes only test and, in stateful mode, lastIndex.
   With no references, ordinary and non-capturing parentheses give the
   same parser continuation at equal remaining group budgets. -/
theorem AheadReader.erase_capture (flags : Flags) (fuel : Nat) (f : AheadReader.Frame)
    (stack : List AheadReader.Frame) (tail : Codes) (ordinary : tail.head? ≠ some 63) :
    AheadReader.parseBody flags fuel f stack (40 :: tail) =
      AheadReader.parseBody flags fuel f stack (40 :: 63 :: 58 :: tail) := by
  cases fuel with
  | zero => rfl
  | succ n =>
      cases tail with
      | nil => simp [AheadReader.parseBody]
      | cons u tail =>
          have neq : u ≠ 63 := by simpa using ordinary
          simp [AheadReader.parseBody,neq]

-- A decimal escape that could start a numbered backreference never
-- passes the common literal scanner. Named backreferences are excluded too.
theorem Reader.no_numeric_backref (unicode : Bool) (d : Nat) (tail : Codes) (digit : 49 ≤ d ∧ d ≤ 57) :
    Reader.escape unicode false (d :: tail) = none := by
  have values : d = 49 ∨ d = 50 ∨ d = 51 ∨ d = 52 ∨ d = 53 ∨ d = 54 ∨
      d = 55 ∨ d = 56 ∨ d = 57 := by omega
  rcases values with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases unicode <;> rfl

theorem Reader.no_named_backref (unicode : Bool) (tail : Codes) :
    Reader.escape unicode false (107 :: 60 :: tail) = none := by
  cases unicode <;> rfl

end ECMA.RegExp
