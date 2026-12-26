import RegExpIndexRuntime
import RegExpParse

namespace ECMA.RegExp.Index
open JSText

/- Preserve the choice order and each lazy suffix when lastIndex is
   observable. Reuse literal scanning, Unicode decoding, masks and class
   parsing from the Boolean reader. -/
namespace Parser

structure Mode where
  common : Flags := {}
  global : Bool := false
  sticky : Bool := false
  deriving DecidableEq, Repr

def modifiers (mode : Mode) : List Nat → Option (Mode × List Nat)
  | 103 :: tail => if mode.global then none else modifiers {mode with global := true} tail
  | 121 :: tail => if mode.sticky then none else modifiers {mode with sticky := true} tail
  | 109 :: tail => if mode.common.multiline then none else
      modifiers {mode with common.multiline := true} tail
  | 115 :: tail => if mode.common.dotAll then none else
      modifiers {mode with common.dotAll := true} tail
  | 117 :: tail => if mode.common.unicode then none else
      modifiers {mode with common.unicode := true} tail
  | rest => if rest.head?.any Source.wordUnit then none else some (mode,rest)

structure Term where
  plan : Plan
  size : Nat

def concat (p q : Term) : Term := ⟨.seq p.plan q.plan, p.size + q.size + 1⟩
def choice (p q : Term) : Term := ⟨.alt p.plan q.plan, p.size + q.size + 1⟩

def mandatory (p : Term) : Nat → Term → Term
  | 0, tail => tail
  | n + 1, tail => mandatory p n (concat p tail)

def counts : List Nat → Option (Nat × Option Nat × List Nat)
  | 42 :: tail => some (0,none,tail)
  | 43 :: tail => some (1,none,tail)
  | 63 :: tail => some (0,some 1,tail)
  | 123 :: src => do
      let (lo,rest) ← Reader.number src
      match rest with
      | 125 :: tail => return (lo,some lo,tail)
      | 44 :: 125 :: tail => return (lo,none,tail)
      | 44 :: more => do
          let (hi,125 :: tail) ← Reader.number more | none
          _root_.guard (lo ≤ hi)
          return (lo,some hi,tail)
      | _ => none
  | _ => none

def quantified (p : Term) (src : List Nat) : Option (Term × List Nat) := do
  if !src.head?.any (fun c => c == 42 || c == 43 || c == 63 || c == 123) then
    return (p, src)
  let (lo,hi,after) ← counts src
  let (g,rest) := match after with
    | 63 :: tail => (false,tail)
    | _ => (true,after)
  let more : Term := match hi with
    | none => ⟨.many g p.plan, p.size + 1⟩
    | some n => ⟨.atMost g (n - lo) p.plan, 1 + (n - lo) * (p.size + 3)⟩
  _root_.guard (lo * (p.size + 1) + more.size ≤ Reader.expansionLimit)
  return (mandatory p lo more, rest)

structure Frame where
  alts : List Term := []
  parts : List Term := []

def Frame.sequence (f : Frame) : Term :=
  match f.parts with
  | [] => ⟨.eps,1⟩
  | p :: ps => ps.foldl (fun r l => concat l r) p

def Frame.term (f : Frame) : Term := f.alts.foldl (fun r l => choice l r) f.sequence

def Frame.next (f : Frame) : Frame := { alts := f.sequence :: f.alts }

def Frame.push (f : Frame) (p : Term) : Frame := { f with parts := p :: f.parts }

def parseBody (flags : Flags) : Nat → Frame → List Frame → List Nat → Option Plan
  | 0, _, _, _ => none
  | _ + 1, f, [], [] => do
      let term := f.term
      _root_.guard (term.size ≤ Reader.expansionLimit)
      return term.plan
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
      parseBody flags n (f.push ⟨.wordBoundary true,1⟩) stack tail
  | n + 1, f, stack, 92 :: 66 :: tail =>
      parseBody flags n (f.push ⟨.wordBoundary false,1⟩) stack tail
  | n + 1, f, stack, 94 :: tail => parseBody flags n (f.push ⟨.begin,1⟩) stack tail
  | n + 1, f, stack, 36 :: tail => parseBody flags n (f.push ⟨.finish,1⟩) stack tail
  | n + 1, f, stack, src => do
      let (atom, after) ← Reader.atom flags src
      let .atom cls := atom.pattern | none
      let (q, rest) ← quantified ⟨.atom cls,atom.size⟩ after
      parseBody flags n (f.push q) stack rest

def literal (src : List Nat) : Option (Matcher × List Nat) := do
  let 47 :: tail := src | none
  _root_.guard (!tail.head?.any (fun c => c == 47 || c == 42))
  let (body, after) ← Reader.scanBody false [] tail
  _root_.guard (body.length ≤ Reader.sourceLimit)
  let (mode, rest) ← modifiers {} after
  let chars := if mode.common.unicode then body else body.flatMap Reader.unitCodes
  let plan ← parseBody mode.common (chars.length + 1) {} [] chars
  return (⟨plan,mode.common.unicode,mode.common.multiline,mode.global,mode.sticky⟩, rest)

end Parser

end ECMA.RegExp.Index
