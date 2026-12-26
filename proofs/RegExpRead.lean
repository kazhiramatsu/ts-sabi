import RegExpLookRead
import RegExpDecision
import EffectRead

namespace ECMA.RegExp
open JSText

/- Decode each whole module independently. An implementation and a Boolean
   postcondition each call test on a fresh literal with a string argument.
   The model assumes standard RegExp.prototype.test/exec, observes no
   legacy RegExp statics, and abstracts away implementation resource limits. -/
structure File where
  name : Ident
  input : Ident
  body : Query
  postInput : Ident
  result : Ident
  unequal : Bool
  spec : Query
  deriving DecidableEq, Repr

namespace Reader
open Source

def trivia (raw : List Nat) : List Nat :=
  raw.dropWhile fun c => c < 128 && space c

def word (raw : List Nat) : Option (Ident × List Nat) := do
  let src := trivia raw
  let name := src.takeWhile fun c => c < 128 && wordUnit c
  _root_.guard (!name.isEmpty)
  return (name, src.drop name.length)

def keyword (k : String) (raw : List Nat) : Option (List Nat) := do
  let (n, tail) ← word raw
  _root_.guard (n == letters k)
  return tail

def punct (k : Nat) (raw : List Nat) : Option (List Nat) := do
  let c :: tail := trivia raw | none
  _root_.guard (c == k)
  return tail

def annotation (typed : Bool) (ty : String) (src : List Nat) : Option (List Nat) := do
  if typed then keyword ty (← punct 58 src) else some src

def param (typed : Bool) (ty : String) (raw : List Nat) : Option (Ident × List Nat) := do
  let (name, rest) ← word raw
  _root_.guard (Effect.Reader.binding name)
  return (name, ← annotation typed ty rest)

def openBody (typed : Bool) (raw : List Nat) : Option (List Nat) := do
  let tail ← annotation typed "boolean" (← punct 41 raw)
  let after ← keyword "return" (← punct 123 tail)
  -- A line terminator here triggers automatic semicolon insertion.
  let expr := after.dropWhile fun c => c < 128 && space c && !lineEnd c
  _root_.guard (!expr.head?.any lineEnd)
  return expr

def closeBody (raw : List Nat) : Option (List Nat) := do
  match trivia raw with
  | 59 :: rest => punct 125 rest
  | _ => punct 125 raw

def testCall (arg : Ident) (raw : List Nat) : Option (Query × List Nat) := do
  let (p, flags, tail) ← AheadReader.literal (trivia raw)
  let after ← keyword "test" (← punct 46 tail)
  let (name, more) ← word (← punct 40 after)
  _root_.guard (name == arg)
  return (⟨p,false,flags.unicode,flags.multiline,flags.projectWord⟩, ← punct 41 more)

def readQuery (arg : Ident) : Nat → List Nat → Option (Query × List Nat)
  | 0, _ => none
  | n + 1, raw => do
      match trivia raw with
      | 33 :: tail => do
          let (q, rest) ← readQuery arg n tail
          return ({q with negated := !q.negated}, rest)
      | 40 :: tail => do
          let (q, rest) ← readQuery arg n tail
          return (q, ← punct 41 rest)
      | src => testCall arg src

def comparison (raw : List Nat) : Option (Bool × List Nat) := do
  match trivia raw with
  | 61 :: 61 :: 61 :: rest => return (false, rest)
  | 33 :: 61 :: 61 :: rest => return (true, rest)
  | _ => none

def read (typed : Bool) (text : List Nat) : Option File := do
  let (name, tail) ← word (← keyword "function" (← keyword "export" text))
  _root_.guard (Effect.Reader.binding name && !Effect.specName name)
  let (arg, decl) ← param typed "string" (← punct 40 tail)
  let (body, after) ← readQuery arg text.length (← openBody typed decl)
  let (postName, args) ← word (← keyword "function" (← closeBody after))
  _root_.guard (postName == name ++ Effect.ensures)
  let (postArg, more) ← param typed "string" (← punct 40 args)
  let (result, header) ← param typed "boolean" (← punct 44 more)
  _root_.guard (result != postArg)
  let (out, op) ← word (← openBody typed header)
  _root_.guard (out == result)
  let (unequal, specText) ← comparison op
  let (spec, rest) ← readQuery postArg text.length specText
  _root_.guard (trivia (← closeBody rest)).isEmpty
  return ⟨name, arg, body, postArg, result, unequal, spec⟩

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) : Prop :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

variable {ts js : List Nat} {f : File}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro found
    obtain ⟨a, source, tail⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨b, target, tail⟩ := Option.bind_eq_some_iff.mp tail
    split at tail
    · subst b
      cases tail
      exact ⟨source, target⟩
    · contradiction
  · intro pair
    simp [readPair, pair.1, pair.2]

end ECMA.RegExp
