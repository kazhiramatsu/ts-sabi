import RegExpIndexSeries
import RegExpIndexParse
import RegExpRead

namespace ECMA.RegExp.Index
open JSText

/- A strict module creates a fresh stateful RegExp, sets its numeric
   lastIndex, performs one or more test calls on the same string, and
   returns the resulting lastIndex. Both bounds are explicit in _ensures. -/
structure File where
  name : Ident
  input : Ident
  initial : Ident
  localName : Ident
  matcher : Matcher
  moreCalls : Nat
  postInput : Ident
  postInitial : Ident
  result : Ident
  strictLower : Bool
  strictUpper : Bool
  deriving DecidableEq, Repr

namespace Parser
open Source
open ECMA.RegExp.Reader

def named (id : Ident) (src : List Nat) : Option (List Nat) := do
  let (actual,tail) ← word src
  _root_.guard (id == actual)
  return tail

def property (id : Ident) (key : String) (src : List Nat) : Option (List Nat) := do
  keyword key (← punct 46 (← named id src))

def parameters (typed : Bool) (src : List Nat) : Option (Ident × Ident × List Nat) := do
  let (arg, rest) ← param typed "string" (← punct 40 src)
  let (initial, tail) ← param typed "number" (← punct 44 rest)
  _root_.guard (arg != initial)
  return (arg, initial, tail)

def call (name arg : Ident) (src : List Nat) : Option (List Nat) := do
  let tail ← property name "test" src
  let after ← named arg (← punct 40 tail)
  punct 59 (← punct 41 after)

def restOfBody (name arg : Ident) (count : Nat) :
    Nat → List Nat → Option (Nat × List Nat)
  | 0, _ => none
  | n + 1, src => do
      let (id, after) ← word src
      if id == letters "return" then
        let expr := after.dropWhile fun c => c < 128 && space c && !lineEnd c
        _root_.guard (!expr.head?.any lineEnd)
        return (count, ← closeBody (← property name "lastIndex" expr))
      restOfBody name arg (count+1) n (← call name arg src)

-- After a strict comparison, an optional contiguous equals sign selects
-- the inclusive form. No splitting by trivia is allowed inside <= or >=.
def comparison (op : Nat) (raw : List Nat) : Option (Bool × List Nat) := do
  let rest ← punct op raw
  match rest with
  | 61 :: tail => return (false, tail)
  | _ => return (true, rest)

def lower (result : Ident) (raw : List Nat) : Option (Bool × List Nat) := do
  let (first, rest) ← word raw
  if first == [48] then
    let (strict,tail) ← comparison 60 rest
    return (strict, ← named result tail)
  _root_.guard (first == result)
  let (strict, tail) ← comparison 62 rest
  return (strict, ← named [48] tail)

def decodeFile (typed : Bool) (text : List Nat) : Option File := do
  let (name, tail) ← word (← keyword "function" (← keyword "export" text))
  _root_.guard (Effect.Reader.binding name && !Effect.specName name)
  let (input, initial, decl) ← parameters typed tail
  let start ← annotation typed "number" (← punct 41 decl)
  let (localName, assign) ← word (← keyword "const" (← punct 123 start))
  _root_.guard (Effect.Reader.binding localName && localName != input && localName != initial)
  let (matcher, init) ← literal (trivia (← punct 61 assign))
  let lhs ← property localName "lastIndex" (← punct 59 init)
  let first ← punct 59 (← named initial (← punct 61 lhs))
  let (moreCalls, post) ← restOfBody localName input 0 text.length (← call localName input first)
  let (postName, args) ← word (← keyword "function" post)
  _root_.guard (postName == name ++ Effect.ensures)
  let (postInput, postInitial, more) ← parameters typed args
  let (result, header) ← param typed "number" (← punct 44 more)
  _root_.guard (result != postInput && result != postInitial)
  let (strictLower, second) ← lower result (← openBody typed header)
  let 38 :: 38 :: right := trivia second | none
  let (strictUpper, limit) ← comparison 60 (← named result right)
  _root_.guard (trivia (← closeBody (← property postInput "length" limit))).isEmpty
  return ⟨name,input,initial,localName,matcher,moreCalls,postInput,postInitial,result,
    strictLower,strictUpper⟩

def read (typed : Bool) (text : List Nat) : Option File :=
  (decodeFile typed text).filter fun f => f.matcher.stateful

end Parser

def readTS := Parser.read true
def readJS := Parser.read false

def Corresponds (ts js : List Nat) (f : File) : Prop :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

variable {ts js : List Nat} {f : File}

theorem Corresponds.active (pair : Corresponds ts js f) : f.matcher.stateful = true :=
  (Option.filter_eq_some_iff.mp pair.1).2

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

end ECMA.RegExp.Index
