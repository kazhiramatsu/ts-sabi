import RegExpPositionCondition
import RegExpGroups
import RegExpIndexParse
import RegExpRead

namespace ECMA.RegExp.Position
open JSText Index

/- The whole module is decoded independently in both languages. The
   implementation observes only the first index. A specification compares
   success or an absolute-start check with a fresh literal test. Parentheses
   around the numeric comparison are mandatory. -/
structure File where
  name : Ident
  input : Ident
  method : Method
  literal : Literal
  names : List Ident
  postInput : Ident
  result : Ident
  condition : Condition
  unequal : Bool
  spec : Query
  postNames : List Ident
  deriving DecidableEq, Repr

namespace Parser
open Source ECMA.RegExp.Reader

def literal (raw : Codes) : Option (Literal × List Ident × Codes) := do
  let 47 :: tail := trivia raw | none
  _root_.guard (!tail.head?.any (fun c => c == 47 || c == 42))
  let (body,after) ← scanBody false [] tail
  let groups ← Groups.normalize body
  let (flags,rest) ← readFlags {} after
  let chars := if flags.unicode then groups.chars else groups.chars.flatMap unitCodes
  let p ← Index.Parser.parseBody flags (chars.length + 1) {} [] chars
  return (⟨p,flags.unicode,flags.multiline⟩,groups.names,rest)

def named (id : Ident) (raw : Codes) : Option Codes := do
  let (actual,tail) ← word raw
  _root_.guard (id == actual)
  return tail

def minusOne (raw : Codes) : Option Codes := do named [49] (← punct 45 raw)

def openNumber (typed : Bool) (raw : Codes) : Option Codes := do
  let tail ← annotation typed "number" (← punct 41 raw)
  let after ← keyword "return" (← punct 123 tail)
  let expr := after.dropWhile fun c => c < 128 && space c && !lineEnd c
  _root_.guard (!expr.head?.any lineEnd)
  return expr

def methodCall (input : Ident) (raw : Codes) :
    Option (Method × Literal × List Ident × Codes) := do
  match trivia raw with
  | 47 :: _ => do
      let (r,names,after) ← literal raw
      let args ← keyword "exec" (← punct 46 after)
      let rest ← named input (← punct 40 args)
      return (.exec,r,names,← punct 41 rest)
  | _ => do
      let args ← keyword "match" (← punct 46 (← named input raw))
      let (r,names,after) ← literal (← punct 40 args)
      return (.matchString,r,names,← punct 41 after)

def selectIndex (raw : Codes) : Option Codes := do
  let 63 :: 46 :: prop := trivia raw | none
  let 63 :: 63 :: fallback := trivia (← keyword "index" prop) | none
  minusOne fallback

def condition (raw : Codes) : Option (Condition × Codes) := do
  match trivia raw with
  | 62 :: 61 :: tail => return (.nonnegative,← named [48] tail)
  | 60 :: tail => return (.negative,← named [48] tail)
  | _ => do
      let (ne,operand) ← comparison raw
      match trivia operand with
      | 45 :: _ => return (if ne then .success else .failed,← minusOne operand)
      | _ => return (if ne then .nonzero else .zero,← named [48] operand)

def testCall (id : Ident) (raw : Codes) : Option (Query × List Ident × Codes) := do
  let (negative,rest) := match trivia raw with
    | 33 :: tail => (true,tail)
    | src => (false,src)
  let (r,names,after) ← literal rest
  let args ← keyword "test" (← punct 46 after)
  let close ← named id (← punct 40 args)
  return ({r.query with negated := negative},names,← punct 41 close)

def read (typed : Bool) (text : Codes) : Option File := do
  let (name,tail) ← word (← keyword "function" (← keyword "export" text))
  _root_.guard (Effect.Reader.binding name && !Effect.specName name)
  let (input,decl) ← param typed "string" (← punct 40 tail)
  let (method,r,names,prop) ← methodCall input (← openNumber typed decl)
  let (postName,args) ← word (← keyword "function" (← closeBody (← selectIndex prop)))
  _root_.guard (postName == name ++ Effect.ensures)
  let (postInput,more) ← param typed "string" (← punct 40 args)
  let (result,header) ← param typed "number" (← punct 44 more)
  _root_.guard (result != postInput)
  let cond ← named result (← punct 40 (← openBody typed header))
  let (check,close) ← condition cond
  let (unequal,rhs) ← comparison (← punct 41 close)
  let (spec,postNames,after) ← testCall postInput rhs
  _root_.guard (trivia (← closeBody after)).isEmpty
  return ⟨name,input,method,r,names,postInput,result,check,unequal,spec,postNames⟩

end Parser

def readTS := Parser.read true
def readJS := Parser.read false

def Corresponds (ts js : Codes) (f : File) : Prop :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : Codes) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

theorem readPair_iff {ts js : Codes} {f : File} :
    readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro found
    obtain ⟨a,source,tail⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨b,target,last⟩ := Option.bind_eq_some_iff.mp tail
    split at last
    · subst b
      cases last
      exact ⟨source,target⟩
    · contradiction
  · intro pair
    simp [readPair,pair.1,pair.2]

end ECMA.RegExp.Position
