import PromiseDeferredSource

/- A strict two-capability module with no escaping holder, timer,
   rebinding, thenable, or intervening await. Both Promise.withResolvers
   calls precede registration. Member calls may occur synchronously
   before and after the combinator is registered.
   The paired postcondition names every checked field explicitly. -/
namespace ECMA.Promises.Deferred
open _root_.Source

namespace Reader

def items (text : List Nat) : Option (List Item) := do
  _root_.guard (text.all fun c => c < 128 && ![0,35,47,92,96].contains c)
  _root_.guard (AsyncFunctions.Reader.contiguous text &&
    (text.splitOnP lineEnd).all AsyncFunctions.Reader.safeLine)
  let tokens ← lex text
  _root_.guard (tokens.all fun
    | .word [48] | .word [49] => true
    | token => AsyncFunctions.Reader.clean token)
  group [] [] tokens

def binding (name : Ident) : Bool := Effect.Reader.binding name && name != letters "Promise"

def allocation (typed : Bool) (items : List Item) : Option (Ident × List Item) := do
  let .word decl :: .word holder :: .punct 61 :: .word cls :: .punct 46 :: .word alloc ::
    tail := items | none
  _root_.guard (decl == letters "const" && binding holder && cls == letters "Promise" &&
    alloc == letters "withResolvers")
  if typed then
    let .punct 60 :: .word ty :: .punct 62 :: .group 40 [] :: .punct 59 :: rest := tail | none
    _root_.guard (ty == letters "bigint")
    return (holder,rest)
  let .group 40 [] :: .punct 59 :: rest := tail | none
  return (holder,rest)

def registration (left right : Ident) (items : List Item) :
    Option (Ident × Method × List Item) := do
  let .word decl :: .word target :: .punct 61 :: .word cls :: .punct 46 :: .word method ::
      .group 40 [.group 91 [.word a,.punct 46,.word pa,.punct 44,.word b,.punct 46,.word pb]] ::
      .punct 59 :: tail := items | none
  _root_.guard (decl == letters "const" && binding target && cls == letters "Promise" &&
    a == left && b == right && pa == letters "promise" && pb == letters "promise")
  let m ← if method == letters "allSettled" then some Method.allSettled
    else if method == letters "any" then some Method.any
    else if method == letters "all" then some Method.all
    else if method == letters "race" then some Method.race else none
  return (target,m,tail)

def arithmetic (param : Ident) (fuel : Nat) (items : List Item) :
    Option AsyncFunctions.Arithmetic := do
  let (e,[]) ← Scalar.parse fuel 1 items | none
  AsyncFunctions.Reader.arithmetic [param] e

def request (left right param : Ident) (fuel : Nat) (items : List Item) :
    Option (Request × List Item) := do
  let .word holder :: .punct 46 :: .word method :: .group 40 arg :: .punct 59 :: rest :=
    items | none
  _root_.guard ((holder == left || holder == right) &&
    (method == letters "resolve" || method == letters "reject"))
  let side := if holder == left then Side.left else Side.right
  return (⟨side,method == letters "reject",← arithmetic param fuel arg⟩,rest)

def statement (left right param : Ident) (fuel : Nat) :
    List Item → Option (Statement × List Item)
  | .word kw :: .group 40 check :: .group 123 yes :: .word other :: .group 123 no :: tail => do
    _root_.guard (kw == letters "if" && other == letters "else")
    let (expr,[]) ← Scalar.parse fuel 1 check | none
    let cond ← AsyncFunctions.Reader.condition [param] expr
    let (a,[]) ← request left right param fuel yes | none
    let (b,[]) ← request left right param fuel no | none
    return (.branch cond a b,tail)
  | items => do
    let (r,rest) ← request left right param fuel items
    return (.call r,rest)

def calls (left right param : Ident) (fuel : Nat) :
    Nat → List Item → Option (List Statement × List Item)
  | 0,_ => none
  | n+1,.word name :: tail => do
    if name == letters "const" || name == letters "return" then return ([],.word name :: tail)
    let (cmd,next) ← statement left right param fuel (.word name :: tail)
    let (more,rest) ← calls left right param fuel n next
    return (cmd :: more,rest)
  | _,_ => none

def returning (left right target param : Ident) (fuel n : Nat) (body : List Item) :
    Option (List Statement × List Item) := do
  let (cmds,.word ret :: .word out :: tail) ← calls left right param fuel n body | none
  _root_.guard (ret == letters "return" && out == target)
  return (cmds,tail)

def program (left right target param : Ident) (fuel n : Nat) (body : List Item) :
    Option (List Statement) := do
  let (cmds,[.punct 59]) ← returning left right target param fuel n body | none
  return cmds

def annotation (m : Method) (typed : Bool) (tail : List Item) : Bool :=
  if !typed then tail.isEmpty else
  match m,tail with
  | .any,[.punct 58,.word p,.punct 60,.word b,.punct 62]
  | .race,[.punct 58,.word p,.punct 60,.word b,.punct 62]
  | .all,[.punct 58,.word p,.punct 60,.word b,.group 91 [],.punct 62] =>
    p == letters "Promise" && b == letters "bigint"
  | .allSettled,[.punct 58,.word p,.punct 60,.word s,.punct 60,.word b,.punct 62,
      .group 91 [],.punct 62] =>
    p == letters "Promise" && s == letters "PromiseSettledResult" && b == letters "bigint"
  | _,_ => false

def postAnnotation (m : Method) (reject typed : Bool) (tail : List Item) : Bool :=
  if !typed then tail.isEmpty else
  match m,reject,tail with
  | .any,true,[.punct 58,.word ty] => ty == letters "AggregateError"
  | .any,false,[.punct 58,.word ty] | .race,_,[.punct 58,.word ty]
  | .all,true,[.punct 58,.word ty] | .all,false,[.punct 58,.word ty,.group 91 []] =>
    ty == letters "bigint"
  | .allSettled,false,[.punct 58,.word s,.punct 60,.word b,.punct 62,.group 91 []] =>
    s == letters "PromiseSettledResult" && b == letters "bigint"
  | _,_,_ => false

def snapshot (param result : Ident) (index fuel : Nat) (status payload : List Item) :
    Option Payload := do
  let [.word obj,.group 91 [.word [i]],.punct 46,.word key,.equal true true,.quoted kind] :=
    status | none
  let .word record :: .group 91 [.word [j]] :: .punct 46 :: .word prop :: .equal true true ::
    expr := payload | none
  let reject := kind == letters "rejected"
  _root_.guard (i == index && j == index && obj == result && record == result &&
    key == letters "status" && (reject || kind == letters "fulfilled") &&
    prop == (if reject then letters "reason" else letters "value"))
  return ⟨reject,← arithmetic param fuel expr⟩

def reason (param result : Ident) (index fuel : Nat) (clause : List Item) :
    Option AsyncFunctions.Arithmetic := do
  let .word obj :: .punct 46 :: .word key :: .group 91 [.word [i]] :: .equal true true ::
    expr := clause | none
  _root_.guard (obj == result && key == letters "errors" && i == index)
  arithmetic param fuel expr

def valueAt (param result : Ident) (index fuel : Nat) (clause : List Item) :
    Option AsyncFunctions.Arithmetic := do
  let .word obj :: .group 91 [.word [i]] :: .equal true true :: expr := clause | none
  _root_.guard (obj == result && i == index)
  arithmetic param fuel expr

def contract (m : Method) (reject : Bool) (param result : Ident) (fuel : Nat)
    (body : List Item) : Option Contract := do
  let .word ret :: rest := body | none
  let some (.punct 59) := rest.getLast? | none
  _root_.guard (ret == letters "return")
  let clauses := rest.dropLast.splitOnP fun | .andOp => true | _ => false
  match m,reject,clauses with
  | .allSettled,false,[p,x,q,y] =>
    return .snapshots (← snapshot param result 48 fuel p x) (← snapshot param result 49 fuel q y)
  | .any,true,[x,y] =>
    return .aggregate (← reason param result 48 fuel x) (← reason param result 49 fuel y)
  | .all,false,[x,y] =>
    return .values (← valueAt param result 48 fuel x) (← valueAt param result 49 fuel y)
  | .any,false,[.word out :: .equal true true :: rhs]
  | .race,false,[.word out :: .equal true true :: rhs] =>
    _root_.guard (out == result)
    return .winner (← arithmetic param fuel rhs)
  | .race,true,[.word out :: .equal true true :: rhs]
  | .all,true,[.word out :: .equal true true :: rhs] =>
    _root_.guard (out == result)
    return .rejection (← arithmetic param fuel rhs)
  | _,_,_ => none

-- The direct and chained readers must each consume the entire suffix.
def readParts (typed : Bool) (text : List Nat) : Option (File × List Item) := do
  let .word pub :: .word fn :: .word name :: .group 40 params :: after ← items text | none
  _root_.guard (pub == letters "export" && fn == letters "function" && binding name &&
    !Effect.specName name && !(letters "_rejects").isSuffixOf name)
  let param ← AsyncFunctions.Reader.parameter typed params
  _root_.guard (binding param)
  let (ann,main) := after.span (fun | .group 123 _ => false | _ => true)
  let .group 123 body :: .word postFn :: .word postName :: .group 40 args :: tail := main | none
  let (left,rest) ← allocation typed body
  let (right,rest) ← allocation typed rest
  let (prior,rest) ← calls left right param text.length rest.length rest
  let (target,method,rest) ← registration left right rest
  _root_.guard ([param,left,right,target].eraseDups.length == 4 && annotation method typed ann)
  let (commands,suffix) ← returning left right target param text.length rest.length rest
  let reject := postName == name ++ letters "_rejects"
  _root_.guard (postFn == letters "function" && (reject || postName == name ++ Effect.ensures))
  let [arg,.word result :: ty] := args.splitOnP (Item.atCode 44) | none
  let postParam ← AsyncFunctions.Reader.parameter typed arg
  _root_.guard (Effect.Reader.binding result && result != postParam &&
    postAnnotation method reject typed ty)
  let [.group 123 post] ← AsyncFunctions.Reader.annotation typed false tail | none
  return (⟨name,param,left,right,target,method,commands,postParam,result,
    ← contract method reject postParam result text.length post,prior⟩,suffix)

def read (typed : Bool) (text : List Nat) : Option File := do
  let (f,[.punct 59]) ← readParts typed text | none
  return f

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) : Prop :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

theorem readPair_iff {ts js : List Nat} {f : File} :
    readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro found
    obtain ⟨a,source,rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨b,target,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · subst b
      cases rest
      exact ⟨source,target⟩
    · contradiction
  · intro same
    simp [readPair,same.1,same.2]

end ECMA.Promises.Deferred
