import DecoratorExecution

/- One public class expression scope per call. All decorator functions
   are local named declarations, each used exactly once. Class decorators
   add an initializer, methods return wrappers and accessors return
   init/get/set. The module contains no legacy decorator helpers.
   The type erasures recognized below are checked independently on JS. -/
namespace ECMA.Decorators
open Source
open AsyncFunctions (Arithmetic Condition)

structure File where
  name : Ident
  program : Program
  postInput : Ident
  postResult : Ident
  post : Condition
  deriving DecidableEq

namespace Reader

private def same : Nat → Item → Item → Bool
  | 0,_,_ => false
  | n+1,.group a xs,.group b ys =>
    a == b && xs.length == ys.length && (xs.zip ys).all fun (x,y) => same n x y
  | _+1,.word x,.word y => x == y
  | _+1,.punct a,.punct b => a == b
  | _+1,.arrow,.arrow => true
  | _,_,_ => false

-- Compare whole grouped tokens, including the arrow in the method
-- signature. Whitespace cannot split or merge identifiers.
private def consume (literal : String) (items : List Item) : Option (List Item) := do
  let text := letters literal
  let pattern ← group [] [] (← lex text)
  _root_.guard (same (text.length+2) (.group 123 pattern)
    (.group 123 (items.take pattern.length)))
  return items.drop pattern.length

private def exactText (literal : String) (items : List Item) : Bool :=
  (consume literal items).any List.isEmpty

private def safeLine (line : List Nat) : Bool :=
  AsyncFunctions.Reader.safeLine line && (line.dropWhile space).take 2 != letters "=>" &&
    match (lex line).bind List.getLast? with
    | some (.word w) => w != letters "accessor"
    | _ => true

private def arithmetic (fuel : Nat) (names : List Ident) (items : List Item) :
    Option Arithmetic := do
  let (e,[]) ← Scalar.parse fuel 1 items | none
  AsyncFunctions.Reader.arithmetic names e

private def statement (fuel : Nat) (names : List Ident) (start : String) (body : List Item) :
    Option Arithmetic := do
  let values ← consume start body
  let (e,[.punct 59]) ← Scalar.parse fuel 1 values | none
  AsyncFunctions.Reader.arithmetic names e

private structure Decl where
  name : Ident
  params : List Item
  body : List Item

private def declarations : List Item → Option (List Decl × List Item)
  | .word kw :: .word name :: .group 40 params :: .group 123 body :: tail => do
    _root_.guard (kw == letters "function" && Effect.Reader.binding name &&
      !["x","log","Box","box","value","v","context"].any (fun k => name == letters k))
    let (ds,rest) ← declarations tail
    return (⟨name,params,body⟩ :: ds,rest)
  | items => some ([],items)

private def names : List Item → List Ident × List Item
  | .punct 64 :: .word id :: rest =>
    let (more,after) := names rest
    (id :: more,after)
  | items => ([],items)

private def write (typed : Bool) (signature : String) (fuel : Nat) (d : Decl) :
    Option (Step × List Item) := do
  _root_.guard (exactText (if typed then signature else "value,context") d.params)
  let .group 40 [.word kw,.group 40 [],.group 123 body] :: .punct 59 :: tail ←
    consume "context.addInitializer" d.body | none
  _root_.guard (kw == letters "function")
  let expr ← statement fuel [xName,logName] "log=" body
  return (⟨d.name,expr⟩,tail)

private def classCode (typed : Bool) (fuel : Nat) (d : Decl) : Option Step := do
  let (added,[]) ← write typed "value:Function,context:ClassDecoratorContext" fuel d | none
  return added

private def methodCode (typed : Bool) (fuel : Nat) (d : Decl) : Option Method := do
  let (added,rest) ← write typed
    "value:(this:Box)=>bigint,context:ClassMethodDecoratorContext<Box,(this:Box)=>bigint>" fuel d
  let [.group 40 params,.group 123 body,.punct 59] ← consume "return function" rest | none
  _root_.guard (exactText (if typed then "this:Box" else "") params)
  let delta ← statement fuel [xName] "return value.call(this)+" body
  return ⟨added,delta⟩

private def accessorCode (typed : Bool) (fuel : Nat) (d : Decl) : Option Accessor := do
  let (added,rest) ← write typed
    "value:ClassAccessorDecoratorTarget<Box,bigint>,context:ClassAccessorDecoratorContext<Box,bigint>"
    fuel d
  let [.group 123 record,.punct 59] ← consume "return" rest | none
  let [init,get,set] := record.splitOnP (Item.atCode 44) | none
  let [.group 123 start] ← consume (if typed then "init(v:bigint)" else "init(v)") init | none
  let [.group 123 read] ← consume (if typed then "get(this:Box)" else "get()") get | none
  let [.group 123 assign] ← consume (if typed then "set(this:Box,v:bigint)" else "set(v)") set | none
  let [.group 40 args,.punct 59] ← consume "value.set.call" assign | none
  let init ← statement fuel [xName,vName] "return" start
  let get ← statement fuel [xName] "return value.get.call(this)+" read
  let set ← arithmetic fuel [xName,vName] (← consume "this," args)
  return ⟨added,init,get,set⟩

private def program (typed : Bool) (fuel : Nat) (items : List Item) : Option Program := do
  let (ds,rest) ← declarations (← consume "let log=0n;" items)
  let (classes,rest) := names rest
  let .group 123 members :: later ← consume "class Box" rest | none
  let (methods,rest) := names members
  let rest ← consume (if typed then "read():bigint{return this.amount;}"
                          else "read(){return this.amount;}") rest
  let (accessors,rest) := names rest
  _root_.guard (exactText "accessor amount=x;" rest)
  _root_.guard (exactText "const box=new Box();box.amount=box.read();return box.read()+log;" later)
  _root_.guard (!classes.isEmpty && !methods.isEmpty && !accessors.isEmpty)
  let ids := ds.map Decl.name
  _root_.guard (ids == classes ++ methods ++ accessors)
  _root_.guard ids.Nodup
  let cs ← (ds.take classes.length).mapM (classCode typed fuel)
  let rest := ds.drop classes.length
  let ms ← (rest.take methods.length).mapM (methodCode typed fuel)
  let as ← (rest.drop methods.length).mapM (accessorCode typed fuel)
  return ⟨cs,ms,as⟩

private def decode (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  _root_.guard (AsyncFunctions.Reader.contiguous text && (text.splitOnP lineEnd).all safeLine)
  let tokens ← lex text
  _root_.guard (tokens.all AsyncFunctions.Reader.clean)
  let .word pub :: .word fn :: .word name :: .group 40 params :: rest ← group [] [] tokens | none
  _root_.guard (pub == letters "export" && fn == letters "function" &&
    Effect.Reader.binding name && !Effect.specName name)
  let param ← AsyncFunctions.Reader.parameter typed params
  _root_.guard (param == xName)
  let rest ← if typed then consume ":bigint" rest else some rest
  let .group 123 body :: .word spec :: .word specName :: .group 40 args :: rest := rest | none
  _root_.guard (spec == letters "function" && specName == name ++ Effect.ensures)
  let [x,y] := args.splitOnP (Item.atCode 44) | none
  let input ← AsyncFunctions.Reader.parameter typed x
  let result ← AsyncFunctions.Reader.parameter typed y
  _root_.guard (input != result)
  let [.group 123 (.word ret :: values)] ← AsyncFunctions.Reader.annotation typed false rest | none
  _root_.guard (ret == letters "return")
  let (expr, [.punct 59]) ← Scalar.parse text.length 1 values | none
  let post ← AsyncFunctions.Reader.condition [input,result] expr
  return ⟨name,← program typed text.length body,input,result,post⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let f ← decode typed text
  if f.program.plan.valid ∧ f.post.names ⊆ [f.postInput,f.postResult] then some f else none

theorem closed {typed : Bool} {text : List Nat} {f : File} (ok : read typed text = some f) :
    f.program.plan.valid ∧ f.post.names ⊆ [f.postInput,f.postResult] := by
  obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp ok
  split at later
  · cases later; assumption
  · contradiction

end Reader

def readTS := Reader.read true
def readJS := Reader.read false
def Corresponds (ts js : List Nat) (f : File) := readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

theorem readPair_iff {ts js : List Nat} {f : File} :
    readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro accepted
    obtain ⟨a,source,rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨b,target,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · subst b
      cases rest
      exact ⟨source,target⟩
    · contradiction
  · intro pair
    simp [readPair,pair.1,pair.2]

end ECMA.Decorators
