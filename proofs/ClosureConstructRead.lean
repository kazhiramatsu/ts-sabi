import ClosureConstructExecution

/- A small strict TypeScript/JavaScript grammar for constructible
   functions. The names and shapes of the local objects and getters are
   fixed. The constructor branches, boxed argument, bound argument and
   postcondition contain checked expressions. No global bindings shadow
   the unmodified Object and Reflect intrinsics. -/
namespace ECMA.Closures.Construct
open Objects Source
open AsyncFunctions (Arithmetic Condition)

structure File where
  name : Ident
  program : Program
  postInput : Ident
  postResult : Ident
  post : Condition
  deriving DecidableEq

def Site.valid : Site → Prop
  | .ordinary arg | .alternate arg => arg.names ⊆ [Model.xName]
  | .bound => True

instance (site : Site) : Decidable site.valid := by
  cases site <;> unfold Site.valid <;> infer_instance

def Program.valid : Program → Prop
  | .build b => b.direct.names ⊆ [Model.xName,Model.vName] ∧
      b.alternate.names ⊆ [Model.xName,Model.vName] ∧ b.fixed.names ⊆ [Model.xName] ∧ b.site.valid
  | .arrow | .arrowTarget => True

instance (p : Program) : Decidable p.valid := by
  cases p <;> unfold Program.valid <;> infer_instance

namespace Reader

-- Fixed grammar portions compare full grouped tokens, not prefixes of
-- identifiers or concatenated source text. In particular the lexer
-- distinguishes => and === from separated punctuation.
private def same : Nat → Item → Item → Bool
  | 0,_,_ => false
  | n+1,.group a xs,.group b ys =>
    a == b && xs.length == ys.length && (xs.zip ys).all fun (x,y) => same n x y
  | _+1,.word x,.word y | _+1,.quoted x,.quoted y => x == y
  | _+1,.punct x,.punct y => x == y
  | _+1,.equal a b,.equal c d => a == c && b == d
  | _+1,.arrow,.arrow => true
  | _,_,_ => false

private def consume (literal : String) (items : List Item) : Option (List Item) := do
  let text := letters literal
  let ref ← group [] [] (← lex text)
  let before := items.take ref.length
  _root_.guard (same (text.length+2) (.group 123 ref) (.group 123 before))
  return items.drop ref.length

private def exactText (literal : String) (items : List Item) : Bool :=
  (consume literal items).any List.isEmpty

private def safeLine (line : List Nat) :=
  AsyncFunctions.Reader.safeLine line && (line.dropWhile space).take 2 != letters "=>"

private def contiguous : List Nat → Bool
  | [] => true
  | c :: cs =>
    !([43,60,62].contains c && cs.head?.any space && (cs.dropWhile space).head? == some 61) &&
      contiguous cs

private def clean : Token → Bool
  | .word w => w == [48] || w == [49] || AsyncFunctions.Reader.clean (.word w)
  | _ => true

private def arg (fuel : Nat) (items : List Item) : Option Arithmetic := do
  let (e,[]) ← Scalar.parse fuel 1 items | none
  AsyncFunctions.Reader.arithmetic [Model.xName] e

private def site (fuel : Nat) (items : List Item) : Option Site := do
  if exactText "Bound,[]" items then return .bound
  let .group 91 value :: rest ← consume "Box," items | none
  let n ← arg fuel value
  if rest.isEmpty then return .ordinary n
  _root_.guard (exactText ",Bound" rest)
  return .alternate n

private def builder (typed : Bool) (fuel : Nat) (items : List Item) : Option Builder := do
  let .group 40 params :: .group 123 body :: rest ← consume "function Box" items | none
  _root_.guard (exactText (if typed then "this:{value:bigint},v:bigint" else "v") params)
  let values ← consume "this.value=new.target===Box?" body
  let (direct,.punct 58 :: tail) ← Scalar.parse fuel 1 values | none
  let (alternate,[.punct 59]) ← Scalar.parse fuel 1 tail | none
  let names := [Model.xName,Model.vName]
  let direct ← AsyncFunctions.Reader.arithmetic names direct
  let alternate ← AsyncFunctions.Reader.arithmetic names alternate
  let .group 40 bindArgs :: .punct 59 :: rest ← consume "const Bound=Box.bind" rest | none
  let fixed ← arg fuel (← consume "{value:0n}," bindArgs)
  let rest ← consume "Object.defineProperty(Bound,\"prototype\",{
    get(){hits+=1n;return Box.prototype;}
  });const item=Reflect.construct" rest
  let .group 40 actual :: tail := rest | none
  _root_.guard (exactText ";return item.value+hits;" tail)
  return ⟨direct,alternate,fixed,← site fuel actual⟩

private def program (typed : Bool) (fuel : Nat) (items : List Item) : Option Program := do
  let rest ← consume "let hits=0n;" items
  let arrow := if typed then "const arrow=(v:bigint)=>v+x;" else "const arrow=(v)=>v+x;"
  let array := "const args={get length(){hits+=1n;return 1;},0:x};"
  let finish := "return 0n;}catch{return x+hits;}"
  if rest.head?.any (Item.named "const") then
    _root_.guard (exactText (arrow ++ array ++ "try{Reflect.construct(arrow,args);" ++ finish) rest)
    return .arrow
  if rest.head?.any (Item.named "function") then
    if let some tail := consume "function Box(){}" rest then
      _root_.guard (exactText
        (arrow ++ array ++ "try{Reflect.construct(Box,args,arrow);" ++ finish) tail)
      return .arrowTarget
  return .build (← builder typed fuel rest)

private def decode (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![35,39,47,92,96].contains c)
  _root_.guard (contiguous text && (text.splitOnP lineEnd).all safeLine)
  let tokens ← lex text
  _root_.guard (tokens.all clean)
  let .word pub :: .word fn :: .word name :: .group 40 params :: rest ← group [] [] tokens | none
  _root_.guard (pub == letters "export" && fn == letters "function" && Effect.Reader.binding name &&
    !Effect.specName name && name != letters "Object" && name != letters "Reflect")
  _root_.guard (exactText (if typed then "x:bigint" else "x") params)
  let rest ← if typed then consume ":bigint" rest else some rest
  let .group 123 main :: .word spec :: .word specName :: .group 40 raw :: rest := rest | none
  _root_.guard (spec == letters "function" && specName == name ++ Effect.ensures)
  let [x,y] := raw.splitOnP (Item.atCode 44) | none
  let input ← AsyncFunctions.Reader.parameter typed x
  let result ← AsyncFunctions.Reader.parameter typed y
  _root_.guard (input != result)
  let [.group 123 (.word ret :: values)] ← AsyncFunctions.Reader.annotation typed false rest | none
  _root_.guard (ret == letters "return")
  let (e,[.punct 59]) ← Scalar.parse text.length 1 values | none
  let post ← AsyncFunctions.Reader.condition [input,result] e
  return ⟨name,← program typed text.length main,input,result,post⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let f ← decode typed text
  if f.program.valid ∧ f.post.names ⊆ [f.postInput,f.postResult] then some f else none

theorem closed {typed : Bool} {text : List Nat} {f : File} (ok : read typed text = some f) :
    f.program.valid ∧ f.post.names ⊆ [f.postInput,f.postResult] := by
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

end ECMA.Closures.Construct
