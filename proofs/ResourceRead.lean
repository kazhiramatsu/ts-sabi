import ResourceCode

/- Strict source pair for one async bigint function and its explicit
   postcondition. Await using, computed symbols and async methods must
   survive emission. Helpers emitted by lower targets are not interpreted.
   Both texts must supply the full block and every cleanup statement. -/
namespace ECMA.Resources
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

private def safeLine (line : List Nat) : Bool :=
  AsyncFunctions.Reader.safeLine line &&
  match (lex line).bind List.getLast? with
  | some (.word w) => w != letters "await" && w != letters "using"
  | _ => true

private def binding (w : Ident) : Bool :=
  Effect.Reader.binding w &&
    !["Symbol","SuppressedError","Promise","async","using"].any (fun k => w == letters k)

private def arithmetic (fuel : Nat) (items : List Item) : Option Arithmetic := do
  let (e,[]) ← Scalar.parse fuel 1 items | none
  AsyncFunctions.Reader.arithmetic [xName,logName] e

private def code (fuel : Nat) (items : List Item) : Option Code := do
  let (.word name :: .punct 61 :: value) :: tail := items.splitOnP (Item.atCode 59) | none
  _root_.guard (name == logName)
  let write ← arithmetic fuel value
  match tail with
  | [[]] => return ⟨write,none⟩
  | [.word keyword :: expr,[]] =>
    _root_.guard (keyword == letters "throw")
    return ⟨write,some (← arithmetic fuel expr)⟩
  | _ => none

private def literal (fuel : Nat) (hint : Hint) : List Item → Option Literal
  | [.word keyword] => do
    _root_.guard (keyword == letters "null")
    return .nullish hint
  | [.group 123 [.group 91 [.word sym,.punct 46,.word key],.group 40 [],.group 123 body]] => do
    _root_.guard (sym == letters "Symbol" && key == letters "dispose")
    return .object (if hint == .async then .fallback else .sync) (← code fuel body)
  | [.group 123 [.word modifier,.group 91 [.word sym,.punct 46,.word key],.group 40 [],
      .group 123 body]] => do
    _root_.guard (hint == .async && modifier == letters "async" && sym == letters "Symbol" &&
      key == letters "asyncDispose")
    return .object .async (← code fuel body)
  | _ => none

private def decl (fuel : Nat) (items : List Item) : Option Decl := do
  let (hint,rest) := if items.head?.any (Item.named "await") then
    (Hint.async,items.drop 1) else (Hint.sync,items)
  let .word keyword :: .word name :: .punct 61 :: rhs := rest | none
  _root_.guard (keyword == letters "using" && binding name && name != xName && name != logName)
  return ⟨name,← literal fuel hint rhs⟩

private def scope (fuel : Nat) (nested : Bool) (items : List Item) : Option Program := do
  let [] :: last :: earlier := (items.splitOnP (Item.atCode 59)).reverse | none
  let (statements,fault) ← if last.head?.any (Item.named "throw") then do
    pure (earlier.reverse,some (← arithmetic fuel (last.drop 1)))
    else some ((last :: earlier).reverse,none)
  _root_.guard (!statements.isEmpty && (!nested || fault.isSome))
  let ds ← statements.mapM (decl fuel)
  _root_.guard (ds.map Decl.name).Nodup
  return ⟨ds,fault,nested⟩

-- The fixed handler compares grouped tokens, including every punctuation
-- mark. The final negative instanceof excludes chains deeper than three.
private def same : Nat → Item → Item → Bool
  | 0,_,_ => false
  | n+1,.group a xs,.group b ys =>
    a == b && xs.length == ys.length && (xs.zip ys).all fun (x,y) => same n x y
  | _+1,.word x,.word y => x == y
  | _+1,.punct a,.punct b => a == b
  | _+1,.andOp,.andOp => true
  | _,_,_ => false

private def handler (items : List Item) : Option Unit := do
  let text := letters "catch (e) {
    if (e instanceof SuppressedError && e.suppressed instanceof SuppressedError &&
        !(e.suppressed.suppressed instanceof SuppressedError)) {
      return log + e.error * 100n + e.suppressed.error * 10n + e.suppressed.suppressed;
    }
    throw e;
  }"
  let pattern ← group [] [] (← lex text)
  _root_.guard (same 5 (.group 123 pattern) (.group 123 items))

private def program (fuel : Nat) (items : List Item) : Option Program := do
  let .word kw :: .word log :: .punct 61 :: .word x :: .punct 59 :: rest := items | none
  _root_.guard (kw == letters "let" && log == logName && x == xName)
  match rest with
  | [.group 123 body,.word ret,.word result,.punct 59] =>
    _root_.guard (ret == letters "return" && result == logName)
    scope fuel false body
  | .word start :: .group 123 body :: tail =>
    _root_.guard (start == letters "try")
    handler tail
    scope fuel true body
  | _ => none

private def decode (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  _root_.guard (AsyncFunctions.Reader.contiguous text && (text.splitOnP lineEnd).all safeLine)
  let tokens ← lex text
  _root_.guard (tokens.all AsyncFunctions.Reader.clean)
  let .word pub :: .word modifier :: .word fn :: .word name :: .group 40 params :: rest ←
    group [] [] tokens | none
  _root_.guard (pub == letters "export" && modifier == letters "async" &&
    fn == letters "function" && binding name && !Effect.specName name)
  let param ← AsyncFunctions.Reader.parameter typed params
  _root_.guard (param == xName)
  let .group 123 main :: .word spec :: .word specName :: .group 40 args :: rest ←
    AsyncFunctions.Reader.annotation typed true rest | none
  _root_.guard (spec == letters "function" && specName == name ++ Effect.ensures)
  let [x,y] := args.splitOnP (Item.atCode 44) | none
  let input ← AsyncFunctions.Reader.parameter typed x
  let result ← AsyncFunctions.Reader.parameter typed y
  _root_.guard (input != result)
  let [.group 123 (.word ret :: values)] ← AsyncFunctions.Reader.annotation typed false rest | none
  _root_.guard (ret == letters "return")
  let (expr, [.punct 59]) ← Scalar.parse text.length 1 values | none
  let post ← AsyncFunctions.Reader.condition [input,result] expr
  return ⟨name,← program text.length main,input,result,post⟩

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

end ECMA.Resources
