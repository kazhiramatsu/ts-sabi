import AsyncGeneratorConsumerCode
import GeneratorYieldRead

/- The generator is private. The only export is the async consumer.
   The generator's next parameter is undefined. The accumulator and
   item are distinct and cannot shadow the producer in the loop header.
   Both declarations and the assertion must match the emitted text. -/
namespace ECMA.AsyncGenerators.Consumer
open Objects Source
open AsyncFunctions (Arithmetic Condition)

namespace Reader

private def contiguous : List Nat → Bool
  | [] => true
  | c :: cs =>
    !([43,45,42].contains c && cs.head?.any space && (cs.dropWhile space).head? == some 61) &&
      contiguous cs

private def value (fuel : Nat) (names : List Ident) (items : List Item) :
    Option (Arithmetic × List Item) := do
  let (e,.punct 59 :: rest) ← Scalar.parse fuel 1 items | none
  return (← AsyncFunctions.Reader.arithmetic names e,rest)

private def returned (fuel : Nat) (names : List Ident) (items : List Item) :
    Option Arithmetic := do
  let .word ret :: expr := items | none
  _root_.guard (ret == letters "return")
  let (v,[]) ← value fuel names expr | none
  return v

private def assign (fuel : Nat) (names : List Ident) (name : Ident) (items : List Item) :
    Option (Arithmetic × List Item) := do
  if let .punct 61 :: rest := items then return ← value fuel names rest
  let .punct op :: .punct 61 :: rest := items | none
  let (v,tail) ← value fuel names rest
  let updated ← match op with
    | 43 => some (Arithmetic.add (.var name) v)
    | 45 => some (Arithmetic.sub (.var name) v)
    | 42 => some (Arithmetic.mul (.var name) v)
    | _ => none
  return (updated,tail)

private def block (names : List Ident) (acc : Option Ident) : Nat → List Item → Option Statement
  | 0, _ => none
  | _ + 1, [] => some .done
  | fuel + 1, .word kw :: items => do
    if acc == some kw then
      let (v,tail) ← assign fuel names kw items
      return .assign v (← block names acc fuel tail)
    if kw == letters "break" || kw == letters "continue" then
      let [.punct 59] := items | none
      return if kw == letters "break" then .leave else .skip
    if kw == letters "throw" || kw == letters "return" then
      let (v,[]) ← value fuel names items | none
      return if kw == letters "throw" then .raise v else .ret v
    if kw == letters "if" then
      let .group 40 test :: .group 123 yes :: rest := items | none
      let (e,[]) ← Scalar.parse fuel 1 test | none
      let cond ← AsyncFunctions.Reader.condition names e
      let (no,tail) := match rest with
        | .word alt :: .group 123 body :: more =>
          if alt == letters "else" then (body,more) else ([],rest)
        | _ => ([],rest)
      return .branch cond (← block names acc fuel yes) (← block names acc fuel no)
        (← block names acc fuel tail)
    none
  | _, _ => none

private def initial (typed : Bool) (fuel : Nat) (gen param : Ident) (items : List Item) :
    Option (Option Ident × Arithmetic × List Item) := do
  if !items.head?.any (Item.named "let") then return (none,.big 0,items)
  let _ :: .word acc :: tail := items | none
  _root_.guard (Effect.Reader.binding acc && acc != param && acc != gen)
  let expr ← match tail with
    | .punct 61 :: rest => some rest
    | .punct 58 :: .word ty :: .punct 61 :: rest =>
      if typed && ty == letters "bigint" then some rest else none
    | _ => none
  let (v,tail) ← value fuel [param] expr
  return (some acc,v,tail)

private def handler (fuel : Nat) (param : Ident) (raw : List Item) :
    Option (List Item × Option Arithmetic) := do
  if !raw.head?.any (Item.named "try") then return (raw,none)
  let [_,.group 123 main,.word kw,.group 123 body] := raw | none
  _root_.guard (kw == letters "catch")
  return (main,some (← returned fuel [param] body))

private def decode (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  let (first,rest) ← Generators.Yields.Reader.splitMain 0 [] text
  let gen ← Generators.Reader.readPrivateAsync typed first
  _root_.guard (!Effect.specName gen.name && contiguous rest && AsyncFunctions.Reader.contiguous rest &&
    (rest.splitOnP lineEnd).all AsyncFunctions.Reader.safeLine)
  let tokens ← lex rest
  _root_.guard (tokens.all AsyncFunctions.Reader.clean)
  let .word pub :: .word modifier :: .word fn :: .word name :: .group 40 params :: rest ←
    group [] [] tokens | none
  _root_.guard (pub == letters "export" && modifier == letters "async" &&
    fn == letters "function" && Effect.Reader.binding name && !Effect.specName name && gen.name != name)
  let param ← AsyncFunctions.Reader.parameter typed params
  _root_.guard (param != gen.name)
  let .group 123 raw :: .word spec :: .word specName :: .group 40 args :: rest ←
    AsyncFunctions.Reader.annotation typed true rest | none
  _root_.guard (spec == letters "function" && specName == name ++ Effect.ensures)
  let [x,y] := args.splitOnP (Item.atCode 44) | none
  let postInput ← AsyncFunctions.Reader.parameter typed x
  let postResult ← AsyncFunctions.Reader.parameter typed y
  _root_.guard (postInput != postResult)
  let [.group 123 (.word ret :: values)] ← AsyncFunctions.Reader.annotation typed false rest | none
  _root_.guard (ret == letters "return")
  let (e,[.punct 59]) ← Scalar.parse text.length 1 values | none
  let post ← AsyncFunctions.Reader.condition [postInput,postResult] e
  let (main,catcher) ← handler text.length param raw
  let (acc,init,loop) ← initial typed text.length gen.name param main
  let .word kw :: .word aw :: .group 40 header :: .group 123 body :: tail := loop | none
  _root_.guard (kw == letters "for" && aw == letters "await")
  let [.word decl,.word item,.word ofKw,.word target,.group 40 [.word input]] := header | none
  _root_.guard (decl == letters "const" && Effect.Reader.binding item && ofKw == letters "of" &&
    target == gen.name && input == param && item != gen.name && item != param && acc != some item)
  let names := param :: acc.toList
  let stmt ← block (item :: names) acc text.length body
  let finish ← returned text.length names tail
  return ⟨gen,name,param,acc,init,item,stmt,finish,catcher,postInput,postResult,post⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let f ← decode typed text
  if Generators.Yields.stable (Yields.erase f.producer.code) = true ∧
      f.post.names ⊆ [f.postInput,f.postResult] then some f else none

theorem closed {typed : Bool} {text : List Nat} {f : File} (hit : read typed text = some f) :
    Generators.Yields.stable (Yields.erase f.producer.code) = true ∧
      f.post.names ⊆ [f.postInput,f.postResult] := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp hit
  split at ok
  · cases ok; assumption
  · contradiction

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) := readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

def check (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.judge x

def runFile (reading : Option File) (name : Ident) (x : Int) (counts : List Nat) :
    Option AsyncGenerators.State := do
  let f ← reading
  _root_.guard (name == f.name)
  execute f.producer.code x (f.policy x) (f.init x) (f.fallback x) counts

theorem readPair_iff {ts js : List Nat} {f : File} : readPair ts js = some f ↔ Corresponds ts js f := by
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

end ECMA.AsyncGenerators.Consumer
