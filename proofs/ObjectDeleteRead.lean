import ObjectDelete
import EffectRead

/- One strict, exported function. Static Cell.value or a computed key
   from the string | symbol domain of a Bag. Reading the JavaScript
   never consults the TypeScript annotation. Both texts independently
   determine the receiver, key source and operation. -/
namespace ECMA.Objects.Delete
open Source

inductive Form where
  | operator | reflect
  deriving DecidableEq

def Form.method : Form → Method
  | .operator => .strict
  | .reflect => .reflect

structure File where
  name : Ident
  target : Ident
  param : Option Ident
  form : Form
  deriving DecidableEq

def valueKey : Key := .str [118, 97, 108, 117, 101]
def File.selected (f : File) (key : Key) := if f.param.isSome then key else valueKey

namespace Reader

private def binding (name : Ident) : Bool :=
  Effect.Reader.binding name && name != letters "Reflect"

private def decl : List Item → Option (Ident × List Item)
  | .word tag :: .word name :: .group 123 fields :: rest => do
    _root_.guard (tag == letters "interface")
    if let [.word field, .punct 63, .punct 58, .word ty, .punct 59] := fields then
      _root_.guard (name == letters "Cell" && field == letters "value" && ty == letters "bigint")
      return (name, rest)
    let [.group 91 [.word id, .punct 58, .word str, .punct 124, .word sym],
      .punct 58, .word ty, .punct 124, .word undef, .punct 59] := fields | none
    _root_.guard (name == letters "Bag" && binding id && str == letters "string" &&
      sym == letters "symbol" && ty == letters "bigint" && undef == letters "undefined")
    return (name, rest)
  | _ => none

private def parameters (decl : Option Ident) (args : List Item) : Option (Ident × Option Ident) := do
  let .word target :: raw := args | none
  _root_.guard (binding target)
  let rest ← match decl with
    | none => some raw
    | some name => do
      let .punct 58 :: .word ty :: inputs := raw | none
      _root_.guard (ty == name)
      some inputs
  if rest.isEmpty then
    _root_.guard (decl.isNone || decl == some (letters "Cell"))
    return (target, none)
  let .punct 44 :: .word param :: kind := rest | none
  _root_.guard (binding param && param != target)
  if decl.isSome then
    let [.punct 58, .word str, .punct 124, .word sym] := kind | none
    _root_.guard (decl == some (letters "Bag") && str == letters "string" && sym == letters "symbol")
  else _root_.guard kind.isEmpty
  return (target, some param)

private def argument : Option Ident → Item → Bool
  | none, .quoted text => text == letters "value"
  | some name, .word id => id == name
  | _, _ => false

private def reference (target : Ident) (param : Option Ident) : List Item → Bool
  | [.word obj, .punct 46, .word k] =>
    obj == target && param.isNone && k == letters "value"
  | [.word obj, .group 91 [key]] => obj == target && argument param key
  | _ => false

private def statement (target : Ident) (param : Option Ident) : List Item → Option Form
  | [.word ret, .word base, .punct 46, .word fn,
      .group 40 [.word obj, .punct 44, key], .punct 59] => do
    _root_.guard (ret == letters "return" && base == letters "Reflect" &&
      fn == letters "deleteProperty" && obj == target && argument param key)
    return .reflect
  | .word ret :: .word op :: rest => do
    _root_.guard (ret == letters "return" && op == letters "delete" && rest.getLast?.any (Item.atCode 59))
    let ref := match rest.dropLast with
      | [.group 40 inner] => inner
      | items => items
    _root_.guard (reference target param ref)
    return .operator
  | _ => none

def read (typed : Bool) (raw : List Nat) : Option File := do
  _root_.guard (raw.all fun c => c < 128 && ![35,47,92,96].contains c)
  let grouped ← group [] [] (← lex raw)
  let (typeName, items) ← if typed then do
    let (name, after) ← decl grouped
    some (some name, after)
  else some (none, grouped)
  let .word pub :: .word fn :: .word name :: .group 40 args :: rest := items | none
  _root_.guard (pub == letters "export" && fn == letters "function" && binding name)
  let (target, param) ← parameters typeName args
  let body ← match typed, rest with
    | true, [.punct 58, .word result, .group 123 body] => do
      _root_.guard (result == letters "boolean")
      some body
    | false, [.group 123 body] => some body
    | _, _ => none
  return ⟨name, target, param, ← statement target param body⟩

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

def File.invoke (f : File) (x : Ref) (key : Key) : Action Val :=
  f.form.method.invoke x (f.selected key)

def runFile (reading : Option File) (name : Ident) (x : Ref) (key : Key) : Action Val :=
  match reading with
  | none => unsupported
  | some f => if f.name = name then f.invoke x key else unsupported

-- A result is guaranteed for every ordinary initial heap. The second
-- invocation has the same completion with no further heap change.
def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ f.form.method ≠ .sloppy ∧ ∀ s x key, ∃ out,
    Result f.form.method s x (f.selected key) out ∧
    runFile (readTS ts) f.name x key s = some out ∧
    runFile (readJS js) f.name x key s = some out ∧
    runFile (readJS js) f.name x key out.heap = some ⟨out.heap, out.result, []⟩

variable {ts js : List Nat} {f : File}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro accepted
    obtain ⟨a, source, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨b, target, rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · subst b
      cases rest
      exact ⟨source, target⟩
    · contradiction
  · intro pair
    simp [readPair, pair.1, pair.2]

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Ref) (key : Key) :
    runFile (readTS ts) name x key = runFile (readJS js) name x key := by
  rw [pair.1, pair.2]

theorem Corresponds.correct (pair : Corresponds ts js f) : ProgramCorrect ts js := by
  refine ⟨f, pair, ?_, fun s x key => ?_⟩
  · cases f.form <;> decide
  · obtain ⟨out, result⟩ := total f.form.method s x (f.selected key)
    refine ⟨out, result, ?_⟩
    simp [runFile, pair.1, pair.2, File.invoke, result.run, result.again]

theorem program_iff : (readPair ts js).isSome = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp ok
    exact (readPair_iff.mp found).correct
  · rintro ⟨_, pair, _⟩
    exact Option.isSome_iff_exists.mpr ⟨_, readPair_iff.mpr pair⟩

end ECMA.Objects.Delete
