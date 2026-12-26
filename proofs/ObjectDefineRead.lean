import ObjectDefine
import EffectRead

/- Read exactly one exported update to the "value" key of an ordinary
   object. Cell describes the source-level field, with no assumption
   that the run-time descriptor is writable, configurable or even present.
   Builtins and Object.prototype are pristine. Callback parameters stand
   for callable references and are not invoked by defineProperty. -/
namespace ECMA.Objects.Define
open Source

def key : Key := .str [118, 97, 108, 117, 101]

inductive Params where
  | targetOnly
  | data (name : Ident)
  | callbacks (getter setter : Ident)
  deriving DecidableEq

inductive ValueExpr where
  | input | literal (n : Int) | undef
  deriving DecidableEq

def ValueExpr.eval (v : Int) : ValueExpr → Val
  | .input => .big v
  | .literal n => .big n
  | .undef => .undef

inductive MethodExpr where
  | callback | undef
  deriving DecidableEq

def MethodExpr.eval (f : Ref) : MethodExpr → Option Ref
  | .callback => some f
  | .undef => none

structure Literal where
  value : Option ValueExpr := none
  writable : Option Bool := none
  getter : Option MethodExpr := none
  setter : Option MethodExpr := none
  enumerable : Option Bool := none
  configurable : Option Bool := none
  deriving DecidableEq

structure File where
  name : Ident
  target : Ident
  params : Params
  method : Method
  descriptor : Literal
  deriving DecidableEq

def File.request (f : File) (v : Int) (g t : Ref) : Patch :=
  let p := f.descriptor
  ⟨p.value.map (ValueExpr.eval v), p.writable, p.getter.map (MethodExpr.eval g),
    p.setter.map (MethodExpr.eval t), p.enumerable, p.configurable⟩

namespace Reader

private def binding (name : Ident) : Bool :=
  Effect.Reader.binding name && name != letters "Object" && name != letters "Reflect"

private def cell : List Item → Option (List Item)
  | .word decl :: .word name :: .group 123
      [.word field, .punct 63, .punct 58, .word kind, .punct 59] :: rest => do
    _root_.guard (decl == letters "interface" && name == letters "Cell" &&
      field == letters "value" && kind == letters "bigint")
    return rest
  | _ => none

private def annotation (typed : Bool) (kind : String) (items : List Item) : Option (List Item) := do
  if !typed then return items
  let .punct 58 :: .word ty :: rest := items | none
  _root_.guard (ty == letters kind)
  return rest

private def parameter (typed : Bool) (kind : String) (part : List Item) : Option Ident := do
  let .word name :: rest := part | none
  _root_.guard (binding name)
  let [] ← annotation typed kind rest | none
  return name

private def callback (typed setter : Bool) (part : List Item) : Option Ident := do
  let .word name :: rest := part | none
  _root_.guard (binding name)
  if !typed then
    _root_.guard rest.isEmpty
    return name
  let [.punct 58, .group 40 (.word self :: .punct 58 :: .word target :: params),
    .arrow, .word result] := rest | none
  _root_.guard (self == letters "this" && target == letters "Cell")
  if setter then
    let [.punct 44, .word id, .punct 58, .word ty] := params | none
    _root_.guard (binding id && ty == letters "bigint" && result == letters "void")
  else _root_.guard (params.isEmpty && result == letters "bigint")
  return name

private def parameters (typed : Bool) (args : List Item) : Option (Ident × Params) := do
  let head :: rest := args.splitOnP (Item.atCode 44) | none
  let target ← parameter typed "Cell" head
  match rest with
  | [] => return (target, .targetOnly)
  | [one] =>
    let value ← parameter typed "bigint" one
    _root_.guard (target != value)
    return (target, .data value)
  | [first, second] =>
    let g ← callback typed false first
    let t ← callback typed true second
    _root_.guard (target != g && target != t && g != t)
    return (target, .callbacks g t)
  | _ => none

private def decimal (word : List Nat) : Option Int := do
  _root_.guard (word.head?.any decimalDigit && word.dropLast.all decimalDigit &&
    (word.head? != some 48 || word == letters "0n"))
  return Int.ofNat (← bigint word)

private def valueExpr (ps : Params) : List Item → Option ValueExpr
  | [.word word] => do
    if ps = .data word then return .input
    if word == letters "undefined" then return .undef
    return .literal (← decimal word)
  | [.punct 45, .word word] => do return .literal (-(← decimal word))
  | _ => none

private def methodExpr (ps : Params) (setter : Bool) (raw : List Item) : Option MethodExpr := do
  let [.word word] := raw | none
  if word == letters "undefined" then return .undef
  let .callbacks g t := ps | none
  _root_.guard (word == if setter then t else g)
  return .callback

private def flag : List Item → Option Bool
  | [.word word] =>
    if word == letters "true" then some true
    else if word == letters "false" then some false else none
  | _ => none

-- Only pure data fields are allowed in the descriptor literal. Reordered
-- fields have the same meaning. Duplicate fields and spread are rejected.
private def field (ps : Params) (p : Literal) (part : List Item) : Option Literal := do
  let .word label :: rest := part | none
  let expr ← match rest with
    | [] => some part
    | .punct 58 :: rhs => some rhs
    | _ => none
  if label == letters "value" && p.value.isNone then
    return { p with value := some (← valueExpr ps expr) }
  if label == letters "writable" && p.writable.isNone then
    return { p with writable := some (← flag expr) }
  if label == letters "get" && p.getter.isNone then
    return { p with getter := some (← methodExpr ps false expr) }
  if label == letters "set" && p.setter.isNone then
    return { p with setter := some (← methodExpr ps true expr) }
  if label == letters "enumerable" && p.enumerable.isNone then
    return { p with enumerable := some (← flag expr) }
  if label == letters "configurable" && p.configurable.isNone then
    return { p with configurable := some (← flag expr) }
  none

private def descriptor (ps : Params) (raw : List Item) : Option Literal :=
  let parts := raw.splitOnP (Item.atCode 44)
  let entries := if parts.getLast?.any List.isEmpty then parts.dropLast else parts
  entries.foldlM (field ps) {}

private def invocation (target : Ident) (body : List Item) : Option (Method × List Item) := do
  let [.word ret, .word base, .punct 46, .word method, .group 40
      [.word obj, .punct 44, .quoted prop, .punct 44, .group 123 attrs], .punct 59] := body | none
  _root_.guard (ret == letters "return" && method == letters "defineProperty" &&
    obj == target && prop == letters "value")
  if base == letters "Object" then return (.object, attrs)
  if base == letters "Reflect" then return (.reflect, attrs)
  none

def read (typed : Bool) (raw : List Nat) : Option File := do
  _root_.guard (raw.all fun c => c < 128 && ![35,47,92,96].contains c)
  let grouped ← group [] [] (← lex raw)
  let .word pub :: .word fn :: .word name :: .group 40 args :: rest ←
    if typed then cell grouped else some grouped | none
  _root_.guard (pub == letters "export" && fn == letters "function" && binding name)
  let (target, ps) ← parameters typed args
  let .group 123 body :: _ := rest.reverse | none
  let (m, attrs) ← invocation target body
  let [.group 123 _] ← annotation typed (if m = .object then "Cell" else "boolean") rest | none
  return ⟨name, target, ps, m, ← descriptor ps attrs⟩

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

def File.invoke (f : File) (x : Ref) (v : Int) (g t : Ref) : Action Val :=
  f.method.invoke x key (f.request v g t)

def runFile (reading : Option File) (name : Ident) (x : Ref) (v : Int) (g t : Ref) : Action Val :=
  match reading with
  | none => unsupported
  | some f => if f.name = name then f.invoke x v g t else unsupported

-- All ordinary initial heaps, receivers, bigint inputs and callable
-- identities. Result specifies the state change and attribute invariants
-- as well as Reflect's false and either method's abrupt completion.
def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ s x v g t, ∃ out,
    Result f.method s x key (f.request v g t) out ∧
    runFile (readTS ts) f.name x v g t s = some out ∧
    runFile (readJS js) f.name x v g t s = some out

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

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident)
    (x : Ref) (v : Int) (g t : Ref) :
    runFile (readTS ts) name x v g t = runFile (readJS js) name x v g t := by
  rw [pair.1, pair.2]

theorem Corresponds.correct (pair : Corresponds ts js f) : ProgramCorrect ts js := by
  refine ⟨f, pair, fun s x v g t => ?_⟩
  obtain ⟨out, result⟩ := total f.method s x key (f.request v g t)
  refine ⟨out, result, ?_⟩
  simp [runFile, pair.1, pair.2, File.invoke, result.run]

theorem program_iff : (readPair ts js).isSome = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp ok
    exact (readPair_iff.mp found).correct
  · rintro ⟨_, pair, _⟩
    exact Option.isSome_iff_exists.mpr ⟨_, readPair_iff.mpr pair⟩

end ECMA.Objects.Define
