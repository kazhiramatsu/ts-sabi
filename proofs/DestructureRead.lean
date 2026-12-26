import Destructure
import AsyncRead

/- One exported bigint function and its private postcondition. The
   implementation has const bindings and one final return. Both readers
   require all input to be consumed, including every pattern, initializer
   and expression in a default that is not selected at run time. -/
namespace ECMA.Destructure
open Source

structure File where
  name : Ident
  param : Ident
  code : Code
  result : AsyncFunctions.Arithmetic
  postInput : Ident
  postResult : Ident
  post : AsyncFunctions.Condition
  deriving DecidableEq

namespace Reader

-- A numeric token is either a decimal bigint or a canonical nonnegative
-- decimal index. The latter is accepted only within element access.
private def clean : Token → Bool
  | .word w =>
    if !numberHead w then true else
      let digits := if w.getLast? == some 110 then w.dropLast else w
      !digits.isEmpty && digits.all decimalDigit && (digits == [48] || digits.head? != some 48)
  | _ => true

-- Split punctuation must not coalesce into an ellipsis. The unescaped
-- ASCII restriction also excludes comments and string or template code.
private def dots : List Nat → Bool
  | [] => true
  | n :: rest =>
    !(n == 46 && rest.head?.any space && (rest.dropWhile space).head? == some 46) && dots rest

-- Missing properties become undefined. Exclude names whose lookup on
-- an ordinary object could instead select an Object.prototype member.
private def key (name : Ident) :=
  Effect.Reader.binding name &&
    !["__proto__", "constructor", "valueOf", "toString", "toLocaleString", "hasOwnProperty",
      "isPrototypeOf", "propertyIsEnumerable", "__defineGetter__", "__defineSetter__",
      "__lookupGetter__", "__lookupSetter__"].any fun s => name == letters s

private def scalar : Scalar.Expr → Option Term
  | .var name => do
    if name == letters "undefined" then return .undef
    _root_.guard (Effect.Reader.binding name)
    some (.var name)
  | .big n => some (.big n)
  | .grouped inner => scalar inner
  | .neg inner => do some (.unary .neg (← scalar inner))
  | .field obj k => do
    _root_.guard (key k)
    some (.unary (.get k) (← scalar obj))
  | .access obj index => do
    let .natural _ n := index.ungroup | none
    some (.unary (.atIndex n) (← scalar obj))
  | .binary kind l r => do
    let op ← match kind with
      | .add => some Op.add
      | .sub => some .sub
      | .mul => some .mul
      | _ => none
    some (.binary (.op op) (← scalar l) (← scalar r))
  | _ => none

private def split (raw : List Item) : List (List Item) × Bool :=
  let pieces := raw.splitOnP (Item.atCode 44)
  if pieces.getLast?.any List.isEmpty then (pieces.dropLast, !raw.isEmpty) else (pieces, false)

private def unpack : List Item → Option (List Item)
  | .punct 46 :: .punct 46 :: .punct 46 :: tail => some tail
  | _ => none

private def nextField (binding : Bool) (part : List Item) : Option (Ident × List Item) := do
  let .word name :: rest := part | none
  _root_.guard (key name)
  match rest with
  | [] => some (name, part)
  | .punct 58 :: inner => some (name, inner)
  | .punct 61 :: _ => if binding then some (name, part) else none
  | _ => none

private def value : Nat → List Item → Option Term
  | 0, _ => none
  | fuel + 1, [.group 40 inner] => value fuel inner
  | fuel + 1, [.group 91 raw] => do
    let items ← (split raw).1.mapM fun part => do
      if let some tail := unpack part then
        return (Binary.arraySpread, ← value fuel tail)
      return (.item, ← value fuel part)
    some (items.foldr (fun (op, item) later => .binary op item later) .array)
  | fuel + 1, [.group 123 raw] => do
    let items ← (split raw).1.mapM fun part => do
      if let some tail := unpack part then
        return (Binary.objectSpread, ← value fuel tail)
      let (name, inner) ← nextField false part
      return (.field name, ← value fuel inner)
    some (items.foldl (fun prior (op, item) => .binary op prior item) .obj)
  | fuel + 1, raw => do
    let (e, []) ← Scalar.parse (fuel + 1) 1 raw | none
    scalar e

private def defaulted (fuel : Nat) (pat : Pattern) : List Item → Option Pattern
  | [] => some pat
  | .punct 61 :: rhs => do some (.defaulted pat (← value fuel rhs))
  | _ => none

private def terminal (array : Bool) (raw : List Item) :
    Option (List (List Item) × Pattern) := do
  let (pieces, trailing) := split raw
  if let some tail := pieces.getLast?.bind unpack then
    let [.word id] := tail | none
    _root_.guard (!trailing && Effect.Reader.binding id)
    return (pieces.dropLast, if array then .arrayRest id else .objectRest id)
  some (pieces, if array then .arrayEnd else .objectEnd)

private def pattern : Nat → List Item → Option Pattern
  | 0, _ => none
  | fuel + 1, .word name :: rest => do
    _root_.guard (Effect.Reader.binding name)
    defaulted fuel (.bind name) rest
  | fuel + 1, .group 91 raw :: rest => do
    let (parts, last) ← terminal true raw
    let entries ← parts.mapM fun part =>
      if part.isEmpty then some Pattern.ignore else pattern fuel part
    defaulted fuel (entries.foldr Pattern.arrayMore last) rest
  | fuel + 1, .group 123 raw :: rest => do
    let (parts, last) ← terminal false raw
    let entries ← parts.mapM fun part => do
      let (name, inner) ← nextField true part
      some (name, ← pattern fuel inner)
    defaulted fuel (entries.foldr (fun (name, pat) later => .objectMore name pat later) last) rest
  | _, _ => none

private def block : Nat → List Item → Option Code
  | fuel + 1, .word kw :: items => do
    let (raw, tail) := items.span fun t => !t.atCode 59
    let .punct 59 :: rest := tail | none
    if kw == letters "return" then
      _root_.guard rest.isEmpty
      return .ret (← value fuel raw)
    _root_.guard (kw == letters "const")
    let binding :: .punct 61 :: expr := raw | none
    let target ← pattern fuel [binding]
    return .bind target (← value fuel expr) (← block fuel rest)
  | _, _ => none


-- Check dormant defaults too. A name becomes available only after its
-- binding, so defaults can see earlier entries but cannot read ahead.
private def inScope (names : List Ident) : Term → Bool
  | .var n => names.contains n
  | .unary _ e => inScope names e
  | .binary _ l r => inScope names l && inScope names r
  | _ => true

private def bindings (names : List Ident) : Pattern → Option (List Ident)
  | .bind n | .arrayRest n | .objectRest n =>
    if names.contains n then none else some (n :: names)
  | .defaulted p e => do
    _root_.guard (inScope names e)
    bindings names p
  | .arrayMore head tail | .objectMore _ head tail => do
    let next ← bindings names head
    bindings next tail
  | .ignore | .arrayEnd | .objectEnd => some names

private def closedCode (names : List Ident) : Code → Bool
  | .ret t => inScope names t
  | .bind p t tail => inScope names t && (bindings names p).any fun next => closedCode next tail

private def annotation (typed : Bool) (items : List Item) : Option (List Item) := do
  if !typed then return items
  let .punct 58 :: .word b :: tail := items | none
  _root_.guard (b == letters "bigint")
  return tail

private def decode (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  _root_.guard (dots text && AsyncFunctions.Reader.contiguous text)
  let tokens ← lex text
  _root_.guard (tokens.all clean)
  let .word pub :: .word fn :: .word name :: .group 40 params :: rest ←
    group [] [] tokens | none
  _root_.guard (pub == letters "export" && fn == letters "function" &&
    Effect.Reader.binding name && !Effect.specName name)
  let param ← AsyncFunctions.Reader.parameter typed params
  let .group 123 main :: .word spec :: .word specName :: .group 40 args :: rest ←
    annotation typed rest | none
  _root_.guard (spec == letters "function" && specName == name ++ Effect.ensures)
  let [x,y] := args.splitOnP (Item.atCode 44) | none
  let postInput ← AsyncFunctions.Reader.parameter typed x
  let postResult ← AsyncFunctions.Reader.parameter typed y
  _root_.guard (postInput != postResult)
  let [.group 123 (.word ret :: values)] ← AsyncFunctions.Reader.annotation typed false rest | none
  _root_.guard (ret == letters "return")
  let (expr, [.punct 59]) ← Scalar.parse text.length 1 values | none
  let post ← AsyncFunctions.Reader.condition [postInput, postResult] expr
  let code ← block (text.length + 1) main
  _root_.guard (closedCode [param] code)
  let result ← code.compile param
  return ⟨name, param, code, result, postInput, postResult, post⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let f ← decode typed text
  if f.code.compile f.param = some f.result ∧ f.result.names ⊆ [f.param] ∧
    f.post.names ⊆ [f.postInput, f.postResult] then some f else none

theorem closed {text : List Nat} {typed : Bool} {f : File} (h : read typed text = some f) :
    f.code.compile f.param = some f.result ∧ f.result.names ⊆ [f.param] ∧
    f.post.names ⊆ [f.postInput, f.postResult] := by
  obtain ⟨_, _, later⟩ := Option.bind_eq_some_iff.mp h
  split at later
  · cases later; assumption
  · contradiction

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) := readTS ts = some f ∧ readJS js = some f

-- Equality covers the entire body, including entries never read again.
-- Matching only the compiled arithmetic expression would miss such edits.
def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

def File.locals (f : File) (x : Int) := Effect.put (fun _ => 0) f.param x
def File.args (f : File) (x y : Int) :=
  Effect.put (Effect.put (fun _ => 0) f.postInput x) f.postResult y
def File.output (f : File) (x : Int) := f.result.eval (f.locals x)
def File.judge (f : File) (x : Int) := f.post.eval (f.args x (f.output x))

def check (ts js : List Nat) (x : Int) := (readPair ts js).map fun f => f.judge x

-- Execute all initializers and pattern steps with concrete integers.
def runFile (reading : Option File) (name : Ident) (x : Int) : Option Int := do
  let f ← reading
  _root_.guard (name == f.name)
  f.code.run f.param x

def File.Meets (f : File) (x y : Int) : Prop :=
  Effect.Evaluates [f.postInput, f.postResult] [] (f.args x y) f.post.expr (.ok (.bool true))

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x : Int, ∃ y : Int,
    runFile (readTS ts) f.name x = some y ∧ runFile (readJS js) f.name x = some y ∧
    Effect.Evaluates [f.param] [] (f.locals x) f.result.expr (.ok (.big y)) ∧ f.Meets x y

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

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Int) :
    runFile (readTS ts) name x = runFile (readJS js) name x := by
  rw [pair.1, pair.2]

theorem Corresponds.total (pair : Corresponds ts js f) (x : Int) :
    runFile (readTS ts) f.name x = some (f.output x) ∧
    runFile (readJS js) f.name x = some (f.output x) ∧
    Effect.Evaluates [f.param] [] (f.locals x) f.result.expr (.ok (.big (f.output x))) := by
  obtain ⟨compiled, names, _⟩ := Reader.closed pair.1
  have ran : f.code.run f.param x = some (f.output x) := Code.agrees compiled x
  exact ⟨by simp [runFile, pair.1, _root_.guard, ran],
    by simp [runFile, pair.2, _root_.guard, ran],
    Effect.evaluate_sound (f.result.agrees (f.locals x) names)⟩

theorem Corresponds.post_iff (pair : Corresponds ts js f) (x y : Int) :
    f.Meets x y ↔ f.post.eval (f.args x y) = true := by
  have actual := Effect.evaluate_sound (f.post.agrees (f.args x y) (Reader.closed pair.1).2.2)
  constructor
  · intro proof
    simpa using Effect.Evaluates.unique actual proof
  · intro ok
    rw [ok] at actual
    exact actual

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ x : Int, f.judge x = true := by
  constructor
  · rintro ⟨other, also, proof⟩ x
    obtain rfl : other = f := Option.some.inj (also.1.symm.trans pair.1)
    obtain ⟨y, source, _, _, ok⟩ := proof x
    obtain rfl := Option.some.inj (source.symm.trans (pair.total x).1)
    exact (pair.post_iff x _).mp ok
  · intro verified
    refine ⟨f, pair, fun x => ?_⟩
    obtain ⟨source, target, result⟩ := pair.total x
    exact ⟨f.output x, source, target, result, (pair.post_iff x _).mpr (verified x)⟩

theorem verify (parsed : readPair ts js = some f) (verified : ∀ x : Int, f.judge x = true) :
    ProgramCorrect ts js :=
  (readPair_iff.mp parsed).correct.mpr verified

theorem program_iff : ProgramCorrect ts js ↔ ∀ x : Int, check ts js x = some true := by
  constructor
  · rintro ⟨file, pair, proof⟩
    intro x
    simp [check, readPair_iff.mpr pair, pair.correct.mp ⟨file, pair, proof⟩ x]
  · intro accepted
    obtain ⟨file, parsed, _⟩ := Option.map_eq_some_iff.mp (accepted 0)
    apply verify parsed
    intro x
    simpa [check, parsed] using accepted x

theorem failed_at (x : Int) (failed : check ts js x = some false) : ¬ ProgramCorrect ts js := by
  intro valid
  rw [program_iff.mp valid x] at failed
  contradiction

end ECMA.Destructure
