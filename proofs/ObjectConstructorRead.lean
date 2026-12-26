import ObjectConstructorSpec
import ObjectLocalSyntax

/- Parameter properties are normalized only in typed source. In the
   emitted code, every generated property declaration and assignment
   must be present in the right class and in the prescribed position. -/
namespace ECMA.Objects.Construction
open Source

namespace Reader
open Locals.Reader (annotation binding items parameter scalar term)

private def adjacent : List Nat → Bool
  | [] => true
  | c :: rest => !([43,45].contains c && rest.head?.any space &&
      (rest.dropWhile space).head? == some 61) && adjacent rest

private def sign : Nat → Option Classes.Sign
  | 43 => some .add
  | 45 => some .sub
  | _ => none

private def literal (raw : List Nat) : Option Int := do
  _root_.guard (raw.head?.any decimalDigit)
  return Int.ofNat (← bigint raw)

private def number : List Item → Option Int
  | [.word raw] => literal raw
  | [.punct 45, .word raw] => do return -(← literal raw)
  | _ => none

private def property (typed : Bool) (id : String) (raw : List Item) : Bool :=
  if !typed then Post.parameter false (letters id) "bigint" raw
  else
    let access := fun kw => ["public", "protected", "private"].any (fun s => letters s == kw)
    match raw with
    | .word flag :: .word readonly :: params =>
      if access flag && readonly == letters "readonly" then
        Post.parameter true (letters id) "bigint" params
      else (access flag || flag == letters "readonly") &&
        Post.parameter true (letters id) "bigint" (.word readonly :: params)
    | _ => false

private def generatedField (typed : Bool) (name : String) (members : List Item) :
    Option (List Item) := do
  if typed then return members
  let .word id :: .punct 59 :: tail := members | none
  _root_.guard (id == letters name)
  some tail

private def generatedWrite (typed : Bool) (name : String) (body : List (List Item)) :
    Option (List (List Item)) := do
  if typed then return body
  let [.word obj, .punct 46, .word id, .punct 61, .word rhs] :: tail := body | none
  _root_.guard (obj == letters "this" && id == letters name && rhs == id)
  some tail

private def privateSlot (id : Ident) : List Item → Bool
  | [.word self, .punct 46, .punct 35, .word field] =>
    self == letters "this" && id == field
  | _ => false

private def inherited : List Item → Bool
  | [.word base, .punct 46, .word name, .group 40 []] =>
    base == letters "super" && name == letters "value"
  | _ => false

private structure Members where
  field : Ident
  initializer : List Item
  args : List (List Item)
  body : List (List Item)
  method : List Item

private def members (typed child : Bool) (raw : List Item) : Option Members := do
  let name := if child then "step" else "seed"
  let .punct 35 :: .word field :: rest ← generatedField typed name raw | none
  _root_.guard (Effect.Reader.binding field && field != letters "constructor")
  let .punct 61 :: terms ← annotation (typed && rest.head?.any (Item.atCode 58)) "bigint" rest
    | none
  let (init, tail) := terms.span (fun t => !t.atCode 59)
  let .punct 59 :: .word ctor :: .group 40 args :: .group 123 body :: method := tail | none
  _root_.guard (ctor == letters "constructor")
  let skip := typed && child && method.head?.any (Item.named "override")
  let .word id :: .group 40 [] :: more := if skip then method.drop 1 else method | none
  _root_.guard (id == letters "value")
  let [.group 123 code] ← annotation typed "bigint" more | none
  let [.word ret :: expr, []] := code.splitOnP (Item.atCode 59) | none
  _root_.guard (ret == letters "return")
  return ⟨field, init, args.splitOnP (Item.atCode 44), body.splitOnP (Item.atCode 59), expr⟩

private structure Base where
  field : Ident
  initial : Int
  op : Classes.Sign
  offset : Int
  early : Bool

private def base (typed : Bool) (raw : List Item) : Option Base := do
  let m ← members typed false raw
  let [arg] := m.args | none
  _root_.guard (property typed "seed" arg && privateSlot m.field m.method)
  let assignment :: tail ← generatedWrite typed "seed" m.body | none
  let [slot, .word obj :: .punct 46 :: .word id :: .punct op :: shift] :=
    assignment.splitOnP (Item.atCode 61) | none
  _root_.guard (privateSlot m.field slot && obj == letters "this" && id == letters "seed")
  let early ← match tail with
    | [[]] => some false
    | [[.word receiver, .punct 46, .word key, .group 40 []], []] => do
      _root_.guard (receiver == obj && key == letters "value")
      some true
    | _ => none
  return ⟨m.field, ← number m.initializer, ← sign op, ← number shift, early⟩

private structure Child where
  field : Ident
  forwarded : Locals.Expr
  update : Classes.Sign
  combine : Classes.Sign

private def child (typed : Bool) (fuel : Nat) (raw : List Item) : Option Child := do
  let m ← members typed true raw
  let [first, second] := m.args | none
  _root_.guard (Post.parameter typed (letters "seed") "bigint" first &&
    property typed "step" second && inherited m.initializer)
  let [.word parent, .group 40 args] :: tail := m.body | none
  _root_.guard (parent == letters "super")
  let [update, []] ← generatedWrite typed "step" tail | none
  let [.word obj, .punct 46, .punct 35, .word id, .punct change,
      .punct 61, .word receiver, .punct 46, .word key] := update | none
  _root_.guard (obj == letters "this" && receiver == obj && key == letters "step" &&
    id == m.field && inherited (m.method.take 4))
  let .punct combine :: slot := m.method.drop 4 | none
  _root_.guard (privateSlot m.field slot)
  return ⟨m.field, ← term fuel (some (letters "seed")) args, ← sign change, ← sign combine⟩

private def optionalBig (typed : Bool) (name : String) (raw : List Item) : Bool :=
  if !typed then Post.parameter false (letters name) "bigint" raw
  else match raw with
    | [.word id, .punct 58, .word big, .punct 124, .word u] =>
      id == letters name && big == letters "bigint" && u == letters "undefined"
    | _ => false

private def signature (typed : Bool) (input : Ident) (raw : List Item) : Option Signature := do
  let first :: result :: rest := raw.splitOnP (Item.atCode 44) | none
  _root_.guard (Post.parameter typed input "bigint" first && input != letters "result")
  if rest.isEmpty then
    _root_.guard (Post.parameter typed (letters "result") "bigint" result)
    return .normal
  let threw :: extra := rest | none
  _root_.guard (optionalBig typed "result" result && input != letters "threw" &&
    Post.parameter typed (letters "threw") "boolean" threw)
  if extra.isEmpty then return .completion
  let [seed, base, step, delta] := extra | none
  _root_.guard (Post.parameter typed (letters "seed") "bigint" seed &&
    Post.parameter typed (letters "base") "bigint" base &&
    optionalBig typed "step" step && optionalBig typed "delta" delta &&
    !["seed", "base", "step", "delta"].any (fun word => input == letters word))
  return .state

private def slot (sig : Signature) (e : Scalar.Expr) : Option Slot := do
  let .var id := e.ungroup | none
  if id == letters "result" then return .result
  _root_.guard (sig == .state)
  if id == letters "seed" then return .seed
  if id == letters "base" then return .base
  if id == letters "step" then return .step
  if id == letters "delta" then return .delta
  none

private def thrown (sig : Signature) (id : Ident) (yes : Bool) : Option (List Clause) := do
  _root_.guard (sig != .normal && id == letters "threw")
  return [.missing .result yes]

private def clauses (sig : Signature) (input : Ident) : Scalar.Expr → Option (List Clause)
  | .grouped e => clauses sig input e
  | .binary .andOp l r => do return (← clauses sig input l) ++ (← clauses sig input r)
  | .var id => thrown sig id true
  | .not e => do
    let .var id := e.ungroup | none
    thrown sig id false
  | .binary op l r => do
    let field ← slot sig l
    if let .var id := r.ungroup then
      if id == letters "undefined" then
        _root_.guard (sig != .normal && (op == .eq || op == .ne))
        return [.missing field (op == .eq)]
    _root_.guard (op == .eq)
    return [.equal field (← Locals.Reader.arithmetic { input := some input } r)]
  | _ => none

def read (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (adjacent text)
  let .word cls :: .word baseName :: .group 123 lower :: .word next :: .word childName ::
      .word extendsWord :: .word parent :: .group 123 upper :: .word pub :: .word kw ::
      .word name :: .group 40 args :: rest ← items text | none
  let names := [name, baseName, childName, name ++ letters "_ensures"]
  _root_.guard (cls == letters "class" && next == cls && extendsWord == letters "extends" &&
    baseName == parent && pub == letters "export" && kw == letters "function" &&
    names.all binding && decide names.Nodup)
  let a ← base typed lower
  let b ← child typed text.length upper
  let input ← parameter typed args
  let .group 123 [.word ret, .word alloc, .word ctor, .group 40 params,
      .punct 46, .word method, .group 40 [], .punct 59] ::
      .word fn :: .word predName :: .group 40 fields :: more ← annotation typed "bigint" rest | none
  _root_.guard (ret == letters "return" && alloc == letters "new" && ctor == childName &&
    ctor != input && method == letters "value" && fn == kw && predName == name ++ letters "_ensures")
  let [first, second] := params.splitOnP (Item.atCode 44) | none
  let x ← term text.length (some input) first
  let y ← term text.length (some input) second
  let sig ← signature typed input fields
  let [.group 123 body] ← annotation typed "boolean" more | none
  let [.word finalWord :: expr, []] := body.splitOnP (Item.atCode 59) | none
  _root_.guard (ret == finalWord)
  let post ← clauses sig input (← scalar text.length expr)
  let program : Program := ⟨baseName, childName, a.field, b.field, name, input,
    a.initial, a.op, a.offset, a.early, b.forwarded, b.update, b.combine, x, y⟩
  return ⟨program, sig, post⟩

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

def check (ts js : List Nat) := (readPair ts js).any File.verify

def runFile (reading : Option File) (name : Ident) (x : Int) : Action Val :=
  match reading with
  | some f => if name = f.name then f.program.invoke x else unsupported
  | none => unsupported

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ s x,
    let out := f.program.outcome s x
    runFile (readTS ts) f.name x s = some out ∧
    runFile (readJS js) f.name x s = some out ∧
    Locals.Frame s out.heap ∧ extract x out = some (f.program.observe x) ∧
    f.holds (f.program.observe x) = true

variable {ts js : List Nat} {f : File}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro accepted
    obtain ⟨a, source, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨b, emission, checked⟩ := Option.bind_eq_some_iff.mp rest
    split at checked
    · cases checked
      subst b
      exact ⟨source, emission⟩
    contradiction
  · intro pair
    simp [readPair, pair.1, pair.2]

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Int) :
    runFile (readTS ts) name x = runFile (readJS js) name x := by
  rw [pair.1, pair.2]

theorem Corresponds.private_name (pair : Corresponds ts js f) {name : Ident}
    (hidden : name ≠ f.name) (x : Int) :
    runFile (readTS ts) name x = unsupported ∧ runFile (readJS js) name x = unsupported := by
  simp [runFile, pair.1, pair.2, hidden]

theorem Corresponds.executed (pair : Corresponds ts js f) (s : Heap) (x : Int) :
    let out := f.program.outcome s x
    runFile (readTS ts) f.name x s = some out ∧
    runFile (readJS js) f.name x s = some out ∧
    Locals.Frame s out.heap ∧ extract x out = some (f.program.observe x) := by
  simp [runFile, pair.1, pair.2, Program.executed, Program.frame, Program.extracted]

theorem Corresponds.correct (pair : Corresponds ts js f) (verified : f.verify = true) :
    ProgramCorrect ts js := by
  refine ⟨f, pair, fun s x => ?_⟩
  obtain ⟨src, dst, frame, observed⟩ := pair.executed s x
  exact ⟨src, dst, frame, observed, f.verify_iff.mp verified x⟩

def Counterexample (ts js : List Nat) (f : File) (o : Observation) : Prop :=
  let s : Heap := fun _ => {}
  let out := f.program.outcome s o.input
  runFile (readTS ts) f.name o.input s = some out ∧
  runFile (readJS js) f.name o.input s = some out ∧
  extract o.input out = some o ∧ f.holds o = false

theorem Corresponds.exposes {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : Counterexample ts js f o := by
  obtain ⟨src, dst, _, got⟩ := pair.executed (fun _ => {}) o.input
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  exact ⟨src, dst, got.trans (congrArg some eq.symm), failed⟩

theorem Corresponds.refuted {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : ¬ProgramCorrect ts js := by
  rintro ⟨g, other, all⟩
  obtain rfl := Option.some.inj (pair.1.symm.trans other.1)
  have yes := (all (fun _ => {}) o.input).2.2.2.2
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  rw [← eq, failed] at yes
  contradiction

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, yes⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).correct yes
  · rintro ⟨file, pair, all⟩
    have verified := file.verify_iff.mpr fun x => (all (fun _ => {}) x).2.2.2.2
    simp [check, readPair_iff.mpr pair, verified]

end ECMA.Objects.Construction
