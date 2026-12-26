import ObjectStaticHistory
import ObjectPostRead

/- The exported function is closed over two local classes. Neither
   constructor escapes. Initializers, static blocks and method bodies
   must match the supported grammar in each source independently. -/
namespace ECMA.Objects.Statics
open Source
open Classes (Sign)

namespace Reader

private def clean : List Nat → Bool
  | [] => true
  | 35 :: 110 :: rest => clean rest
  | c :: rest =>
    c < 128 && ![34,35,39,47,92,96].contains c &&
    !([43,45].contains c && rest.head?.any space && (rest.dropWhile space).head? == some 61) &&
    clean rest

private def number : Token → Bool
  | .word w => !numberHead w || w == letters "0n" ||
    (w.getLast? == some 110 && w.head? != some 48 && w.dropLast.all decimalDigit)
  | _ => true

private def literal (raw : List Nat) : Option Int := do
  _root_.guard (raw.head?.any decimalDigit)
  return Int.ofNat (← bigint raw)

private def signed : List Item → Option Int
  | [.word raw] => literal raw
  | [.punct 45, .word raw] => do return -(← literal raw)
  | _ => none

private def annotation (typed : Bool) (ty : String) (items : List Item) :
    Option (List Item) := do
  if !typed then return items
  let .punct 58 :: .word name :: rest := items | none
  _root_.guard (name == letters ty)
  some rest

private def parameter (typed : Bool) (ty : String) (items : List Item) : Option Ident := do
  let .word id :: _ := items | none
  _root_.guard (Effect.Reader.binding id && Post.parameter typed id ty items)
  some id

private def field (typed : Bool) (items : List Item) : Option (Int × List Item × List Item) := do
  let .word kw :: .punct 35 :: .word field :: rest := items | none
  _root_.guard (kw == letters "static" && field == letters "n")
  let rest ← annotation (typed && rest.head?.any (Item.atCode 58)) "bigint" rest
  let .punct 61 :: values := rest | none
  let (literal, more) := values.span (fun t => !t.atCode 59)
  let .punct 59 :: .word block :: .group 123 action :: tail := more | none
  _root_.guard (block == letters "static")
  return (← signed literal, action, tail)

private def sign : Nat → Option Sign
  | 43 => some .add
  | 45 => some .sub
  | _ => none

private def slot : List Item → Option (Sign × List Item)
  | .word receiver :: .punct 46 :: .punct 35 :: .word field :: .punct op :: rhs => do
    _root_.guard (receiver == letters "this" && field == letters "n")
    return (← sign op, rhs)
  | _ => none

private def block (items : List Item) : Option (Sign × List Item) := do
  let [action, []] := items.splitOnP (Item.atCode 59) | none
  let (op, .punct 61 :: rhs) ← slot action | none
  some (op, rhs)

private structure Base where
  start : Int
  op : Sign
  offset : Int
  candidate : Ident

private def base (typed : Bool) (name : Ident) (decl : List Item) : Option Base := do
  let (start, init, members) ← field typed decl
  let (op, literal) ← block init
  let offset ← signed literal
  let .word kw :: .word getter :: .word value :: .group 40 [] :: annot := members | none
  _root_.guard (kw == letters "static" && getter == letters "get" && value == letters "value")
  let .group 123 [.word ret, .word id, .punct 46, .punct 35, .word field, .punct 59] ::
      .word method :: .word has :: .group 40 args :: rest ← annotation typed "bigint" annot | none
  _root_.guard (ret == letters "return" && id == name && field == letters "n" &&
    method == kw && has == letters "has")
  let candidate ← parameter typed "object" args
  let [.group 123 [.word r, .punct 35, .word n, .word inside, .word obj, .punct 59]]
    ← annotation typed "boolean" rest | none
  _root_.guard (r == ret && n == field && inside == letters "in" && obj == candidate)
  return ⟨start, op, offset, candidate⟩

private def fromSuper : List Item → Bool
  | [.word parent, .punct 46, .word key] =>
    parent == letters "super" && key == letters "value"
  | _ => false

private def condition : List Item → Bool
  | [.word parent, .punct 46, .word has, .group 40 [.word receiver], .orOp, .punct 33,
      .group 40 [.punct 35, .word n, .word inside, .word obj]] =>
    parent == letters "super" && has == letters "has" && receiver == letters "this" &&
      n == letters "n" && inside == letters "in" && obj == receiver
  | _ => false

private structure Child where
  start : Int
  op : Sign
  argument : Ident
  update : Sign
  combine : Sign

private def child (typed : Bool) (decl : List Item) : Option Child := do
  let (start, init, members) ← field typed decl
  let (op, inherited) ← block init
  _root_.guard (fromSuper inherited)
  let .word kw :: .word fn :: .group 40 args :: rest := members | none
  _root_.guard (kw == letters "static" && fn == letters "step")
  let argument ← parameter typed "bigint" args
  let [.group 123 (.word test :: .group 40 cond ::
      .group 123 [.word ret, .word zero, .punct 59] :: tail)] ← annotation typed "bigint" rest | none
  _root_.guard (test == letters "if" && condition cond && ret == letters "return" &&
    zero == letters "0n")
  let [change, .word done :: answer, []] := tail.splitOnP (Item.atCode 59) | none
  let (update, [.punct 61, .word input]) ← slot change | none
  let (combine, read) ← slot answer
  _root_.guard (done == ret && input == argument && fromSuper read)
  return ⟨start, op, argument, update, combine⟩

private def value (input id : Ident) : Option Expr :=
  if id == input then some .input
  else if id == letters "initial" then some .initial
  else if id == letters "base" then some .base
  else if id == letters "before" then some .before
  else if id == letters "after" then some .after
  else if id == letters "result" then some .result
  else none

private def arithmetic (input : Ident) : Scalar.Expr → Option Expr
  | .grouped e => arithmetic input e
  | .var id => value input id
  | .big n => some (.literal n)
  | .neg e => do
    let a ← arithmetic input e
    match a with
    | .literal n => return .literal (-n)
    | _ => return .scale (-1) a
  | .binary op l r => do
    let a ← arithmetic input l
    let b ← arithmetic input r
    match op, a, b with
    | .add, _, _ => some (.add a b)
    | .sub, _, _ => some (.sub a b)
    | .mul, .literal n, _ => some (.scale n b)
    | .mul, _, .literal n => some (.scale n a)
    | _, _, _ => none
  | _ => none

private def brand (expr : Scalar.Expr) (expected : Bool) : Option Clause := do
  let .var id := expr.ungroup | none
  if id == letters "baseBrand" then return .brand true expected
  if id == letters "ownBrand" then return .brand false expected
  none

private def clauses (input : Ident) : Scalar.Expr → Option (List Clause)
  | .grouped e => clauses input e
  | .binary .andOp l r => do return (← clauses input l) ++ (← clauses input r)
  | .binary .eq l r => do
    if let .bool b := r.ungroup then return [← brand l b]
    if let .bool b := l.ungroup then return [← brand r b]
    return [.equal (.sub (← arithmetic input l) (← arithmetic input r))]
  | .not e => do return [← brand e false]
  | e => do return [← brand e true]

private def signature (typed : Bool) (input : Ident) (args : List Item) : Bool :=
  let names := [letters "initial", letters "base", letters "before", input, letters "after",
    letters "result", letters "baseBrand", letters "ownBrand"]
  let params := args.splitOnP (Item.atCode 44)
  names.Nodup && params.length == names.length && (names.zip params).all fun (id, arg) =>
    let ty := if id == letters "baseBrand" || id == letters "ownBrand" then "boolean" else "bigint"
    Post.parameter typed id ty arg

def read (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (clean text)
  let tokens ← lex text
  _root_.guard (tokens.all number)
  let .word kw :: .word baseName :: .group 123 lower :: .word second :: .word childName ::
      .word extendsWord :: .word parentName :: .group 123 upper ::
      .word pub :: .word fn :: .word name :: .group 40 params :: rest ← group [] [] tokens | none
  let predName := name ++ letters "_ensures"
  let names := [baseName, childName, name, predName]
  _root_.guard (kw == letters "class" && second == kw && extendsWord == letters "extends" &&
    parentName == baseName && pub == letters "export" && fn == letters "function" &&
    names.all Effect.Reader.binding && decide names.Nodup)
  let a ← base typed baseName lower
  let b ← child typed upper
  let input ← parameter typed "bigint" params
  let .group 123 [.word ret, .word ctor, .punct 46, .word op, .group 40 [.word v], .punct 59] ::
      .word fnSpec :: .word post :: .group 40 args :: tail ← annotation typed "bigint" rest | none
  _root_.guard (input != childName && ret == letters "return" && ctor == childName &&
    op == letters "step" && v == input && fnSpec == fn && post == predName &&
    signature typed input args)
  let [.group 123 (.word finalWord :: expr)] ← annotation typed "boolean" tail | none
  _root_.guard (finalWord == ret)
  let (e, [.punct 59]) ← Scalar.parse text.length 1 expr | none
  let program : Program := ⟨baseName, childName, a.candidate, b.argument, name, input,
    a.start, a.op, a.offset, b.start, b.op, b.update, b.combine⟩
  return ⟨program, ← clauses input e⟩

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

def runFile (reading : Option File) (name : Ident) (c : Client) : Action (List Observation) :=
  match reading with
  | some f => if f.name = name then c.run f.program else unsupported
  | none => unsupported

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ s c,
    let out := Client.outcome f.program s c
    runFile (readTS ts) f.name c s = some out ∧
    runFile (readJS js) f.name c s = some out ∧
    ∀ o ∈ (c.trace f.program).replies, f.holds o = true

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

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (c : Client) :
    runFile (readTS ts) name c = runFile (readJS js) name c := by
  rw [pair.1, pair.2]

theorem Corresponds.private_name (pair : Corresponds ts js f) {name : Ident}
    (hidden : name ≠ f.name) (c : Client) :
    runFile (readTS ts) name c = unsupported ∧ runFile (readJS js) name c = unsupported := by
  simp [runFile, pair.1, pair.2, Ne.symm hidden]

theorem Corresponds.executed (pair : Corresponds ts js f) (s : Heap) (c : Client) :
    let out := c.outcome f.program s
    runFile (readTS ts) f.name c s = some out ∧
    runFile (readJS js) f.name c s = some out := by
  simp [runFile, pair.1, pair.2, Client.executed]

theorem Corresponds.correct (pair : Corresponds ts js f) (verified : f.verify = true) :
    ProgramCorrect ts js := by
  refine ⟨f, pair, fun s c => ?_⟩
  obtain ⟨src, dst⟩ := pair.executed s c
  exact ⟨src, dst, f.history_iff.mp verified c⟩

def Counterexample (ts js : List Nat) (f : File) (o : Observation) : Prop :=
  let c := f.program.replay o.before o.input
  let out := c.outcome f.program (fun _ => {})
  runFile (readTS ts) f.name c (fun _ => {}) = some out ∧
  runFile (readJS js) f.name c (fun _ => {}) = some out ∧
  out.result = .ok [f.program.observe f.program.initial (f.program.seed o.before), o] ∧
  f.holds o = false

theorem Corresponds.exposes {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : Counterexample ts js f o := by
  obtain ⟨src, dst⟩ := pair.executed (fun _ => {}) (f.program.replay o.before o.input)
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  refine ⟨src, dst, ?_, failed⟩
  dsimp only [Client.outcome]
  rw [Program.replayed, ← eq]

theorem Corresponds.refuted {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : ¬ProgramCorrect ts js := by
  rintro ⟨g, other, all⟩
  obtain rfl := Option.some.inj (pair.1.symm.trans other.1)
  let s : Heap := fun _ => {}
  have ok := (all s (f.program.replay o.before o.input)).2.2
  rw [Program.replayed] at ok
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  have yes := ok _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  rw [← eq, failed] at yes
  contradiction

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, yes⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).correct yes
  · rintro ⟨file, pair, all⟩
    have verified := file.history_iff.mpr fun c => (all (fun _ => {}) c).2.2
    simp [check, readPair_iff.mpr pair, verified]

end ECMA.Objects.Statics
