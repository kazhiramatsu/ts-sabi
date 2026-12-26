import ObjectReceiverSpec
import ObjectLocalSyntax

/- The source and the emission each have a complete reader. The get
   trap can either omit the receiver argument, use the target, forward
   the receiver, or switch between them on the boolean input. No other
   traps are admitted except the two inert getPrototypeOf forms. -/
namespace ECMA.Objects.Receiver
open Source

namespace Reader
open Locals.Reader (annotation binding items parameter term)

private def valid (name : Ident) :=
  binding name && !["Outcome", "target", "proxy", "value", "through", "result",
    "Reflect", "receiver", "t", "key", "other"].any (fun s => name == letters s)

private def optional (typed : Bool) (raw : List Item) : Bool :=
  if !typed then Post.parameter false (letters "value") "bigint" raw
  else match raw with
    | [.word name, .punct 58, .word ty, .punct 124, .word missing] =>
      name == letters "value" && ty == letters "bigint" && missing == letters "undefined"
    | _ => false

private def outcomeType (typed : Bool) (raw : List Item) : Option (List Item) := do
  if !typed then return raw
  let .word iface :: .word name :: .group 123 fields :: rest := raw | none
  let [value, target, same, owns, []] := fields.splitOnP (Item.atCode 59) | none
  _root_.guard (iface == letters "interface" && name == letters "Outcome" && optional true value &&
    Post.parameter true (letters "target") "bigint" target &&
    Post.parameter true (letters "same") "boolean" same &&
    Post.parameter true (letters "owns") "boolean" owns)
  some rest

private def returned (body : List Item) : Option (List Item) := do
  let [.word ret :: expr, []] := body.splitOnP (Item.atCode 59) | none
  _root_.guard (ret == letters "return")
  some expr

private def privateSlot (field : Ident) : List Item → Bool
  | [.word obj, .punct 46, .punct 35, .word slot] =>
    obj == letters "this" && slot == field
  | _ => false

private structure ClassDef where
  name : Ident
  field : Ident
  arg : Ident
  init : Locals.Expr

private def readClass (typed : Bool) (fuel : Nat) (raw : List Item) :
    Option (ClassDef × List Item) := do
  let .word cls :: .word name :: .group 123 (.punct 35 :: .word field :: members) :: rest :=
    raw | none
  _root_.guard (cls == letters "class" && valid name && Effect.Reader.binding field &&
    field != letters "constructor")
  let .punct 59 :: .word ctor :: .group 40 args :: .group 123 body :: .word get ::
      .word value :: .group 40 [] :: more ← annotation typed "bigint" members | none
  let arg ← parameter typed args
  let [lhs, rhs] := body.splitOnP (Item.atCode 61) | none
  let [expr, []] := rhs.splitOnP (Item.atCode 59) | none
  _root_.guard (ctor == letters "constructor" && privateSlot field lhs &&
    get == letters "get" && value == letters "value")
  let .group 123 getter :: .word owns :: .group 40 params :: tail ←
    annotation typed "bigint" more | none
  _root_.guard (privateSlot field (← returned getter) && owns == letters "owns" &&
    Post.parameter typed (letters "other") "object" params)
  let [.group 123 test] ← annotation typed "boolean" tail | none
  let [.punct 35, .word id, .word op, .word other] ← returned test | none
  _root_.guard (id == field && op == letters "in" && other == letters "other")
  return (⟨name, field, arg, ← term fuel (some arg) expr⟩, rest)

private def receiver (id : Ident) : Option Bool := do
  if id == letters "t" then return false
  _root_.guard (id == letters "receiver")
  some true

private def getTrap (items : List Item) : Option Get := do
  let [.word get, .group 40 [.word t, .punct 44, .word k, .punct 44, .word r],
      .group 123 body] := items | none
  let [.word reflect, .punct 46, .word op, .group 40 args] ← returned body | none
  let .word target :: .punct 44 :: .word key :: rest := args | none
  _root_.guard (get == letters "get" && t == letters "t" && k == letters "key" &&
    r == letters "receiver" && reflect == letters "Reflect" && op == get && target == t && key == k)
  match rest with
  | [] => some .implicitTarget
  | [.punct 44, .word id] => return .explicit (← receiver id)
  | [.punct 44, .word flag, .punct 63, .word a, .punct 58, .word b] =>
    _root_.guard (flag == letters "through")
    return .branch (← receiver a) (← receiver b)
  | _ => none

private def parentTrap (items : List Item) : Option Parent := do
  let [.word name, .group 40 [.word t], .group 123 body] := items | none
  _root_.guard (name == letters "getPrototypeOf" && t == letters "t")
  match ← returned body with
  | [.word n] =>
    _root_.guard (n == letters "null")
    return .hidden
  | [.word reflect, .punct 46, .word op, .group 40 [.word arg]] =>
    _root_.guard (reflect == letters "Reflect" && op == name && arg == t)
    return .reflect
  | _ => none

private def traps (raw : List Item) : Option (Get × Parent) := do
  if raw.isEmpty then return (.missing, .missing)
  match raw.splitOnP (Item.atCode 44) with
  | [one] =>
    if one.head?.any (Item.named "get") then return (← getTrap one, .missing)
    return (.missing, ← parentTrap one)
  | [a, b] => return (← getTrap a, ← parentTrap b)
  | _ => none

private def attempt (typed : Bool) (code : List Item) : Option (List Item) := do
  let .word decl :: rest := code | none
  let (arg, tail) := rest.span (fun t => !t.atCode 59)
  let .punct 59 :: .word start :: .group 123 [.word v, .punct 61, .word p, .punct 46,
      .word key, .punct 59] :: .word recover :: .group 123 [.word dest, .punct 61,
      .word missing, .punct 59] :: more := tail | none
  _root_.guard (decl == letters "let" && optional typed arg && start == letters "try" &&
    v == letters "value" && p == letters "proxy" && key == v && recover == letters "catch" &&
    dest == v && missing == letters "undefined")
  let [.group 123 fields] ← returned more | none
  some fields

private def resultFields (cls : Ident) (raw : List Item) : Bool :=
  match raw.splitOnP (Item.atCode 44) with
  | [[.word v], [.word target, .punct 58, .word recv, .punct 46, .word value],
     [.word same, .punct 58, .word proxy, .word op, .word id],
     [.word owns, .punct 58, .word self, .punct 46, .word method, .group 40 [.word other]]] =>
    v == letters "value" && target == letters "target" && recv == target && value == v &&
    same == letters "same" && proxy == letters "proxy" && op == letters "instanceof" && id == cls &&
    owns == letters "owns" && self == target && method == owns && other == proxy
  | _ => false

private def body (typed : Bool) (fuel : Nat) (cls input : Ident) (code : List Item) :
    Option (Locals.Expr × Get × Parent) := do
  let .word decl :: .word target :: .punct 61 :: .word alloc :: .word ctor :: .group 40 args ::
      .punct 59 :: .word next :: .word wrapper :: .punct 61 :: .word construct :: .word proxy ::
      .group 40 [.word recv, .punct 44, .group 123 methods] :: .punct 59 :: more := code | none
  _root_.guard (decl == letters "const" && target == letters "target" && alloc == letters "new" &&
    ctor == cls && next == decl && wrapper == letters "proxy" && construct == alloc &&
    proxy == letters "Proxy" && recv == target && resultFields cls (← attempt typed more))
  return (← term fuel (some input) args, ← traps methods)

private def andOp : Item → Bool
  | .andOp => true
  | _ => false

private def equality (name : String) (raw : List Item) : Option (List Item) := do
  let .word obj :: .punct 46 :: .word field :: .equal true true :: right := raw | none
  _root_.guard (obj == letters "result" && field == letters name)
  some right

private def expected (fuel : Nat) (input : Ident) (raw : List Item) :
    Option (Option Locals.Expr) := do
  let rhs ← equality "value" raw
  if rhs.length == 1 && rhs.head?.any (Item.named "undefined") then return none
  return some (← term fuel (some input) rhs)

private def boolean (name : String) (raw : List Item) : Option Bool := do
  let (positive, rest) := match raw with
    | .punct 33 :: tail => (false, tail)
    | _ => (true, raw)
  let [.word obj, .punct 46, .word field] := rest | none
  _root_.guard (obj == letters "result" && field == letters name)
  some positive

private def parameters (typed : Bool) (args : List (List Item)) : Option Ident := do
  let [arg, flag] := args | none
  let input ← parameter typed arg
  _root_.guard (valid input && Post.parameter typed (letters "through") "boolean" flag)
  some input

private def specification (typed : Bool) (fuel : Nat) (name input : Ident) (raw : List Item) :
    Option Postcondition := do
  let .word fn :: .word post :: .group 40 args :: rest := raw | none
  let [a, b, result] := args.splitOnP (Item.atCode 44) | none
  _root_.guard (fn == letters "function" && post == name ++ letters "_ensures" &&
    (← parameters typed [a, b]) == input && Post.parameter typed (letters "result") "Outcome" result)
  let [.group 123 code] ← annotation typed "boolean" rest | none
  let [target, same, owns, [.group 40 (.word flag :: .punct 63 :: choices)]] :=
    (← returned code).splitOnP andOp | none
  _root_.guard (flag == letters "through")
  let [yes, no] := choices.splitOnP (Item.atCode 58) | none
  return ⟨← term fuel (some input) (← equality "target" target), ← boolean "same" same,
    ← boolean "owns" owns, ← expected fuel input yes, ← expected fuel input no⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let (cls, .word pub :: .word fn :: .word name :: .group 40 args :: tail) ←
    readClass typed text.length (← outcomeType typed (← items text)) | none
  let input ← parameters typed (args.splitOnP (Item.atCode 44))
  _root_.guard (pub == letters "export" && fn == letters "function" && valid name &&
    cls.name != name && cls.name != name ++ letters "_ensures" && cls.name != input)
  let .group 123 code :: post ← annotation typed "Outcome" tail | none
  let (actual, get, parent) ← body typed text.length cls.name input code
  let p : Program := ⟨name, input, cls.name, cls.field, cls.arg, cls.init, actual, get, parent⟩
  return ⟨p, ← specification typed text.length name input post⟩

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

def runFile (reading : Option File) (name : Ident) (x : Int) (through : Bool) : Action Ref :=
  match reading with
  | some f => if name = f.name then f.program.invoke x through else unsupported
  | none => unsupported

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ s, Locals.Realm s → ∀ x through,
    let out := f.program.outcome s x through
    runFile (readTS ts) f.name x through s = some out ∧
    runFile (readJS js) f.name x through s = some out ∧
    (∀ r, r ∉ [2,3,7,8,9,12] → out.heap r = s r) ∧
    extract x through out = some (f.program.observe x through) ∧
    f.holds (f.program.observe x through) = true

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

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Int) (through : Bool) :
    runFile (readTS ts) name x through = runFile (readJS js) name x through := by
  rw [pair.1, pair.2]

theorem Corresponds.private_name (pair : Corresponds ts js f) {name : Ident}
    (hidden : name ≠ f.name) (x : Int) (through : Bool) :
    runFile (readTS ts) name x through = unsupported ∧ runFile (readJS js) name x through = unsupported := by
  simp [runFile, pair.1, pair.2, hidden]

theorem Corresponds.executed (pair : Corresponds ts js f) {s : Heap}
    (ok : Locals.Realm s) (x : Int) (through : Bool) :
    let out := f.program.outcome s x through
    runFile (readTS ts) f.name x through s = some out ∧
    runFile (readJS js) f.name x through s = some out ∧
    (∀ r, r ∉ [2,3,7,8,9,12] → out.heap r = s r) ∧
    extract x through out = some (f.program.observe x through) := by
  obtain ⟨ran, got, unchanged⟩ := f.program.executed ok x through
  simp only [runFile, pair.1, pair.2, ite_true, ran]
  exact ⟨True.intro, True.intro, unchanged, got⟩

theorem Corresponds.correct (pair : Corresponds ts js f) (verified : f.verify = true) :
    ProgramCorrect ts js := by
  refine ⟨f, pair, fun s ok x through => ?_⟩
  obtain ⟨src, dst, unchanged, observed⟩ := pair.executed ok x through
  exact ⟨src, dst, unchanged, observed, f.verify_iff.mp verified x through⟩

def Counterexample (ts js : List Nat) (f : File) (o : Observation) : Prop :=
  let s : Heap := fun _ => {}
  let out := f.program.outcome s o.input o.through
  runFile (readTS ts) f.name o.input o.through s = some out ∧
  runFile (readJS js) f.name o.input o.through s = some out ∧
  extract o.input o.through out = some o ∧ f.holds o = false

theorem Corresponds.exposes {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : Counterexample ts js f o := by
  obtain ⟨src, dst, _, got⟩ := pair.executed (s := fun _ => {}) rfl o.input o.through
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  exact ⟨src, dst, got.trans (congrArg some eq.symm), failed⟩

theorem Corresponds.refuted {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : ¬ProgramCorrect ts js := by
  rintro ⟨g, other, all⟩
  obtain rfl := Option.some.inj (pair.1.symm.trans other.1)
  have yes := (all (fun _ => {}) rfl o.input o.through).2.2.2.2
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  rw [← eq, failed] at yes
  contradiction

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, yes⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).correct yes
  · rintro ⟨file, pair, all⟩
    have yes := file.verify_iff.mpr fun x through => (all (fun _ => {}) rfl x through).2.2.2.2
    simp [check, readPair_iff.mpr pair, yes]

end ECMA.Objects.Receiver
