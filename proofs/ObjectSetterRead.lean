import ObjectSetterSpec
import ObjectLocalSyntax

/- Read the lexical audit cell, local class, proxy, try/catch and
   specification in both languages. The observation at the end reads
   the actual target, and the assignment records the right-hand side.
   Quoted tokens are confined to the literal key in Reflect.set. -/
namespace ECMA.Objects.Setter
open Source

namespace Reader
open Locals.Reader (annotation binding parameter term scalar)

private def clean : List Nat → Bool
  | [] => true
  | c :: rest =>
    c < 128 && ![47,92,96].contains c &&
    (c != 35 || rest.head?.any wordUnit) &&
    !(c == 43 && rest.head?.any space && (rest.dropWhile space).head? == some 61) &&
    clean rest

private def token : Token → Bool
  | .word w => !numberHead w || w == letters "0n" ||
    (w.getLast? == some 110 && w.head? != some 48 && w.dropLast.all decimalDigit)
  | .quoted raw => raw == letters "value"
  | _ => true

private def valid (name : Ident) :=
  binding name && !["Outcome", "audit", "through", "strict", "v", "t", "key", "receiver",
    "proxy", "target", "next", "assigned", "accepted", "threw", "result",
    "Reflect"].any (fun s => name == letters s)

private def optional (typed : Bool) (name ty : String) (raw : List Item) : Bool :=
  if !typed then Post.parameter false (letters name) ty raw
  else match raw with
    | [.word id, .punct 58, .word kind, .punct 124, .word missing] =>
      id == letters name && kind == letters ty && missing == letters "undefined"
    | _ => false

private def outcomeType (typed : Bool) (raw : List Item) : Option (List Item) := do
  if !typed then return raw
  let .word iface :: .word name :: .group 123 fields :: rest := raw | none
  let [assigned, accepted, threw, value, attempts, []] := fields.splitOnP (Item.atCode 59) | none
  _root_.guard (iface == letters "interface" && name == letters "Outcome" &&
    optional true "assigned" "bigint" assigned && optional true "accepted" "boolean" accepted &&
    Post.parameter true (letters "threw") "boolean" threw &&
    Post.parameter true (letters "value") "bigint" value &&
    Post.parameter true (letters "attempts") "bigint" attempts)
  some rest

private def slot (field : Ident) : List Item → Bool
  | [.word self, .punct 46, .punct 35, .word name] =>
    self == letters "this" && name == field
  | _ => false

private def returned (body : List Item) : Option (List Item) := do
  let [.word ret :: expr, []] := body.splitOnP (Item.atCode 59) | none
  _root_.guard (ret == letters "return")
  some expr

private def write (fuel : Nat) (field : Ident) (raw : List Item) : Option Locals.Expr := do
  let [lhs, rhs] := raw.splitOnP (Item.atCode 61) | none
  _root_.guard (slot field lhs)
  term fuel (some (letters "v")) rhs

private structure ClassDef where
  field : Ident
  init : Locals.Expr
  bump : Int
  update : Locals.Expr

private def readClass (typed : Bool) (fuel : Nat) (raw : List Item) : Option ClassDef := do
  let .punct 35 :: .word field :: members := raw | none
  _root_.guard (Effect.Reader.binding field && field != letters "constructor")
  let .punct 59 :: .word ctor :: .group 40 args :: .group 123 body :: .word get ::
      .word value :: .group 40 [] :: more ← annotation typed "bigint" members | none
  let [initial, []] := body.splitOnP (Item.atCode 59) | none
  _root_.guard (ctor == letters "constructor" && Post.parameter typed (letters "v") "bigint" args &&
    get == letters "get" && value == letters "value")
  let [.group 123 getter, .word set, .word id, .group 40 params, .group 123 setter] ←
    annotation typed "bigint" more | none
  _root_.guard (slot field (← returned getter) && set == letters "set" && id == value &&
    Post.parameter typed (letters "v") "bigint" params)
  let [[.word audit, .punct 46, .word key, .punct 43, .punct 61, .word bump], update, []] :=
    setter.splitOnP (Item.atCode 59) | none
  _root_.guard (audit == letters "audit" && key == value && bump.head?.any decimalDigit)
  return ⟨field, ← write fuel field initial, .ofNat (← bigint bump), ← write fuel field update⟩

private def receiver (id : Ident) : Option Bool := do
  if id == letters "t" then return false
  _root_.guard (id == letters "receiver")
  some true

private def route (raw : List Item) : Option Receiver.Get := do
  let [.word reflect, .punct 46, .word set, .group 40 args] := raw | none
  let .word t :: .punct 44 :: .word key :: .punct 44 :: .word v :: rest := args | none
  _root_.guard (reflect == letters "Reflect" && set == letters "set" &&
    t == letters "t" && key == letters "key" && v == letters "v")
  match rest with
  | [] => some .implicitTarget
  | [.punct 44, .word id] => return .explicit (← receiver id)
  | [.punct 44, .word flag, .punct 63, .word a, .punct 58, .word b] =>
    _root_.guard (flag == letters "through")
    return .branch (← receiver a) (← receiver b)
  | _ => none

private def literal (id : Ident) : Option Bool := do
  if id == letters "true" then return true
  _root_.guard (id == letters "false")
  some false

private def trap (raw : List Item) : Option (Receiver.Get × Option Bool) := do
  if raw.isEmpty then return (.missing, none)
  let [.word set, .group 40 [.word t, .punct 44, .word key, .punct 44, .word v,
      .punct 44, .word r], .group 123 body] := raw | none
  _root_.guard (set == letters "set" && t == letters "t" && key == letters "key" &&
    v == letters "v" && r == letters "receiver")
  match body.splitOnP (Item.atCode 59) with
  | [.word ret :: expr, []] =>
    _root_.guard (ret == letters "return")
    return (← route expr, none)
  | [expr, [.word ret, .word flag], []] =>
    _root_.guard (ret == letters "return")
    return (← route expr, some (← literal flag))
  | _ => none

private def assignment : List Item → Bool
  | [.word dst, .punct 61, .word proxy, .punct 46, .word value, .punct 61, .word next, .punct 59] =>
    dst == letters "assigned" && proxy == letters "proxy" && value == letters "value" &&
    next == letters "next"
  | _ => false

private def reflect : List Item → Bool
  | [.word dst, .punct 61, .word obj, .punct 46, .word set,
     .group 40 [.word proxy, .punct 44, .quoted value, .punct 44, .word next], .punct 59] =>
    dst == letters "accepted" && obj == letters "Reflect" && set == letters "set" &&
    proxy == letters "proxy" && value == letters "value" && next == letters "next"
  | _ => false

private def attempt : List Item → Bool
  | [.word test, .group 40 [.word flag], .group 123 yes, .word other, .group 123 no] =>
    test == letters "if" && flag == letters "strict" && assignment yes &&
    other == letters "else" && reflect no
  | _ => false

private def fields : List Item → Bool
  | [.word first, .punct 44, .word second, .punct 44, .word third, .punct 44,
      .word value, .punct 58, .word target, .punct 46, .word key, .punct 44,
      .word attempts, .punct 58, .word audit, .punct 46, .word id] =>
    first == letters "assigned" && second == letters "accepted" && third == letters "threw" &&
    value == letters "value" && target == letters "target" && key == value &&
    attempts == letters "attempts" && audit == letters "audit" && id == value
  | _ => false

private def tail (typed : Bool) (raw : List Item) : Bool :=
  match raw.splitOnP (Item.atCode 59) with
  | [.word a :: assigned, .word b :: accepted, [.word c, .word threw, .punct 61, .word init],
     [.word start, .group 123 action, .word recover,
      .group 123 [.word dest, .punct 61, .word yes, .punct 59], .word ret, .group 123 result], []] =>
    a == letters "let" && b == a && c == a && optional typed "assigned" "bigint" assigned &&
    optional typed "accepted" "boolean" accepted && threw == letters "threw" &&
    init == letters "false" && start == letters "try" && attempt action &&
    recover == letters "catch" && dest == threw && yes == letters "true" &&
    ret == letters "return" && fields result
  | _ => false

private def body (typed : Bool) (fuel : Nat) (name input : Ident) (raw : List Item) :
    Option Program := do
  let .word decl :: .word audit :: .punct 61 :: .group 123 (.word value :: .punct 58 :: start) ::
      .punct 59 :: .word cls :: .word id :: .group 123 members :: .word a :: .word target ::
      .punct 61 :: .word newObj :: .word ctor :: .group 40 args :: .punct 59 :: more := raw | none
  _root_.guard (decl == letters "const" && audit == letters "audit" && value == letters "value" &&
    cls == letters "class" && valid id && id != input && a == decl && target == letters "target" &&
    newObj == letters "new" && ctor == id)
  let .word b :: .word proxy :: .punct 61 :: .word alloc :: .word global ::
      .group 40 [.word obj, .punct 44, .group 123 methods] :: .punct 59 ::
      .word c :: .word next :: .punct 61 :: rest := more | none
  let (expr, .punct 59 :: remaining) := rest.span (fun t => !t.atCode 59) | none
  _root_.guard (b == decl && proxy == letters "proxy" && alloc == newObj &&
    global == letters "Proxy" && obj == target && c == decl && next == letters "next" &&
    tail typed remaining)
  let cls ← readClass typed fuel members
  let (routing, report) ← trap methods
  return ⟨name, input, id, cls.field, ← term fuel (some input) start, cls.bump, cls.init,
    ← term fuel (some input) args, cls.update, ← term fuel (some input) expr, routing, report⟩

private def condition : Scalar.Expr → Option Condition
  | .grouped e => condition e
  | .bool b => some (.lit b)
  | .var id => do
    if id == letters "through" then return .through
    _root_.guard (id == letters "strict")
    some .strict
  | .not e => do return .neg (← condition e)
  | .binary .andOp l r => do return .both (← condition l) (← condition r)
  | .binary .orOp l r => do return .either (← condition l) (← condition r)
  | _ => none

private def choice (fuel : Nat) (leaf : List Item → Option α) (raw : List Item) :
    Option (Choice α) := do
  if let [.group 40 expr] := raw then
    if let [test, branches] := expr.splitOnP (Item.atCode 63) then
      let [yes, no] := branches.splitOnP (Item.atCode 58) | none
      return .branch (← condition (← scalar fuel test)) (← leaf yes) (← leaf no)
  return .constant (← leaf raw)

private def maybe (leaf : List Item → Option α) (raw : List Item) : Option (Option α) := do
  if raw.length == 1 && raw.head?.any (Item.named "undefined") then return none
  return some (← leaf raw)

private def bool : List Item → Option Bool
  | [.word id] => literal id
  | _ => none

private def andOp : Item → Bool
  | .andOp => true
  | _ => false

-- A top-level || would bind outside === and could short-circuit the
-- rest of the postcondition. Parenthesized combinations are allowed.
private def insideEquality : Item → Bool
  | .andOp | .orOp => false
  | _ => true

private def equality (name : String) (raw : List Item) : Option (List Item) := do
  let .word obj :: .punct 46 :: .word field :: .equal true true :: rhs := raw | none
  _root_.guard (obj == letters "result" && field == letters name && rhs.all insideEquality)
  some rhs

private def parameters (typed : Bool) (args : List (List Item)) : Option Ident := do
  let [arg, through, strict] := args | none
  let input ← parameter typed arg
  _root_.guard (valid input && Post.parameter typed (letters "through") "boolean" through &&
    Post.parameter typed (letters "strict") "boolean" strict)
  some input

private def spec (typed : Bool) (fuel : Nat) (name input : Ident) (raw : List Item) :
    Option Postcondition := do
  let .word fn :: .word id :: .group 40 args :: more := raw | none
  let [a, b, c, result] := args.splitOnP (Item.atCode 44) | none
  _root_.guard (fn == letters "function" && id == name ++ letters "_ensures" &&
    (← parameters typed [a,b,c]) == input && Post.parameter typed (letters "result") "Outcome" result)
  let [.group 123 body] ← annotation typed "boolean" more | none
  let [assigned, accepted, threw, value, attempts] := (← returned body).splitOnP andOp | none
  let num := term fuel (some input)
  return ⟨← choice fuel (maybe num) (← equality "assigned" assigned),
    ← choice fuel (maybe bool) (← equality "accepted" accepted),
    ← condition (← scalar fuel (← equality "threw" threw)),
    ← choice fuel num (← equality "value" value), ← num (← equality "attempts" attempts)⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (clean text)
  let tokens ← lex text
  _root_.guard (tokens.all token)
  let .word pub :: .word fn :: .word name :: .group 40 args :: rest ←
    outcomeType typed (← group [] [] tokens) | none
  let input ← parameters typed (args.splitOnP (Item.atCode 44))
  _root_.guard (pub == letters "export" && fn == letters "function" && valid name)
  let .group 123 code :: post ← annotation typed "Outcome" rest | none
  return ⟨← body typed text.length name input code, ← spec typed text.length name input post⟩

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

def runFile (reading : Option File) (name : Ident) (x : Int) (through strict : Bool) : Action Ref :=
  match reading with
  | some f => if name = f.name then (f.program.args x through).invoke strict else unsupported
  | none => unsupported

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ s, Locals.Realm s → ∀ x through strict,
    let out := (f.program.args x through).outcome s strict
    runFile (readTS ts) f.name x through strict s = some out ∧
    runFile (readJS js) f.name x through strict s = some out ∧
    Frame s out.heap ∧
    extract x through strict out = some (f.program.observe x through strict) ∧
    f.holds (f.program.observe x through strict) = true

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

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Int) (through strict : Bool) :
    runFile (readTS ts) name x through strict = runFile (readJS js) name x through strict := by
  rw [pair.1, pair.2]

theorem Corresponds.private_name (pair : Corresponds ts js f) {name : Ident}
    (hidden : name ≠ f.name) (x : Int) (through strict : Bool) :
    runFile (readTS ts) name x through strict = unsupported ∧
    runFile (readJS js) name x through strict = unsupported := by
  simp [runFile, pair.1, pair.2, hidden]

theorem Corresponds.executed (pair : Corresponds ts js f) {s : Heap}
    (ok : Locals.Realm s) (x : Int) (through strict : Bool) :
    let out := (f.program.args x through).outcome s strict
    runFile (readTS ts) f.name x through strict s = some out ∧
    runFile (readJS js) f.name x through strict s = some out ∧
    Frame s out.heap ∧
    extract x through strict out = some (f.program.observe x through strict) := by
  let a := f.program.args x through
  have ran := a.invoked ok strict
  rw [pair.1, pair.2]
  simp only [runFile, ite_true]
  exact ⟨ran, ran, a.frame s strict, a.extracted s x through strict⟩

theorem Corresponds.correct (pair : Corresponds ts js f) (verified : f.verify = true) :
    ProgramCorrect ts js := by
  refine ⟨f, pair, fun s ok x through strict => ?_⟩
  obtain ⟨src, dst, unchanged, observed⟩ := pair.executed ok x through strict
  exact ⟨src, dst, unchanged, observed, f.verify_iff.mp verified x through strict⟩

def Counterexample (ts js : List Nat) (f : File) (o : Observation) : Prop :=
  let s : Heap := fun _ => {}
  let out := (f.program.args o.input o.through).outcome s o.strict
  runFile (readTS ts) f.name o.input o.through o.strict s = some out ∧
  runFile (readJS js) f.name o.input o.through o.strict s = some out ∧
  extract o.input o.through o.strict out = some o ∧ f.holds o = false

theorem Corresponds.exposes {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : Counterexample ts js f o := by
  obtain ⟨src, dst, _, got⟩ := pair.executed (s := fun _ => {}) rfl o.input o.through o.strict
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  exact ⟨src, dst, got.trans (congrArg some eq.symm), failed⟩

theorem Corresponds.refuted {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : ¬ProgramCorrect ts js := by
  rintro ⟨g, other, all⟩
  obtain rfl := Option.some.inj (pair.1.symm.trans other.1)
  have yes := (all (fun _ => {}) rfl o.input o.through o.strict).2.2.2.2
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  rw [← eq, failed] at yes
  contradiction

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, yes⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).correct yes
  · rintro ⟨file, pair, all⟩
    have yes := file.verify_iff.mpr fun x through strict => (all (fun _ => {}) rfl x through strict).2.2.2.2
    simp [check, readPair_iff.mpr pair, yes]

end ECMA.Objects.Setter
