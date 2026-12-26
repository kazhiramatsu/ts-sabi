import LoopControl
import AsyncRead

/- An exported bigint function with at most one loop and at most two
   mutable locals. A private boolean _ensures is mandatory.
   An optional _invariant takes the input and the locals in declaration
   order. The header binding of a for is in scope only within the loop.
   Type annotations are consumed exclusively by the TypeScript reader. -/
namespace ECMA.Loops
open Source AsyncFunctions

def Layout.names (frame : Layout) : List Ident :=
  [frame.input] ++ (if frame.first.isEmpty then [] else [frame.first]) ++
    (if frame.second.isEmpty then [] else [frame.second]) ++
    frame.catches.map Prod.fst

structure File where
  name : Ident
  loop : Loop
  invariant : Option Condition
  postInput : Ident
  postResult : Ident
  post : Condition
  deriving DecidableEq

namespace Reader

-- A declaration or expression may span lines at punctuation. Requiring
-- an explicit delimiter after an identifier also rules out splitting
-- return, throw, labelled jumps and postfix updates across a line.
private def safeLine (line : List Nat) : Bool :=
  match (lex line).bind List.getLast? with
  | some (.word w) => ["do", "try", "finally", "else"].any fun k => w == letters k
  | _ => true

private def contiguous : List Nat → Bool
  | [] => true
  | c :: cs =>
    !([42,43,45,60,62].contains c && cs.head?.any space &&
      (cs.dropWhile space).head? == some 61) && contiguous cs

private def readItems (text : List Nat) : Option (List Item) := do
  _root_.guard (text.all fun c => c < 128 && ![0,34,35,39,47,92,96].contains c)
  _root_.guard (contiguous text && (text.splitOnP lineEnd).all safeLine)
  let raw ← lex text
  _root_.guard (raw.all AsyncFunctions.Reader.clean)
  group [] [] raw

private def arithmetic (fuel : Nat) (names : List Ident) (raw : List Item) : Option Arithmetic := do
  let (expr, []) ← Scalar.parse fuel 1 raw | none
  AsyncFunctions.Reader.arithmetic names expr

private def condition (fuel : Nat) (names : List Ident) (raw : List Item) : Option Condition := do
  let (expr, []) ← Scalar.parse fuel 1 raw | none
  AsyncFunctions.Reader.condition names expr

private def line (items : List Item) : Option (List Item × List Item) := do
  let (stmt, .punct 59 :: tail) := items.span fun t => !t.atCode 59 | none
  some (stmt, tail)

private def returned : List Item → Option (List Item)
  | .word kw :: items => do
    _root_.guard (kw == letters "return")
    let (raw, []) ← line items | none
    some raw
  | _ => none

private def slot (frame : Layout) (name : Ident) : Option Slot := do
  _root_.guard (Effect.Reader.binding name)
  if name == frame.first then return .first
  if name == frame.second then return .second
  none

private def update (fuel : Nat) (frame : Layout) : List Item → Option Update
  | [.increment, .word n] | [.word n, .increment] => do
    some ⟨← slot frame n, .add (.var n) (.big 1)⟩
  | [.decrement, .word n] | [.word n, .decrement] => do
    some ⟨← slot frame n, .sub (.var n) (.big 1)⟩
  | .word n :: .punct 61 :: rhs => do
    some ⟨← slot frame n, ← arithmetic fuel frame.names rhs⟩
  | .word n :: .punct op :: .punct 61 :: rhs => do
    let value ← arithmetic fuel frame.names rhs
    let next ← match op with
      | 43 => some (Arithmetic.add (.var n) value)
      | 45 => some (.sub (.var n) value)
      | 42 => some (.mul (.var n) value)
      | _ => none
    some ⟨← slot frame n, next⟩
  | _ => none

private inductive Context where
  | plain | switchOnly | loop (label : Option Ident)

private def Context.inSwitch : Context → Context
  | .loop target => .loop target
  | _ => .switchOnly

private def statement (fuel : Nat) (frame : Layout) (ctx : Context) (raw : List Item) :
    Option Block := do
  if let .word kw :: rest := raw then
    if kw == letters "break" || kw == letters "continue" then
      let label ← match ctx with
        | .plain => none
        | .switchOnly => if kw == letters "break" then some none else none
        | .loop label => some label
      let target ← match rest with
        | [] => some none
        | [.word id] => if some id == label then some (some id) else none
        | _ => none
      return .jump (if kw == letters "break" then .brk target else .cont target)
    if kw == letters "return" then return .ret (← arithmetic fuel frame.names rest)
    if kw == letters "throw" then return .raise (← arithmetic fuel frame.names rest)
  return .update (← update fuel frame raw)

private def arm : List Item → Option (List Item × List Item)
  | .group 123 body :: rest => some (body, rest)
  | raw => do
    let (single, rest) ← line raw
    _root_.guard (!single.head?.any (Item.named "if") && !single.head?.any (Item.named "try"))
    some (single ++ [.punct 59], rest)

-- A default is a possible starting point, not an unconditional match.
-- Nested groups are opaque here, including the braces of inner switches.
private def clauses (frame : Layout) : Nat → Bool → List Item →
    Option (List (Option Arithmetic × List Item))
  | _, _, [] => some []
  | fuel + 1, seen, .word kw :: items => do
    let (key, rest) ←
      if kw == letters "case" then do
        let (raw, .punct 58 :: after) := items.span fun t => !t.atCode 58 | none
        some (some (← arithmetic fuel frame.names raw), after)
      else do
        _root_.guard (kw == letters "default" && !seen)
        let .punct 58 :: after := items | none
        some (none, after)
    let (body, tail) := rest.span fun t => !(t.named "case" || t.named "default")
    return (key, body) :: (← clauses frame fuel (seen || key.isNone) tail)
  | _, _, _ => none

private def catchArm (frame : Layout) : List Item →
    Option (Option Ident × List Item × List Item)
  | .group 123 handler :: tail => some (none, handler, tail)
  | .group 40 [.word name] :: .group 123 handler :: tail => do
    _root_.guard (Effect.Reader.binding name && !frame.names.contains name)
    some (some name, handler, tail)
  | _ => none

private def block (frame : Layout) (ctx : Context) : Nat → List Item → Option Block
  | 0, _ => none
  | _ + 1, [] => some .done
  | fuel + 1, raw => do
    let (head, tail) ←
      if raw.head?.any (Item.named "if") then do
        let .word _ :: .group 40 test :: items := raw | none
        let cond ← condition fuel frame.names test
        let (yes, after) ← arm items
        let (no, rest) ← if after.head?.any (Item.named "else") then arm after.tail
          else some ([], after)
        some (Block.branch cond (← block frame ctx fuel yes) (← block frame ctx fuel no), rest)
      else if raw.head?.any (Item.named "switch") then do
        let .word _ :: .group 40 test :: .group 123 body :: rest := raw | none
        let subject ← arithmetic fuel frame.names test
        let items ← clauses frame fuel false body
        let arms ← items.mapM fun (key, statements) => do
          some (key, ← block frame ctx.inSwitch fuel statements)
        let cases := arms.foldr (fun (key, b) tail => Cases.arm key b tail) .stop
        some (.switchOn subject cases, rest)
      else if raw.head?.any (Item.named "try") then do
        let .word _ :: .group 123 body :: more := raw | none
        let prior ← block frame ctx fuel body
        let caught := more.head?.any (Item.named "catch")
        let (pending, rest) ←
          if caught then do
            let (param, handler, tail) ← catchArm frame more.tail
            let onError ← block (frame.handler param 0) ctx fuel handler
            some (Block.handle prior param onError, tail)
          else some (prior, more)
        if rest.head?.any (Item.named "finally") then do
          let .word _ :: .group 123 cleanup :: tail := rest | none
          some (.protect pending (← block frame ctx fuel cleanup), tail)
        else do
          _root_.guard caught
          some (pending, rest)
      else do
        let (single, rest) ← line raw
        some (← statement fuel frame ctx single, rest)
    if tail.isEmpty then return head
    return .seq head (← block frame ctx fuel tail)

private def declaration (fuel : Nat) (typed : Bool) (names : List Ident) : List Item →
    Option (Ident × Arithmetic)
  | .word kw :: .word id :: rest => do
    _root_.guard (kw == letters "let" && Effect.Reader.binding id && !names.contains id)
    let rhs ← match rest with
      | .punct 61 :: raw => some raw
      | .punct 58 :: .word ty :: .punct 61 :: raw =>
        if typed && ty == letters "bigint" then some raw else none
      | _ => none
    some (id, ← arithmetic fuel names rhs)
  | _ => none

private def setup (fuel : Nat) (typed : Bool) (param : Ident) : List (List Item) →
    Option (Layout × Arithmetic × Arithmetic)
  | [one] => do
    let (a, first) ← declaration fuel typed [param] one
    some (⟨param, a, [], []⟩, first, .big 0)
  | [one, two] => do
    let (a, first) ← declaration fuel typed [param] one
    let (b, second) ← declaration fuel typed [param, a] two
    some (⟨param, a, b, []⟩, first, second)
  | _ => none

private def declarations (items : List Item) : Option (List (List Item) × List Item) := do
  if !items.head?.any (Item.named "let") then return ([], items)
  let (one, rest) ← line items
  if !rest.head?.any (Item.named "let") then return ([one], rest)
  let (two, tail) ← line rest
  some ([one, two], tail)

private structure Parts where
  form : Form
  header : List (List Item)
  test : List Item
  body : List Item
  increment : List Item
  tail : List Item

private def parts : List Item → Option Parts
  | .word kw :: .group 40 cond :: .group 123 body :: rest => do
    if kw == letters "while" then return ⟨.whileLoop, [], cond, body, [], rest⟩
    _root_.guard (kw == letters "for")
    let [init, test, inc] := cond.splitOnP (Item.atCode 59) | none
    let header := if init.isEmpty then [] else [init]
    some ⟨.forLoop (!init.isEmpty), header, test, body, inc, rest⟩
  | .word kw :: .group 123 body :: .word test :: .group 40 cond :: .punct 59 :: rest => do
    _root_.guard (kw == letters "do" && test == letters "while")
    some ⟨.doLoop, [], cond, body, [], rest⟩
  | _ => none

private def loopBody (fuel : Nat) (typed : Bool) (param : Ident) (main : List Item) : Option Loop := do
  let (locals, items) ← declarations main
  let (label, items) ← match items with
    | .word name :: .punct 58 :: rest => do
      _root_.guard (Effect.Reader.binding name)
      some (some name, rest)
    | _ => some (none, items)
  if !["while", "for", "do"].any (fun kw => items.head?.any (Item.named kw)) then
    _root_.guard (label.isNone && !items.isEmpty)
    let (frame, first, second) ← if locals.isEmpty then
        some (⟨param, [], [], []⟩, Arithmetic.big 0, Arithmetic.big 0)
      else setup fuel typed param locals
    let body ← block frame .plain fuel items
    return ⟨frame, first, second, .once, none, .bool false, body, none, .big 0⟩
  let p ← parts items
  let (frame, first, second) ← setup fuel typed param (locals ++ p.header)
  let test ← condition fuel frame.names p.test
  let body ← block frame (.loop label) fuel p.body
  let inc ← if p.increment.isEmpty then some none else some <$> update fuel frame p.increment
  let visible := if p.header.isEmpty then frame.names else frame.names.dropLast
  let result ← arithmetic fuel visible (← returned p.tail)
  some ⟨frame, first, second, p.form, label, test, body, inc, result⟩

private def annotation (typed : Bool) (items : List Item) : Option (List Item) := do
  if !typed then return items
  let .punct 58 :: .word b :: tail := items | none
  _root_.guard (b == letters "bigint")
  return tail

private def contract (fuel : Nat) (typed : Bool) (expected : Ident) : List Item →
    Option (List Ident × Condition × List Item)
  | .word kw :: .word name :: .group 40 args :: rest => do
    _root_.guard (kw == letters "function" && name == expected)
    let names ← (args.splitOnP (Item.atCode 44)).mapM (AsyncFunctions.Reader.parameter typed)
    let .group 123 body :: tail ← AsyncFunctions.Reader.annotation typed false rest | none
    some (names, ← condition fuel names (← returned body), tail)
  | _ => none

private def decode (typed : Bool) (text : List Nat) : Option File := do
  let .word pub :: .word fn :: .word name :: .group 40 params :: rest ← readItems text | none
  _root_.guard (pub == letters "export" && fn == letters "function" &&
    Effect.Reader.binding name && !Effect.specName name)
  let param ← AsyncFunctions.Reader.parameter typed params
  let .group 123 main :: tail ← annotation typed rest | none
  let loop ← loopBody text.length typed param main
  let ([x,y], post, tail) ← contract text.length typed (name ++ Effect.ensures) tail | none
  _root_.guard (x != y)
  if tail.isEmpty then return ⟨name, loop, none, x, y, post⟩
  _root_.guard (loop.form != .once)
  let (names, inv, []) ← contract text.length typed (name ++ letters "_invariant") tail | none
  _root_.guard (names == loop.frame.names)
  return ⟨name, loop, some inv, x, y, post⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let f ← decode typed text
  if f.post.names ⊆ [f.postInput, f.postResult] then some f else none

theorem closed {text : List Nat} {typed : Bool} {f : File} (h : read typed text = some f) :
    f.post.names ⊆ [f.postInput, f.postResult] := by
  obtain ⟨_, _, later⟩ := Option.bind_eq_some_iff.mp h
  split at later
  · cases later; assumption
  · contradiction

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) :=
  readTS ts = some f ∧ readJS js = some f

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if f = g then some f else none

def File.args (f : File) (x y : Int) :=
  Effect.put (Effect.put (fun _ => 0) f.postInput x) f.postResult y

def File.Meets (f : File) (x y : Int) : Prop :=
  Effect.Evaluates [f.postInput, f.postResult] [] (f.args x y) f.post.expr (.ok (.bool true))

def File.holds (f : File) (s : State) : Prop :=
  -- A straight-line body never enters a loop guard.
  match f.loop.form, f.invariant with
  | .once, _ => False
  | _, none => True
  | _, some inv => inv.eval (f.loop.frame.env s) = true

def File.keep (f : File) (x : Int) (s : State) : Prop := s.input = x ∧ f.holds s

def File.valid (f : File) (x : Int) (out : Completion State) : Prop :=
  match f.loop.resultOf out with
  | some y => f.post.eval (f.args x y) = true
  | none => False

def File.initial (f : File) (x : Int) : Prop :=
  f.loop.entryVC (f.keep x) (f.valid x) x

def File.advance (f : File) (x i a : Int) : Prop :=
  let s : State := ⟨x, i, a⟩
  f.holds s → f.loop.stepVC (f.keep x) (f.valid x) s

-- The witness records the store and control transfer that left the loop.
-- A normal exit executes the final return. An in-loop return bypasses it.
def Invoked (reading : Option File) (name : Ident) (x : Int) (out : Completion State)
    (y : Int) : Prop :=
  ∃ f, reading = some f ∧ f.name = name ∧ Runs f.loop.step (f.loop.enter x) out ∧
    f.loop.resultOf out = some y

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x : Int, ∃ out y,
    Invoked (readTS ts) f.name x out y ∧ Invoked (readJS js) f.name x out y ∧ f.Meets x y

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

theorem Corresponds.calls (pair : Corresponds ts js f) (name : Ident) (x : Int)
    (out : Completion State) (y : Int) :
    Invoked (readTS ts) name x out y ↔ Invoked (readJS js) name x out y := by
  rw [pair.1, pair.2]

theorem Invoked.unique {reading : Option File} {name : Ident} {x y z : Int}
    {c d : Completion State} (one : Invoked reading name x c y)
    (two : Invoked reading name x d z) : c = d ∧ y = z := by
  obtain ⟨f, first, _, left, val⟩ := one
  obtain ⟨g, second, _, right, other⟩ := two
  obtain rfl := Option.some.inj (first.symm.trans second)
  obtain rfl := left.unique right
  exact ⟨rfl, Option.some.inj (val.symm.trans other)⟩

theorem Corresponds.post_iff (pair : Corresponds ts js f) (x y : Int) :
    f.Meets x y ↔ f.post.eval (f.args x y) = true := by
  have actual := Effect.evaluate_sound (f.post.agrees (f.args x y) (Reader.closed pair.1))
  constructor
  · intro proof
    simpa using Effect.Evaluates.unique actual proof
  · intro ok
    rw [ok] at actual
    exact actual

theorem File.valid_iff (file : File) (x : Int) (out : Completion State) :
    file.valid x out ↔
      ∃ y, file.loop.resultOf out = some y ∧ file.post.eval (file.args x y) = true := by
  cases h : file.loop.resultOf out <;> simp [valid, h]

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔
      ∀ x : Int, ∃ out, Runs f.loop.step (f.loop.enter x) out ∧ f.valid x out := by
  constructor
  · rintro ⟨other, also, proof⟩ x
    obtain rfl : other = f := Option.some.inj (also.1.symm.trans pair.1)
    obtain ⟨out, y, ⟨g, source, _, ran, result⟩, _, ok⟩ := proof x
    obtain rfl := Option.some.inj (pair.1.symm.trans source)
    exact ⟨out, ran, (File.valid_iff ..).mpr ⟨y, result, (pair.post_iff x y).mp ok⟩⟩
  · intro proof
    refine ⟨f, pair, fun x => ?_⟩
    obtain ⟨out, ran, ok⟩ := proof x
    obtain ⟨y, result, post⟩ := (f.valid_iff x out).mp ok
    exact ⟨out, y, ⟨f, pair.1, rfl, ran, result⟩, ⟨f, pair.2, rfl, ran, result⟩,
      (pair.post_iff x y).mpr post⟩

theorem verify (parsed : readPair ts js = some f)
    (initial : ∀ x, f.initial x) (advance : ∀ x i a, f.advance x i a) : ProgramCorrect ts js := by
  apply (readPair_iff.mp parsed).correct.mpr
  intro x
  apply f.loop.total (f.keep x) (f.valid x) x (initial x)
  rintro ⟨arg,i,a⟩ ⟨same, holds⟩
  change arg = x at same
  subst arg
  exact advance x i a holds

-- Finite probes can disprove a postcondition. Exhausting the observation
-- budget yields none, never a certificate of success or of divergence.
def File.simulate (f : File) (x : Int) (n : Nat) : Option Int :=
  (runFor f.loop.step n (f.loop.enter x)).bind f.loop.resultOf

def File.testFor (f : File) (x : Int) (n : Nat) : Option Bool :=
  (f.simulate x n).map (fun y => f.post.eval (f.args x y))

def checkWithin (ts js : List Nat) (x : Int) (n : Nat) :=
  (readPair ts js).bind fun f => f.testFor x n

def probeLimit := 256
def File.output (f : File) (x : Int) := f.simulate x probeLimit
def File.judge (f : File) (x : Int) := f.testFor x probeLimit
def check (ts js : List Nat) (x : Int) := checkWithin ts js x probeLimit

-- A completed throw is distinguishable from inconclusive fuel exhaustion
-- even though neither produces a bigint return to feed the postcondition.
def File.thrown (f : File) (x : Int) : Option Int := do
  let out ← runFor f.loop.step probeLimit (f.loop.enter x)
  let .raised y := out.flow | none
  return y

def raised (ts js : List Nat) (x : Int) := (readPair ts js).bind fun f => f.thrown x

theorem raised_at (x y : Int) (observed : raised ts js x = some y) :
    ¬ ProgramCorrect ts js := by
  intro valid
  obtain ⟨_, parsed, thrown⟩ := Option.bind_eq_some_iff.mp observed
  obtain ⟨_, ran, seen⟩ := Option.bind_eq_some_iff.mp thrown
  obtain ⟨out, executed, ok⟩ := (readPair_iff.mp parsed).correct.mp valid x
  obtain rfl := executed.unique (runFor_sound ran)
  cases h : out.flow <;> simp [h, File.valid, Loop.resultOf] at seen ok

theorem File.testFor_unique {file : File} {x : Int} {n m : Nat} {p q : Bool}
    (left : file.testFor x n = some p) (right : file.testFor x m = some q) : p = q := by
  obtain ⟨_, ran, rfl⟩ := Option.map_eq_some_iff.mp left
  obtain ⟨_, also, rfl⟩ := Option.map_eq_some_iff.mp right
  obtain ⟨_, first, val⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_, second, other⟩ := Option.bind_eq_some_iff.mp also
  obtain rfl := (runFor_sound first).unique (runFor_sound second)
  obtain rfl := Option.some.inj (val.symm.trans other)
  rfl

theorem File.testFor_iff (file : File) (x : Int) :
    (∃ n, file.testFor x n = some true) ↔
      ∃ out, Runs file.loop.step (file.loop.enter x) out ∧ file.valid x out := by
  constructor
  · rintro ⟨_, observed⟩
    obtain ⟨y, simulated, post⟩ := Option.map_eq_some_iff.mp observed
    obtain ⟨out, ran, result⟩ := Option.bind_eq_some_iff.mp simulated
    exact ⟨out, runFor_sound ran, (file.valid_iff x out).mpr ⟨y, result, post⟩⟩
  · rintro ⟨out, ran, valid⟩
    obtain ⟨n, observed⟩ := ran.finite
    obtain ⟨y, result, ok⟩ := (file.valid_iff x out).mp valid
    exact ⟨n, by simp [testFor, simulate, observed, result, ok]⟩

theorem program_iff : ProgramCorrect ts js ↔ ∀ x : Int, ∃ n, checkWithin ts js x n = some true := by
  constructor
  · rintro ⟨file, pair, proof⟩ x
    obtain ⟨n, observed⟩ := (file.testFor_iff x).mpr (pair.correct.mp ⟨file, pair, proof⟩ x)
    exact ⟨n, by simp [checkWithin, readPair_iff.mpr pair, observed]⟩
  · intro accepted
    obtain ⟨_, atZero⟩ := accepted 0
    obtain ⟨file, parsed, _⟩ := Option.bind_eq_some_iff.mp atZero
    apply (readPair_iff.mp parsed).correct.mpr
    intro x
    obtain ⟨n, proof⟩ := accepted x
    apply (file.testFor_iff x).mp
    exact ⟨n, by simpa [checkWithin, parsed] using proof⟩

theorem failed_at (x : Int) (failed : check ts js x = some false) : ¬ ProgramCorrect ts js := by
  intro valid
  obtain ⟨n, passed⟩ := program_iff.mp valid x
  obtain ⟨file, parsed, observed⟩ := Option.bind_eq_some_iff.mp failed
  have yes : file.testFor x n = some true := by simpa [checkWithin, parsed] using passed
  exact Bool.false_ne_true (File.testFor_unique observed yes)

end ECMA.Loops
