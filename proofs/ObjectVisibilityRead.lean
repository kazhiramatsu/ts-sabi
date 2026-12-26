import ObjectVisibilitySpec
import ObjectLocalSyntax

/- A closed sequence of four observations. Identical expected control
   flow is checked in both readers after lexical grouping, preserving
   line terminators after return. Arithmetic, descriptor flags, handler
   presence, each trap's effects and the assertions are read separately. -/
namespace ECMA.Objects.Visibility
open Source
open Setter (Choice Condition)

namespace Reader
open Locals.Reader (binding parameter annotation term scalar)

private def token : Token → Bool
  | .word w => !numberHead w || w == letters "0n" ||
    (w.getLast? == some 110 && w.head? != some 48 && w.dropLast.all decimalDigit)
  | .quoted raw => raw == letters "value"
  | _ => true

private def valid (id : Ident) :=
  binding id && !["Reflect", "Outcome", "target", "proxy", "close", "strict", "result",
    "stopped", "before", "removed", "after"].any (fun s => id == letters s)

mutual
  private def sameItem : Item → Item → Bool
    | .word a, .word b | .quoted a, .quoted b => a == b
    | .punct a, .punct b => a == b
    | .group a x, .group b y => a == b && sameItems x y
    | _, _ => false

  private def sameItems : List Item → List Item → Bool
    | [], [] => true
    | x :: xs, y :: ys => sameItem x y && sameItems xs ys
    | _, _ => false
end

-- Only fixed text without multi-character operators uses this matcher.
private def fixed (source : String) (raw : List Item) : Bool :=
  ((lex (letters source)).bind (group [] [])).any (sameItems raw)

private def outcomeType (typed : Bool) (raw : List Item) : Option (List Item) := do
  if !typed then return raw
  let .word iface :: .word ty :: .group 123 fields :: more := raw | none
  _root_.guard (iface == letters "interface" && ty == letters "Outcome" &&
    fixed "stopped:boolean|undefined;before:boolean|undefined;removed:boolean|undefined;
      after:boolean|undefined;own:boolean;extensible:boolean;value:bigint|undefined;" fields)
  some more

private def control (typed : Bool) (raw : List Item) : Bool :=
  let vars := if typed then
    "let stopped:boolean|undefined;let before:boolean|undefined;
     let removed:boolean|undefined;let after:boolean|undefined;"
    else "let stopped;let before;let removed;let after;"
  fixed (vars ++ "
    if(close){
      try{
        if(strict){Object.preventExtensions(proxy);stopped=true;}
        else{stopped=Reflect.preventExtensions(proxy);}
      }catch{stopped=undefined;}
    }
    try{before=\"value\" in proxy;}catch{before=undefined;}
    try{
      if(strict){removed=delete proxy.value;}
      else{removed=Reflect.deleteProperty(proxy,\"value\");}
    }catch{removed=undefined;}
    try{after=Reflect.has(proxy,\"value\");}catch{after=undefined;}
    return {stopped,before,removed,after,own:Object.hasOwn(target,\"value\"),
      extensible:Object.isExtensible(target),value:target.value};") raw

private def literal (id : Ident) : Option Bool := do
  if id == letters "true" then return true
  _root_.guard (id == letters "false")
  some false

private def reply : List Item → Option Bool
  | [.word ret, .word answer] => do
    _root_.guard (ret == letters "return")
    literal answer
  | _ => none

private def effect (call : String) (raw : List Item) : Option Effect := do
  match raw.splitOnP (Item.atCode 59) with
  | [result, []] => return ⟨false, ← reply result⟩
  | [action, result, []] =>
    _root_.guard (fixed call action)
    return ⟨true, ← reply result⟩
  | _ => none

private def policy (raw : List Item) : Option Policy := do
  let mut prevent := none
  let mut has := none
  let mut delete := none
  if raw.isEmpty then return ⟨none, none, none⟩
  for item in raw.splitOnP (Item.atCode 44) do
    let [.word fn, .group 40 args, .group 123 body] := item | none
    if fn == letters "preventExtensions" then
      _root_.guard (prevent.isNone && has.isNone && delete.isNone && fixed "t" args)
      prevent := some (← effect "Object.preventExtensions(t)" body)
    else if fn == letters "has" then
      _root_.guard (has.isNone && delete.isNone && fixed "t,key" args)
      let [result, []] := body.splitOnP (Item.atCode 59) | none
      has := some (← reply result)
    else
      _root_.guard (fn == letters "deleteProperty" && delete.isNone && fixed "t,key" args)
      delete := some (← effect "Reflect.deleteProperty(t,key)" body)
  return ⟨prevent, has, delete⟩

private def empty (typed : Bool) (raw : List Item) : Option (List Item) := do
  let (decl, .punct 59 :: more) := raw.span (fun it => !it.atCode 59) | none
  let code := if typed then "const target:{value?:bigint}={}" else "const target={}"
  _root_.guard (fixed code decl)
  some more

private def parent (fuel : Nat) (input : Ident) (raw : List Item) :
    Option (Option Locals.Expr × List Item) := do
  if let .word obj :: .punct 46 :: .word fn :: .group 40 [.word target, .punct 44,
      .group 123 (.word field :: .punct 58 :: expr)] :: .punct 59 :: more := raw then
    _root_.guard (obj == letters "Object" && fn == letters "setPrototypeOf" &&
      target == letters "target" && field == letters "value")
    return (some (← term fuel (some input) expr), more)
  return (none, raw)

private def body (typed : Bool) (fuel : Nat) (name input : Ident) (raw : List Item) :
    Option Program := do
  let (inherited, rest) ← parent fuel input (← empty typed raw)
  let .word obj :: .punct 46 :: .word fn :: .group 40 [.word target, .punct 44,
      .quoted field, .punct 44, .group 123 desc] :: .punct 59 :: more := rest | none
  let [.word id :: .punct 58 :: expr, [.word key, .punct 58, .word config]] :=
    desc.splitOnP (Item.atCode 44) | none
  _root_.guard (obj == letters "Object" && fn == letters "defineProperty" &&
    target == letters "target" && field == letters "value" && id == field &&
    key == letters "configurable")
  let .word decl :: .word proxy :: .punct 61 :: .word alloc :: .word ctor ::
      .group 40 [.word t, .punct 44, .group 123 handler] :: .punct 59 :: tail := more | none
  _root_.guard (decl == letters "const" && proxy == letters "proxy" && alloc == letters "new" &&
    ctor == letters "Proxy" && t == target && control typed tail)
  return ⟨name, input, ← term fuel (some input) expr, inherited, ← literal config, ← policy handler⟩


private def condition : Scalar.Expr → Option Condition
  | .grouped e => condition e
  | .bool b => some (.lit b)
  | .var id => do
    if id == letters "close" then return .through
    _root_.guard (id == letters "strict")
    some .strict
  | .not e => do return .neg (← condition e)
  | .binary .andOp l r => do return .both (← condition l) (← condition r)
  | .binary .orOp l r => do return .either (← condition l) (← condition r)
  | _ => none

private def optional (leaf : Scalar.Expr → Option α) (e : Scalar.Expr) : Option (Option α) := do
  if let .var id := e.ungroup then
    if id == letters "undefined" then return none
  return some (← leaf e.ungroup)

private def choice (leaf : Scalar.Expr → Option α) (e : Scalar.Expr) : Option (Choice (Option α)) := do
  if let .branch guard yes no := e.ungroup then
    return .branch (← condition guard) (← optional leaf yes) (← optional leaf no)
  return .constant (← optional leaf e)

private def bool : Scalar.Expr → Option Bool
  | .bool b => some b
  | _ => none

-- Parse each equality within the entire expression so operator
-- precedence is reflected in the operands sent to the checker.
private def clauses : Scalar.Expr → Option (List (Ident × Scalar.Expr))
  | .grouped e => clauses e
  | .binary .andOp a b => do return (← clauses a) ++ (← clauses b)
  | .binary .eq lhs rhs => do
    let .field receiver field := lhs.ungroup | none
    let .var obj := receiver.ungroup | none
    _root_.guard (obj == letters "result")
    return [(field, rhs)]
  | _ => none

private def parameters (typed : Bool) (args : List (List Item)) : Option Ident := do
  let [arg, close, strict] := args | none
  let input ← parameter typed arg
  _root_.guard (valid input && Post.parameter typed (letters "close") "boolean" close &&
    Post.parameter typed (letters "strict") "boolean" strict)
  some input

private def specification (typed : Bool) (fuel : Nat) (name input : Ident) (raw : List Item) :
    Option Postcondition := do
  let .word fn :: .word id :: .group 40 args :: more := raw | none
  let [a,b,c,result] := args.splitOnP (Item.atCode 44) | none
  _root_.guard (fn == letters "function" && id == name ++ letters "_ensures" &&
    (← parameters typed [a,b,c]) == input && Post.parameter typed (letters "result") "Outcome" result)
  let [.group 123 body] ← annotation typed "boolean" more | none
  let [.word ret :: expr, []] := body.splitOnP (Item.atCode 59) | none
  let [(u, stopped), (v, before), (w, removed), (t, after), (o, own), (e, ext), (k, value)] ←
    clauses (← scalar fuel expr) | none
  _root_.guard (ret == letters "return" && u == letters "stopped" && v == letters "before" &&
    w == letters "removed" && t == letters "after" && o == letters "own" &&
    e == letters "extensible" && k == letters "value")
  return ⟨← choice bool stopped, ← choice bool before, ← choice bool removed, ← choice bool after,
    ← condition own, ← condition ext, ← choice (Locals.Reader.arithmetic {input := some input}) value⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![35,47,92,96].contains c)
  let tokens ← lex text
  _root_.guard (tokens.all token)
  let .word pub :: .word fn :: .word name :: .group 40 args :: rest ←
    outcomeType typed (← group [] [] tokens) | none
  let input ← parameters typed (args.splitOnP (Item.atCode 44))
  _root_.guard (pub == letters "export" && fn == letters "function" && valid name)
  let .group 123 code :: post ← annotation typed "Outcome" rest | none
  return ⟨← body typed text.length name input code, ← specification typed text.length name input post⟩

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

def runFile (reading : Option File) (name : Ident) (x : Int) (close strict : Bool) : Action Ref :=
  match reading with
  | some f => if name = f.name then (f.program.plan x).invoke close strict else unsupported
  | none => unsupported

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ s, Locals.Realm s → ∀ x close strict,
    let out := (f.program.plan x).outcome s close strict
    runFile (readTS ts) f.name x close strict s = some out ∧
    runFile (readJS js) f.name x close strict s = some out ∧
    Frame s out.heap ∧
    extract x close strict out = some (f.program.observe x close strict) ∧
    f.holds (f.program.observe x close strict) = true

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

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Int) (close strict : Bool) :
    runFile (readTS ts) name x close strict = runFile (readJS js) name x close strict := by
  rw [pair.1, pair.2]

theorem Corresponds.private_name (pair : Corresponds ts js f) {name : Ident}
    (hidden : name ≠ f.name) (x : Int) (close strict : Bool) :
    runFile (readTS ts) name x close strict = unsupported ∧
    runFile (readJS js) name x close strict = unsupported := by
  simp [runFile, pair.1, pair.2, hidden]

theorem Corresponds.executed (pair : Corresponds ts js f) {s : Heap}
    (ok : Locals.Realm s) (x : Int) (close strict : Bool) :
    let out := (f.program.plan x).outcome s close strict
    runFile (readTS ts) f.name x close strict s = some out ∧
    runFile (readJS js) f.name x close strict s = some out ∧
    Frame s out.heap ∧
    extract x close strict out = some (f.program.observe x close strict) := by
  let a := f.program.plan x
  have ran := a.invoked ok close strict
  rw [pair.1, pair.2]
  simp only [runFile, ite_true]
  exact ⟨ran, ran, a.frame s close strict, a.extracted s x close strict⟩

theorem Corresponds.correct (pair : Corresponds ts js f) (verified : f.verify = true) :
    ProgramCorrect ts js := by
  refine ⟨f, pair, fun s ok x close strict => ?_⟩
  obtain ⟨src, dst, unchanged, observed⟩ := pair.executed ok x close strict
  exact ⟨src, dst, unchanged, observed, f.verify_iff.mp verified x close strict⟩

def Counterexample (ts js : List Nat) (f : File) (o : Observation) : Prop :=
  let s : Heap := fun _ => {}
  let out := (f.program.plan o.input).outcome s o.close o.strict
  runFile (readTS ts) f.name o.input o.close o.strict s = some out ∧
  runFile (readJS js) f.name o.input o.close o.strict s = some out ∧
  extract o.input o.close o.strict out = some o ∧ f.holds o = false

theorem Corresponds.exposes {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : Counterexample ts js f o := by
  obtain ⟨src, dst, _, got⟩ := pair.executed (s := fun _ => {}) rfl o.input o.close o.strict
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  exact ⟨src, dst, got.trans (congrArg some eq.symm), failed⟩

theorem Corresponds.refuted {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : ¬ProgramCorrect ts js := by
  rintro ⟨g, other, all⟩
  obtain rfl := Option.some.inj (pair.1.symm.trans other.1)
  have yes := (all (fun _ => {}) rfl o.input o.close o.strict).2.2.2.2
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  rw [← eq, failed] at yes
  contradiction

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, yes⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).correct yes
  · rintro ⟨file, pair, all⟩
    have yes := file.verify_iff.mpr fun x close strict => (all (fun _ => {}) rfl x close strict).2.2.2.2
    simp [check, readPair_iff.mpr pair, yes]

end ECMA.Objects.Visibility
