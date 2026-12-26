import ObjectScriptSpec
import ObjectLocalSyntax

/- Parse TypeScript and the emitted ES module separately. The accepted
   language has a finite declaration prefix, arbitrary statement trees
   and closed affine postconditions. Identifier lookup binds earlier
   objects and aliases. Accessor bodies can only capture data cells,
   which rules out recursive getters without a depth assumption. -/
namespace ECMA.Objects.Script
open Source

namespace Reader
open Locals.Reader (items binding parameter annotation scalar term)

-- Source.group already protects a return followed by a line break.
-- Throw has its own no-LineTerminator restriction. Keep compound
-- assignments contiguous too. Locals.Reader.items excludes comments.
private def clean (word : Bool) : List Nat → Bool
  | [] => true
  | 116 :: 104 :: 114 :: 111 :: 119 :: rest =>
    (word || !(rest.takeWhile space).any lineEnd) && clean true rest
  | c :: rest =>
    c != 35 && !([43,45].contains c && rest.head?.any space &&
      (rest.dropWhile space).head? == some 61) && clean (wordUnit c) rest

private def permitted (name : Ident) :=
  binding name && !["threw", "reason", "result"].any (fun s => name == letters s)

private structure Scope (ι : Type) where
  input : Ident
  arg : Option Ident := none
  fields : Ident → Option ι := fun _ => none
  values : Ident → Option ι := fun _ => none

private def expression (env : Scope ι) : Scalar.Expr → Option (Expr ι)
  | .grouped e => expression env e
  | .var id => do
    if id == env.input then return .input
    if env.arg == some id then return .arg
    return .read (← env.values id)
  | .field receiver k => do
    let .var id := receiver.ungroup | none
    _root_.guard (k == letters "value")
    return .read (← env.fields id)
  | .big n => some (.lit n)
  | .neg e => do
    match ← expression env e with
    | .lit v => return .lit (-v)
    | a => return .scale (-1) a
  | .binary op l r => do
    let a ← expression env l
    let b ← expression env r
    match op, a, b with
    | .add, _, _ => some (.add a b)
    | .sub, _, _ => some (.sub a b)
    | .mul, .lit k, _ => some (.scale k b)
    | .mul, _, .lit k => some (.scale k a)
    | _, _, _ => none
  | _ => none

private def expr (fuel : Nat) (scope : Scope ι) (raw : List Item) : Option (Expr ι) := do
  expression scope (← scalar fuel raw)

private def update (fuel : Nat) (scope : Scope ι) (raw : List Item) :
    Option (ι × Expr ι) := do
  let .word id :: .punct 46 :: .word k :: tail := raw | none
  _root_.guard (k == letters "value")
  let dst ← scope.fields id
  match tail with
  | .punct 61 :: rhs => return (dst, ← expr fuel scope rhs)
  | .punct 43 :: .punct 61 :: rhs => return (dst, .add (.read dst) (← expr fuel scope rhs))
  | .punct 45 :: .punct 61 :: rhs => return (dst, .sub (.read dst) (← expr fuel scope rhs))
  | _ => none

private structure Env where
  input : Ident
  names : List (Ident × Place) := []
  data : List Locals.Expr := []
  accessors : List Accessor := []

private def Env.available (env : Env) (name : Ident) :=
  permitted name && name != env.input && (env.names.lookup name).isNone

private def Env.dataIndex (env : Env) (name : Ident) : Option Nat := do
  let .data i ← env.names.lookup name | none
  return i

private def Env.inner (env : Env) (arg : Option Ident) : Scope Nat :=
  {input := env.input, arg, fields := env.dataIndex}

private def Env.outer (env : Env) : Scope Place :=
  {input := env.input, fields := fun id => env.names.lookup id}

private def write (fuel : Nat) (scope : Scope Nat) (raw : List Item) : Option Update := do
  let (dst, rhs) ← update fuel scope raw
  return ⟨dst, rhs⟩

private def lines (code : List Item) : Option (List (List Item)) := do
  let parts := code.splitOnP (Item.atCode 59)
  let some [] := parts.getLast? | none
  return parts.dropLast

private def getter (typed : Bool) (fuel : Nat) (env : Env) (raw : List Item) : Option Getter := do
  let .word kw :: .word id :: .group 40 [] :: rest := raw | none
  _root_.guard (kw == letters "get" && id == letters "value")
  let [.group 123 body] ← annotation typed "bigint" rest | none
  let stmts ← lines body
  let some (.word op :: result) := stmts.getLast? | none
  let throws := op == letters "throw"
  _root_.guard (throws || op == letters "return")
  let scope := env.inner none
  return ⟨← stmts.dropLast.mapM (write fuel scope), throws, ← expr fuel scope result⟩

private def setter (typed : Bool) (fuel : Nat) (env : Env) (raw : List Item) : Option Setter := do
  let [.word kw, .word id, .group 40 args, .group 123 body] := raw | none
  _root_.guard (kw == letters "set" && id == letters "value")
  let param ← parameter typed args
  _root_.guard (env.available param)
  let scope := env.inner (some param)
  let stmts ← lines body
  if let some (.word op :: reason) := stmts.getLast? then
    if op == letters "throw" then
      return ⟨← stmts.dropLast.mapM (write fuel scope), some (← expr fuel scope reason)⟩
  return ⟨← stmts.mapM (write fuel scope), none⟩

private def accessor (typed : Bool) (fuel : Nat) (env : Env) (raw : List Item) : Option Accessor := do
  let fields := raw.splitOnP (Item.atCode 44)
  let fields := if fields.getLast?.any List.isEmpty then fields.dropLast else fields
  match fields with
  | [g] => return ⟨← getter typed fuel env g, none⟩
  | [g, s] => return ⟨← getter typed fuel env g, some (← setter typed fuel env s)⟩
  | _ => none

private def declare (typed : Bool) (fuel : Nat) (env : Env) (name : Ident) (rhs : Item) : Option Env := do
  _root_.guard (env.available name)
  match rhs with
  | .word alias =>
    let p ← env.names.lookup alias
    return {env with names := (name, p) :: env.names}
  | .group 123 raw =>
    if let .word id :: .punct 58 :: terms := raw then
      _root_.guard (id == letters "value")
      let init ← term fuel (some env.input) terms
      return {env with names := (name, .data env.data.length) :: env.names, data := env.data ++ [init]}
    let acc ← accessor typed fuel env raw
    return {env with
      names := (name, .accessor env.accessors.length) :: env.names
      accessors := env.accessors ++ [acc]}
  | _ => none

private def declarations (typed : Bool) (fuel : Nat) (env : Env) :
    List Item → Option (Env × List Item)
  | .word kw :: .word id :: .punct 61 :: rhs :: .punct 59 :: rest => do
    _root_.guard (kw == letters "const")
    declarations typed fuel (← declare typed fuel env id rhs) rest
  | other => some (env, other)

private def refArg (env : Env) : List Item → Option Place
  | [.word name] => env.names.lookup name
  | _ => none

private def stmt (fuel : Nat) (env : Env) (raw : List Item) : Option Stmt := do
  if let .word op :: tail := raw then
    if op == letters "return" then return .exit (← expr fuel env.outer tail)
    if op == letters "throw" then return .raise (← expr fuel env.outer tail)
  if let [.word receiver, .punct 46, .word method, .group 40 args] := raw then
    _root_.guard (receiver == letters "Object" && method == letters "assign")
    let dst :: sources ← (args.splitOnP (Item.atCode 44)).mapM (refArg env) | none
    return .assign dst sources
  if let some (dst, rhs) := update fuel env.outer raw then return .write dst rhs
  return .discard (← expr fuel env.outer raw)

private def block (fuel : Nat) (env : Env) : Nat → List Item → Option Stmt
  | _, [] => some .skip
  | 0, _ => none
  | n+1, raw => do
    if let .word op :: .group 123 body :: .word handler :: .group 123 code :: more := raw then
      _root_.guard (op == letters "try")
      let first ← block fuel env n body
      let second ← block fuel env n code
      if handler == letters "finally" then
        return .seq (.cleanup first second) (← block fuel env n more)
      _root_.guard (handler == letters "catch")
      let captured := Stmt.handle first second
      if let .word fin :: .group 123 last :: rest := more then
        if fin == letters "finally" then
          return .seq (.cleanup captured (← block fuel env n last)) (← block fuel env n rest)
      return .seq captured (← block fuel env n more)
    let (terms, .punct 59 :: tail) := raw.span (fun t => !t.atCode 59) | none
    return .seq (← stmt fuel env terms) (← block fuel env n tail)

private def mayFall : Stmt → Bool
  | .exit _ | .raise _ => false
  | .seq a b | .cleanup a b => mayFall a && mayFall b
  | .handle a b => mayFall a || mayFall b
  | _ => true

private def expected (scope : Scope Nat) (e : Scalar.Expr) : Option (Option (Expr Nat)) := do
  if let .var id := e.ungroup then
    if id == letters "undefined" then return none
  return some (← expression scope e)

private def clauses (scope : Scope Nat) : Scalar.Expr → Option (List Clause)
  | .grouped e => clauses scope e
  | .var id => do
    _root_.guard (id == letters "threw")
    return [.threw true]
  | .not e => do
    let .var id := e.ungroup | none
    _root_.guard (id == letters "threw")
    return [.threw false]
  | .binary .andOp l r => do return (← clauses scope l) ++ (← clauses scope r)
  | .binary .eq l r => do
    if let .var id := l.ungroup then
      if id == letters "result" then return [.result (← expected scope r)]
      if id == letters "reason" then return [.reason (← expected scope r)]
      if id == letters "threw" then
        let .bool flag := r.ungroup | none
        return [.threw flag]
    return [.equal (← expression scope l) (← expression scope r)]
  | _ => none

private def optionalParam (typed : Bool) (name : String) (raw : List Item) : Bool :=
  if !typed then Post.parameter false (letters name) "bigint" raw
  else match raw with
    | [.word id, .punct 58, .word kind, .punct 124, .word missing] =>
      id == letters name && kind == letters "bigint" && missing == letters "undefined"
    | _ => false

private def watch (typed : Bool) (env : Env) (raw : List Item) : Option (Ident × Nat) := do
  let id ← parameter typed raw
  return (id, ← env.dataIndex id)

private def post (typed : Bool) (fuel : Nat) (env : Env) (name : Ident) (raw : List Item) :
    Option (List (Ident × Nat) × List Clause) := do
  let .word fn :: .word pred :: .group 40 args :: rest := raw | none
  _root_.guard (fn == letters "function" && pred == name ++ letters "_ensures")
  let arg :: result :: threw :: reason :: watched := args.splitOnP (Item.atCode 44) | none
  _root_.guard (Post.parameter typed env.input "bigint" arg && optionalParam typed "result" result &&
    Post.parameter typed (letters "threw") "boolean" threw && optionalParam typed "reason" reason)
  let cells ← watched.mapM (watch typed env)
  let names := cells.map Prod.fst
  _root_.guard (decide names.Nodup)
  let [.group 123 (.word kw :: terms)] ← annotation typed "boolean" rest | none
  _root_.guard (kw == letters "return")
  let (expression, [.punct 59]) ← Scalar.parse fuel 1 terms | none
  let scope : Scope Nat := {input := env.input, values := fun id => names.zipIdx.lookup id}
  return (cells, ← clauses scope expression)

def read (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (clean false text)
  let .word pub :: .word fn :: .word name :: .group 40 args :: rest ← items text | none
  _root_.guard (pub == letters "export" && fn == letters "function" && binding name)
  let input ← parameter typed args
  _root_.guard (permitted input)
  let next ← annotation typed "bigint" rest
  let (optional, next) ← match next with
    | .punct 124 :: .word missing :: tail =>
      if typed && missing == letters "undefined" then some (true, tail) else none
    | _ => some (false, next)
  let .group 123 code :: spec := next | none
  let fuel := text.length
  let (env, instructions) ← declarations typed fuel {input} code
  let body ← block fuel env fuel instructions
  _root_.guard (!typed || optional || !mayFall body)
  let (watched, requirements) ← post typed fuel env name spec
  return ⟨name, input, env.names.reverse, ⟨env.data, env.accessors, body⟩, watched, requirements⟩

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

def runFile (reading : Option File) (name : Ident) (x : Int) : Option (Finish (Option Int)) := do
  let f ← reading
  if name = f.name then f.program.run x else none

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x,
    let out := f.program.out x
    runFile (readTS ts) f.name x = some out ∧
    runFile (readJS js) f.name x = some out ∧
    observe x f.indices out = some (f.observation x) ∧
    f.holds (f.observation x) = true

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
    runFile (readTS ts) name x = none ∧ runFile (readJS js) name x = none := by
  simp [runFile, pair.1, pair.2, hidden]

theorem Corresponds.executed (pair : Corresponds ts js f) (x : Int) :
    let out := f.program.out x
    runFile (readTS ts) f.name x = some out ∧
    runFile (readJS js) f.name x = some out ∧
    observe x f.indices out = some (f.observation x) := by
  rw [pair.1, pair.2]
  simp [runFile, f.program.executes, f.observed]

theorem Corresponds.correct (pair : Corresponds ts js f) (verified : f.verify = true) :
    ProgramCorrect ts js := by
  refine ⟨f, pair, fun x => ?_⟩
  obtain ⟨src, dst, observed⟩ := pair.executed x
  exact ⟨src, dst, observed, f.verify_iff.mp verified x⟩

def Counterexample (ts js : List Nat) (f : File) (o : Observation) : Prop :=
  let out := f.program.out o.input
  runFile (readTS ts) f.name o.input = some out ∧
  runFile (readJS js) f.name o.input = some out ∧
  observe o.input f.indices out = some o ∧ f.holds o = false

theorem Corresponds.exposes {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : Counterexample ts js f o := by
  obtain ⟨src, dst, got⟩ := pair.executed o.input
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  exact ⟨src, dst, got.trans (congrArg some eq.symm), failed⟩

theorem Corresponds.refuted {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : ¬ProgramCorrect ts js := by
  rintro ⟨g, other, all⟩
  obtain rfl := Option.some.inj (pair.1.symm.trans other.1)
  have yes := (all o.input).2.2.2
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  rw [← eq, failed] at yes
  contradiction

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, yes⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).correct yes
  · rintro ⟨file, pair, all⟩
    have yes := file.verify_iff.mpr fun x => (all x).2.2.2
    simp [check, readPair_iff.mpr pair, yes]

end ECMA.Objects.Script
