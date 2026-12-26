import ObjectGraphSpec
import ObjectGraphCapture
import ObjectLocalSyntax

/- Objects and arrays may be nested without bindings. Allocation gives
   every literal a distinct identity. Declarations in the pure prefix
   can be resolved immediately. Other bindings capture a reference or
   bigint at the declaration point. Later let assignments change the
   binding without changing any other alias to the old object. -/
namespace ECMA.Objects.Graph
open Source

namespace Reader
open Locals.Reader (entry scalar binding arithmetic)

private def clean : List Nat → Bool
  | [] => true
  | c :: rest =>
    c < 128 && ![34,35,39,47,92,96].contains c &&
      !(c == 46 && rest.head?.any space && (rest.dropWhile space).head? == some 46) &&
      !([43,45,60,62].contains c && rest.head?.any space &&
        (rest.dropWhile space).head? == some 61) && clean rest

private def numberToken : Token → Bool
  | .word w =>
    if !numberHead w then true else
    let digits := if w.getLast? == some 110 then w.dropLast else w
    digits == [48] || (digits.head? != some 48 && digits.all decimalDigit)
  | _ => true

private def fieldName (id : Ident) : Option Key := do
  _root_.guard (!id.isEmpty && !numberHead id && id != letters "__proto__")
  return .str (id.map Nat.toUInt16)

private structure Env where
  input : Ident
  names : List (Ident × Ref) := []
  variables : List (Ident × (Nat × Bool)) := []
  cells : List (Cell Locals.Expr) := []

private def path (env : Env) : Scalar.Expr → Option Path
  | .grouped e => path env e
  | .var id => do
    if let some (slot, _) := env.variables.lookup id then return .slot slot
    return .root (← env.names.lookup id)
  | .field lhs key => do return .field (← path env lhs) (← fieldName key)
  | .access lhs index => do
    let .natural _ i := index.ungroup | none
    _root_.guard (i < 4294967295)
    return .field (← path env lhs) (Key.index i)
  | _ => none

private def arguments : Scalar.Expr → Option (List Scalar.Expr)
  | .argsNil => some []
  | .argsCons a b => do return a :: (← arguments b)
  | _ => none

private abbrev Cells := List (Cell Locals.Expr)

private def fresh (cells : Cells) (cell : Cell Locals.Expr) : Cells × Point Locals.Expr :=
  (cells ++ [cell], Point.ref (cells.length + 2))

-- Literals only refer to earlier declarations. Reading a path in the
-- declaration prefix is pure. A nested aggregate receives a fresh
-- address even when its field values equal another aggregate's.
private def literal (env : Env) :
    Nat → Cells → Scalar.Expr → Option (Cells × Point Locals.Expr)
  | 0, _, _ => none
  | fuel+1, cells, node => do
    match node.ungroup with
    | .object args =>
      let fields ← arguments args
      let (cells, rev) ← fields.foldlM (fun (acc, prior) prop => do
        let .property id value := prop | none
        let k ← fieldName id
        _root_.guard ((prior.lookup k).isNone)
        let (next, v) ← literal env fuel acc value
        pure (next, (k, v) :: prior)) (cells, ([] : Fields Locals.Expr))
      return fresh cells (record rev.reverse)
    | .array args =>
      let entries ← arguments args
      _root_.guard (entries.length < 4294967296)
      let (cells, rev) ← entries.foldlM (fun (acc, prior) value => do
        let (next, v) ← literal env fuel acc value
        pure (next, v :: prior)) (cells, ([] : List (Point Locals.Expr)))
      return fresh cells (array rev.reverse)
    | e =>
      if let some p := path env e then
        let r ← p.address (start cells) empty
        return (cells, .ref r)
      return (cells, .value (← arithmetic {input := some env.input} e))

private def declare (fuel : Nat) (env : Env) (raw : List Item) : Option Env := do
  let .word kw :: .word id :: .punct 61 :: body := raw | none
  _root_.guard (kw == letters "const" && binding id && id != env.input && (env.names.lookup id).isNone)
  let (cells, .ref addr) ← literal env fuel env.cells (← scalar fuel body) | none
  return {env with cells, names := (id, addr) :: env.names}

private def numeric (env : Env) : Scalar.Expr → Option (Script.Expr Path)
  | .grouped e => numeric env e
  | .var id => do
    if id == env.input then return .input
    return .read (← path env (.var id))
  | .big n => some (.lit n)
  | .neg e => do
    match ← numeric env e with
    | .lit v => return .lit (-v)
    | a => return .scale (-1) a
  | .binary op l r => do
    let a ← numeric env l
    let b ← numeric env r
    match op, a, b with
    | .add, _, _ => some (.add a b)
    | .sub, _, _ => some (.sub a b)
    | .mul, .lit k, _ => some (.scale k b)
    | .mul, _, .lit k => some (.scale k a)
    | _, _, _ => none
  | e => do return .read (← path env e)

private def term (env : Env) : Scalar.Expr → Option Term
  | .grouped e => term env e
  | .branch cond yes no => do
    let .binary op l r := cond.ungroup | none
    _root_.guard (op == .eq || op == .ne)
    return .branch (op == .eq) (← path env l) (← path env r) (← term env yes) (← term env no)
  | e => do
    if let some p := path env e then return .path p
    return .arith (← numeric env e)

private def closedLiteral : Scalar.Expr → Bool
  | .array _ | .object _ => true
  | _ => false

private def available (env : Env) (name : Ident) :=
  binding name && name != env.input && (env.names.lookup name).isNone &&
    (env.variables.lookup name).isNone

private def spreadSource : List Item → Option (Bool × List Item)
  | [.group delim (.punct 46 :: .punct 46 :: .punct 46 :: tail)] => do
    _root_.guard (delim == 91 || delim == 123)
    let arg := if tail.getLast?.any (Item.atCode 44) then tail.dropLast else tail
    _root_.guard (!arg.any (Item.atCode 44))
    return (delim == 91, arg)
  | _ => none

-- Plan the private destination from the current source layout. The
-- emitted code is still evaluated separately and looks up the source
-- again at the point of the spread, after all preceding mutations.
private def spread (env : Env) (prior : List Stmt) (mutableVar : Bool) (name : Ident)
    (source : Path) (arrayMode : Bool) (excluded : List Key) (skip := 0) :
    Option (Env × List Stmt) := do
  _root_.guard (available env name)
  let before ← steps (start env.cells) empty prior.reverse
  let s := before.delta.store
  let src ← source.address s before.vars
  let mode ← if arrayMode then do
    let n ← (s src).size
    some (if skip == 0 then Spread.array n else Spread.tail n skip)
  else some (Spread.object excluded)
  let rows ← mode.rows s src
  let dst := env.cells.length + 2
  let id := env.variables.length
  let vars := (name, id, mutableVar) :: env.variables
  let cells := env.cells ++ [mode.reserve rows]
  return ({env with cells, variables := vars}, .spread id dst mode source :: prior)

private def ellipsis : List Item → Bool
  | .punct 46 :: .punct 46 :: .punct 46 :: _ => true
  | _ => false

private def aggregate : List Item → Option (MergeKind × List (List Item))
  | [.group delim raw] => do
    _root_.guard (delim == 91 || delim == 123)
    let entries := if raw.getLast?.any (Item.atCode 44) then raw.dropLast else raw
    let parts := if raw.isEmpty then [] else entries.splitOnP (Item.atCode 44)
    return (if delim == 91 then .array else .object, parts)
  | _ => none

private def explicit (kind : MergeKind) (raw : List Item) : Option (Key × List Item) := do
  if kind == .array then
    -- Positions are assigned after concatenating all the iterators.
    return (.index 0, raw)
  match raw with
  | [.word id] => return (← fieldName id, raw)
  | .word id :: .punct 58 :: rhs => return (← fieldName id, rhs)
  | _ => none

private inductive Built where
  | value (term : Term)
  | literal (dst : Ref) (spec : Merge)

private def Built.inner (prior : List Stmt) : Built → List Stmt × Term
  | .value term => (prior, term)
  | .literal dst m => (.init dst m :: prior, .path (.root dst))

private def Built.bind (id : Nat) : Built → Stmt
  | .value term => .bind id term
  | .literal dst m => .merge id dst m

-- Effects in operands are unsupported. Consequently a nested literal
-- may be prepared in a private cell before reading the containing
-- aggregate's other operands. Initializers.execute proves that such
-- steps cannot affect existing variables or lower addresses.
private def build : Nat → Env → List Stmt → List Item → Bool → Option (Env × List Stmt × Built)
  | 0, _, _, _, _ => none
  | fuel+1, env, prior, raw, allowClosed => do
    if let some e := scalar (fuel+1) raw then
      if !closedLiteral e.ungroup then return (env, prior, .value (← term env e))
      if allowClosed then
        if let some (cells, .ref r) := literal {input := env.input} (fuel+1) env.cells e then
          return ({env with cells}, prior, .value (.path (.root r)))
    if let [.group 40 inner] := raw then return ← build fuel env prior inner allowClosed
    let (kind, entries) ← aggregate raw
    let mut env := env
    let mut prior := prior
    let mut seen := ([] : List Key)
    let mut parts := ([] : List Piece)
    for raw in entries do
      if ellipsis raw then
        let source ← path env (← scalar fuel (raw.drop 3))
        if kind == .object then
          parts := .source (.object []) source :: parts
        else
          let before ← steps (start env.cells) empty prior.reverse
          let addr ← source.address before.delta.store before.vars
          let size ← (before.delta.store addr).size
          parts := .source (.array size) source :: parts
      else
        let (k, rhs) ← explicit kind raw
        if kind == .object then
          _root_.guard (!seen.contains k)
          seen := k :: seen
        let (next, stmts, built) ← build fuel env prior rhs true
        let (stmts, value) := built.inner stmts
        env := next
        prior := stmts
        parts := .entry k value :: parts
    let before ← steps (start env.cells) empty prior.reverse
    let dst := env.cells.length + 2
    let ordered := parts.reverse
    let all ← gather before.delta.store before.vars dst ordered
    _root_.guard (kind == .object || all.fields.length < 4294967296)
    let rows := kind.finish all.fields
    let cells := env.cells ++ [kind.reserve rows]
    return ({env with cells}, prior, .literal dst ⟨kind, ordered⟩)

-- New nested cells are initialized before the statement executes.
-- Check the addresses of all earlier arguments at each boundary.
-- Graph.arguments_captured and Graph.destination_captured justify
-- delaying their effect-free reads until after these private steps.
private def operand (fuel : Nat) (env : Env) (prior : List Stmt) (held : List Path)
    (raw : List Item) : Option (Env × List Stmt × Term) := do
  let (env, rev, built) ← build fuel env prior raw false
  let (rev, value) := built.inner rev
  if rev.length != prior.length && !held.isEmpty then
    let added := rev.take (rev.length - prior.length)
    _root_.guard (added ++ prior == rev)
    _root_.guard (canDelay (start env.cells) prior.reverse added.reverse held)
  return (env, rev, value)

private def assignCall : List Item → Option (List Item × List (List Item))
  | [.word owner, .punct 46, .word method, .group 40 args] => do
    _root_.guard (owner == letters "Object" && method == letters "assign")
    let args := if args.getLast?.any (Item.atCode 44) then args.dropLast else args
    let dest :: others := args.splitOnP (Item.atCode 44) | none
    return (dest, others)
  | _ => none

private def assignSources (env : Env) (prior : List Stmt) (fuel : Nat)
    (target : Option Path) (others : List (List Item)) : Option (Env × List Stmt × List Path) := do
  let mut env := env
  let mut prior := prior
  let mut sources := ([] : List Path)
  for arg in others do
    let held := target.toList ++ sources.reverse
    let (next, stmts, .path source) ← operand fuel env prior held arg | none
    env := next
    prior := stmts
    sources := source :: sources
  return (env, prior, sources.reverse)

-- The object literal target of Object.assign({}, ...) is private until
-- the returned reference is bound. Its shape follows the first
-- occurrence of each enumerable key, in source evaluation order.
private def assignBinding (env : Env) (prior : List Stmt) (fuel : Nat) (name : Ident)
    (mutableVar : Bool) (dest : List Item) (others : List (List Item)) :
    Option (Env × List Stmt) := do
  let target ← if let [.group 123 []] := dest then some none
    else do some (some (← path env (← scalar fuel dest)))
  let (env, prior, sources) ← assignSources env prior fuel target others
  let (cells, receiver) ← match target with
    | some p => some (env.cells, Target.existing p)
    | none => do
      let before ← steps (start env.cells) empty prior.reverse
      let refs ← sources.mapM (Path.address before.delta.store before.vars)
      let rows := Fresh.result before.delta.store refs
      let reserved := (Spread.object []).reserve rows
      some (env.cells ++ [reserved], Target.fresh (env.cells.length + 2))
  let id := env.variables.length
  let variables := (name, id, mutableVar) :: env.variables
  return ({env with variables, cells}, .assignResult ⟨id, receiver, sources⟩ :: prior)

private inductive Place where
  | field (path : Path) (key : Key)
  | variable (id : Nat)

private def Place.write (value : Term) : Place → Stmt
  | .field p key => .set p key value
  | .variable id => .bind id value

private def Place.old : Place → Path
  | .field p k => .field p k
  | .variable id => .slot id

private def Place.held : Place → List Path
  | .field p _ => [p]
  | .variable _ => []

private def place (fuel : Nat) (env : Env) (raw : List Item) : Option Place := do
  match ← path env (← scalar fuel raw) with
  | .field p k => return .field p k
  | .slot id =>
    let [.word name] := raw | none
    let some (_, true) := env.variables.lookup name | none
    return .variable id
  | .root _ => none

private def statement (env : Env) (prior : List Stmt) (fuel : Nat) (raw : List Item) :
    Option (Env × List Stmt) := do
  if let some (dest, others) := assignCall raw then
    let target ← path env (← scalar fuel dest)
    let (env, prior, sources) ← assignSources env prior fuel (some target) others
    return (env, .assign target sources :: prior)
  let (lhs, .punct 61 :: rhs) := raw.span (fun item => !item.atCode 61) | none
  let plus := lhs.getLast?.any (Item.atCode 43)
  let minus := lhs.getLast?.any (Item.atCode 45)
  let target := if plus || minus then lhs.dropLast else lhs
  let dest ← place fuel env target
  let (env, prior, value) ← if plus || minus then do
    let old := Script.Expr.read dest.old
    let value ← numeric env (← scalar fuel rhs)
    some (env, prior, Term.arith (if plus then .add old value else .sub old value))
  else
    operand fuel env prior dest.held rhs
  return (env, dest.write value :: prior)

private def picked : List Item → Option (Key × Item)
  | [.word name] => do return (← fieldName name, .word name)
  | [.word prop, .punct 58, alias] => do return (← fieldName prop, alias)
  | _ => none

-- Rest is optional. Elisions consume an iterator position without
-- reading a binding. Every nested pattern checks its own source, so a
-- record with numeric keys cannot be mistaken for an iterable array.
private def pattern : Nat → Env → List Stmt → Bool → Path → Item → Option (Env × List Stmt)
  | 0, _, _, _, _, _ => none
  | _+1, env, prior, mutableVar, source, .word name => do
    _root_.guard (available env name)
    let id := env.variables.length
    let variables := (name, id, mutableVar) :: env.variables
    return ({env with variables}, .bind id (.path source) :: prior)
  | fuel+1, env, prior, mutableVar, source, .group delim fields => do
    _root_.guard ((delim == 91 || delim == 123) && !fields.isEmpty)
    let before ← steps (start env.cells) empty prior.reverse
    let src ← source.address before.delta.store before.vars
    let isArray := delim == 91
    _root_.guard (!isArray || (before.delta.store src).size.isSome)
    let parts := fields.splitOnP (Item.atCode 44)
    let (leading, rest) := match parts.getLast? with
      | some [.punct 46, .punct 46, .punct 46, .word id] => (parts.dropLast, some id)
      | some [] => (parts.dropLast, none)
      | _ => (parts, none)
    let mut env := env
    let mut prior := prior
    let mut keys := ([] : List Key)
    for (raw, i) in leading.zipIdx do
      if isArray && raw.isEmpty then continue
      let (key, item) ← if isArray then do
        let [value] := raw | none
        some (Key.index i, value)
      else picked raw
      let (next, stmts) ← pattern fuel env prior mutableVar (.field source key) item
      env := next
      prior := stmts
      keys := key :: keys
    if let some name := rest then
      return ← spread env prior mutableVar name source isArray (if isArray then [] else keys.reverse)
        leading.length
    _root_.guard (!keys.isEmpty)
    return (env, prior)
  | _+1, _, _, _, _, _ => none

private def assignRest (fuel : Nat) (env : Env) (prior : List Stmt) (src : Ref)
    (isArray : Bool) (excluded : List Key) (explicitCount : Nat) (raw : List Item) :
    Option (Env × List Stmt) := do
  let dest ← place fuel env raw
  let before ← steps (start env.cells) empty prior.reverse
  let s := before.delta.store
  let (mode, kind) ← if isArray then do
    let n ← (s src).size
    some (Spread.tail n explicitCount, MergeKind.array)
  else some (Spread.object excluded, MergeKind.object)
  let rows ← mode.rows s src
  let dst := env.cells.length + 2
  let cells := env.cells ++ [mode.reserve rows]
  let prepare := Stmt.init dst ⟨kind, [.source mode (.root src)]⟩
  if !dest.held.isEmpty then
    _root_.guard (canDelay (start cells) prior.reverse [prepare] dest.held)
  return ({env with cells}, dest.write (.path (.root dst)) :: prepare :: prior)

private def selection : List Item → Option (Key × List Item)
  | [.word name] => do return (← fieldName name, [.word name])
  | .word prop :: .punct 58 :: target => do return (← fieldName prop, target)
  | _ => none

-- ECMA-262 §13.15.5. A pattern records its source reference once.
-- Each element resolves its own target and reads from the live source
-- after earlier writes. Rest consumes what remains at that point.
private def assignPattern : Nat → Env → List Stmt → Path → List Item → Option (Env × List Stmt)
  | 0, _, _, _, _ => none
  | fuel+1, env, prior, source, raw => do
    let [.group delim fields] := raw |
      return (env, (← place (fuel+1) env raw).write (.path source) :: prior)
    _root_.guard ((delim == 91 || delim == 123) && !fields.isEmpty)
    let before ← steps (start env.cells) empty prior.reverse
    let src ← source.address before.delta.store before.vars
    let isArray := delim == 91
    _root_.guard (!isArray || (before.delta.store src).size.isSome)
    let parts := fields.splitOnP (Item.atCode 44)
    let (leading, rest) := match parts.getLast? with
      | some (.punct 46 :: .punct 46 :: .punct 46 :: target) => (parts.dropLast, some target)
      | some [] => (parts.dropLast, none)
      | _ => (parts, none)
    let mut env := env
    let mut prior := Stmt.recordSource source src :: prior
    let mut keys := ([] : List Key)
    for (part, i) in leading.zipIdx do
      if isArray && part.isEmpty then continue
      let (key, target) ← if isArray then some (Key.index i, part) else selection part
      let (next, stmts) ← assignPattern fuel env prior (.field (.root src) key) target
      env := next
      prior := stmts
      keys := key :: keys
    if let some target := rest then
      return ← assignRest fuel env prior src isArray keys.reverse leading.length target
    _root_.guard (!keys.isEmpty)
    return (env, prior)

private def assignmentPattern : List Item → Option (Item × List Item)
  | [.group 40 (.group delim fields :: .punct 61 :: rhs)] => do
    _root_.guard (delim == 91 || delim == 123)
    return (.group delim fields, rhs)
  | .group 91 fields :: .punct 61 :: rhs => some (.group 91 fields, rhs)
  | _ => none

private def command (fuel : Nat) (acc : Env × List Stmt) (raw : List Item) :
    Option (Env × List Stmt) := do
  let (env, prior) := acc
  if let some (target, rhs) := assignmentPattern raw then
    let (env, prior, .path source) ← operand fuel env prior [] rhs | none
    return ← assignPattern fuel env prior source [target]
  if let .word kw :: .group delim fields :: .punct 61 :: body := raw then
    if kw == letters "let" || kw == letters "const" then
      let (env, prior, built) ← build fuel env prior body true
      let (prior, .path source) := built.inner prior | none
      return ← pattern fuel env prior (kw == letters "let") source (.group delim fields)
  if let .word kw :: .word name :: .punct 61 :: body := raw then
    let mutableVar := kw == letters "let"
    _root_.guard ((mutableVar || kw == letters "const") && available env name)
    if let some (dest, args) := assignCall body then
      return ← assignBinding env prior fuel name mutableVar dest args
    if let some (arrayMode, arg) := spreadSource body then
      let source ← path env (← scalar fuel arg)
      return ← spread env prior mutableVar name source arrayMode []
    if prior.isEmpty && !mutableVar then
      if let some next := declare fuel env raw then return (next, [])
    let (env, prior, built) ← build fuel env prior body true
    let id := env.variables.length
    let vars := (name, id, mutableVar) :: env.variables
    return ({env with variables := vars}, built.bind id :: prior)
  statement env prior fuel raw

private def parse (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (clean text)
  let tokens ← lex text
  _root_.guard (tokens.all numberToken)
  let fuel := text.length
  let inputFile ← entry typed fuel (← group [] [] tokens)
  let some input := inputFile.input | none
  let stmts := inputFile.code.splitOnP (Item.atCode 59)
  let some [] := stmts.getLast? | none
  let some (.word ret :: result) := stmts.dropLast.getLast? | none
  _root_.guard (ret == letters "return")
  let (env, rev) ← stmts.dropLast.dropLast.foldlM (command fuel) ({input}, [])
  _root_.guard (!env.cells.isEmpty)
  let result ← term env (← scalar fuel result)
  return ⟨inputFile.name, input, env.names.reverse, ⟨env.cells, rev.reverse, result⟩, inputFile.post⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let f ← parse typed text
  if f.supported then some f else none

theorem supported {typed : Bool} {text : List Nat} {f : File} (ok : read typed text = some f) :
    f.supported = true := by
  obtain ⟨g, _, eq⟩ := Option.bind_eq_some_iff.mp ok
  split at eq
  · cases eq
    assumption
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

def check (ts js : List Nat) := (readPair ts js).any File.verify

def runFile (reading : Option File) (name : Ident) (x : Int) : Option (Finish Int) := do
  let f ← reading
  if name = f.name then f.program.executeDirect x else none

def Executed (ts js : List Nat) (f : File) (x : Int) :=
  ∃ out, runFile (readTS ts) f.name x = some out ∧ runFile (readJS js) f.name x = some out ∧
    out.result = .ok (f.observe x).result ∧
    Replay.replay (allocate f.program.cells x) out.events = some out.heap ∧
    ∀ r, (out.heap r).ownKeys = (allocate f.program.cells x r).ownKeys ∧
      (out.heap r).proto = (allocate f.program.cells x r).proto

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ x, Executed ts js f x ∧ f.holds (f.observe x) = true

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

theorem Corresponds.supported (pair : Corresponds ts js f) : f.supported = true :=
  Reader.supported pair.1

theorem Corresponds.executed (pair : Corresponds ts js f) (x : Int) : Executed ts js f x := by
  obtain ⟨out, ran, result, replay, shape⟩ := File.executed pair.supported x
  obtain ⟨summary, ok⟩ := Option.isSome_iff_exists.mp pair.supported
  have direct := (Program.direct_same ok x).trans ran
  refine ⟨out, ?_, ?_, result, replay, shape⟩ <;> simp [runFile, pair.1, pair.2, direct]

theorem Corresponds.correct (pair : Corresponds ts js f) (verified : f.verify = true) :
    ProgramCorrect ts js :=
  ⟨f, pair, fun x => ⟨pair.executed x, (f.verify_iff.mp verified).2 x⟩⟩

def Counterexample (ts js : List Nat) (f : File) (o : Observation) : Prop :=
  ∃ out, runFile (readTS ts) f.name o.input = some out ∧
    runFile (readJS js) f.name o.input = some out ∧
    out.result = .ok o.result ∧ f.holds o = false

theorem Corresponds.exposes {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : Counterexample ts js f o := by
  obtain ⟨out, src, dst, got, _⟩ := pair.executed o.input
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  exact ⟨out, src, dst, got.trans (congrArg (fun v : Observation => Except.ok v.result) eq.symm), failed⟩

theorem Corresponds.refuted {o : Observation} (pair : Corresponds ts js f)
    (hit : f.counterexample = some o) : ¬ProgramCorrect ts js := by
  rintro ⟨g, other, all⟩
  obtain rfl := Option.some.inj (pair.1.symm.trans other.1)
  have yes := (all o.input).2
  obtain ⟨eq, failed⟩ := File.counterexample_correct hit
  rw [← eq, failed] at yes
  contradiction

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, found, yes⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp found).correct yes
  · rintro ⟨file, pair, all⟩
    have yes := file.verify_iff.mpr ⟨pair.supported, fun x => (all x).2⟩
    simp [check, readPair_iff.mpr pair, yes]

end ECMA.Objects.Graph
