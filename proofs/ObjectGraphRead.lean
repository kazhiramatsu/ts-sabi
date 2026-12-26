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

private def clean (line : Bool) : List Nat → Bool
  | [] => true
  | 61 :: 62 :: rest => !line && clean false rest
  | c :: rest =>
    c < 128 && ![34,35,39,47,92,96].contains c &&
      !(c == 46 && rest.head?.any space && (rest.dropWhile space).head? == some 46) &&
      !([43,45,60,62].contains c && rest.head?.any space &&
        (rest.dropWhile space).head? == some 61) &&
      clean (space c && (line || lineEnd c)) rest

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
  typed : Bool := false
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

private abbrev Position := ECMA.Arrays.Sparse.RangeOps.Index

private def position (fuel : Nat) (raw : List Item) : Option Position := do
  let n ← match (← scalar fuel raw).ungroup with
    | .natural _ n => some (Int.ofNat n)
    | .neg (.natural _ n) => some (-(Int.ofNat n))
    | _ => none
  if h : n.natAbs ≤ ECMA.Arrays.Sparse.maxLength then return ⟨n, h⟩
  none

private abbrev MethodCall := Ident × List (List Item)

private def copying (name : Ident) :=
  name == letters "slice" || name == letters "toReversed" || name == letters "with"

private def rangeBounds (fuel : Nat) : List (List Item) → Option (Position × Option Position)
  | [] => some (⟨0, by decide⟩, none)
  | [a] => do some (← position fuel a, none)
  | [a,b] => do some (← position fuel a, some (← position fuel b))
  | _ => none

private def copyingStep (fuel : Nat) (env : Env) (prior : List Stmt) (src : Ref)
    (call : MethodCall) : Option (Env × List Stmt × ArrayOps.Copy) := do
  let (method, args) := call
  if method == letters "toReversed" then
    _root_.guard args.isEmpty
    return (env, prior, .toReversed)
  if method == letters "slice" then
    let (lo, hi) ← rangeBounds fuel args
    return (env, prior, .slice lo hi)
  _root_.guard (method == letters "with")
  let [pos, arg] := args | none
  let (env, prior, value) ← operand fuel env prior [.root src] arg
  return (env, prior, .replace (← position fuel pos) value)

private def joining (name : Ident) := name == letters "concat" || name == letters "flat"

private def argumentTerms (fuel : Nat) (env : Env) (prior : List Stmt) (src : Ref)
    (args : List (List Item)) : Option (Env × List Stmt × List Term) := do
  let mut env := env
  let mut prior := prior
  let mut terms := ([] : List Term)
  for raw in args do
    let (next, stmts, term) ← operand fuel env prior [.root src] raw
    terms := term :: terms
    env := next
    prior := stmts
  return (env, prior, terms.reverse)

private def joinStep (fuel : Nat) (env : Env) (prior : List Stmt) (src : Ref)
    (call : MethodCall) : Option (Env × List Stmt × ArrayOps.Join) := do
  let (method, args) := call
  if method == letters "flat" then
    let depth ← match args with
      | [] => some (⟨1, by decide⟩ : Position)
      | [raw] => position fuel raw
      | _ => none
    -- An acyclic path visits at most the number of allocated cells.
    -- Cyclic requests still have to finish within this budget.
    return (env, prior, .flat depth env.cells.length)
  _root_.guard (method == letters "concat")
  let (env, prior, terms) ← argumentTerms fuel env prior src args
  return (env, prior, .concat terms)

private def patching (name : Ident) := name == letters "splice" || name == letters "toSpliced"

private def patchStep (fuel : Nat) (env : Env) (prior : List Stmt) (src : Ref)
    (call : MethodCall) : Option (Env × List Stmt × ArrayOps.Patch) := do
  let (method, args) := call
  let mutating := method == letters "splice"
  match args with
  | [] => return (env, prior, ⟨mutating, .omitted, []⟩)
  | [raw] => return (env, prior, ⟨mutating, .fromIndex (← position fuel raw), []⟩)
  | start :: count :: rest =>
    let lo ← position fuel start
    let remove ← position fuel count
    let (env, prior, terms) ← argumentTerms fuel env prior src rest
    return (env, prior, ⟨mutating, .replace lo remove, terms⟩)

private def mapping (name : Ident) := name == letters "map" || name == letters "flatMap"

-- Contextual typing needs no annotation. Explicit bigint annotations
-- are consumed only by the TS reader. Parameter slots are local to the
-- callback and may shadow any outer variable, including the input.
private def callbackName (typed : Bool) (params : List Item) : Option Ident := do
  if let [.word id] := params then
    _root_.guard (binding id)
    return id
  _root_.guard typed
  Locals.Reader.parameter true params

private def arrowTail (typed : Bool) (result : String) (rest : List Item) : Option (List Item) := do
  let rest := match rest with
    | .punct 58 :: .word ty :: tail =>
      if typed && (ty == letters result || (result == "void" && ty == letters "bigint")) then tail else []
    | _ => rest
  let .arrow :: body := rest | none
  return body

private def arrow (typed : Bool) (result : String) (args : List (List Item)) :
    Option (Option Ident × List Item) := do
  let [raw] := args | none
  match raw with
  | .word id :: .arrow :: body =>
    _root_.guard (binding id)
    return (some id, body)
  | .group 40 params :: rest =>
    let name ← if params.isEmpty then some none else (callbackName typed params).map some
    return (name, ← arrowTail typed result rest)
  | _ => none

private def callbackEnv (env : Env) (name : Option Ident) (mutableVar : Bool) : Env :=
  match name with
  | none => env
  | some id =>
    {env with
      input := if id == env.input then [] else env.input
      variables := (id, env.variables.length, mutableVar) :: env.variables}

private def mapStep (fuel : Nat) (env : Env) (call : MethodCall) : Option ArrayOps.Mapper := do
  let (name, raw) ← arrow env.typed "bigint" call.2
  let slot := env.variables.length
  let localEnv := callbackEnv env name false
  let e ← scalar fuel raw
  if call.1 == letters "map" then return ⟨slot, .single (← term localEnv e)⟩
  if let .array args := e.ungroup then
    let values ← arguments args
    return ⟨slot, .literal (← values.mapM (term localEnv))⟩
  return ⟨slot, .flatten (← term localEnv e)⟩

private def predicateStep (fuel : Nat) (env : Env) (args : List (List Item)) :
    Option ArrayOps.Predicate := do
  let (name, raw) ← arrow env.typed "boolean" args
  let localEnv := callbackEnv env name false
  let .binary comparison left right := (← scalar fuel raw).ungroup | none
  let op ← match comparison with
    | .eq => some ArrayOps.Comparison.eq
    | .ne => some .ne
    | .lt => some .lt
    | .le => some .le
    | .gt => some .gt
    | .ge => some .ge
    | _ => none
  return ⟨env.variables.length, ← term localEnv left, op, ← term localEnv right⟩

private def simpleUpdate (fuel : Nat) (env : Env) (raw : List Item) : Option Update := do
  let code := match raw with | [.group 40 inner] => inner | _ => raw
  let (next, [stmt]) ← statement env [] fuel code | none
  _root_.guard (next.cells.length == env.cells.length)
  match stmt with
  | .bind id rhs => return .bind id rhs
  | .set p key rhs => return .set p key rhs
  | _ => none

private def eachStep (fuel : Nat) (env : Env) (args : List (List Item)) :
    Option ArrayOps.Each := do
  let (name, raw) ← arrow env.typed "void" args
  let localEnv := callbackEnv env name true
  let body ← match raw with
    | [.group 123 []] => some []
    | [.group 123 block] => do
      let stmts := block.splitOnP (Item.atCode 59)
      let some [] := stmts.getLast? | none
      stmts.dropLast.mapM (simpleUpdate fuel localEnv)
    | _ => do some [← simpleUpdate fuel localEnv raw]
  return ⟨env.variables.length, body⟩

private def folding (name : Ident) := name == letters "reduce" || name == letters "reduceRight"

-- Peel calls from right to left. Their receiver and arguments are
-- evaluated from left to right when building the statement sequence.
private def methodChain : Nat → List Item → Option (List Item × List MethodCall)
  | 0, _ => none
  | fuel+1, raw => do
    let .group 40 args :: .word method :: .punct 46 :: preceding := raw.reverse | none
    _root_.guard (method == letters "reverse" || method == letters "copyWithin" ||
      method == letters "fill" || copying method || joining method || patching method ||
      mapping method || method == letters "filter" || method == letters "forEach" || folding method)
    let values := if args.getLast?.any (Item.atCode 44) then args.dropLast else args
    let parts := if args.isEmpty then [] else values.splitOnP (Item.atCode 44)
    _root_.guard (!parts.any List.isEmpty)
    let base := preceding.reverse
    let call := (method, parts)
    if let some (target, calls) := methodChain fuel base then
      return (target, calls ++ [call])
    return (base, [call])

private def methodStep (fuel : Nat) (env : Env) (prior : List Stmt) (dst : Ref)
    (call : MethodCall) : Option (Env × List Stmt × ArrayOps.Mutation) := do
  let (method, parts) := call
  if method == letters "reverse" then
    _root_.guard parts.isEmpty
    return (env, prior, .reverse)
  if method == letters "copyWithin" then
    let target :: first :: stop := parts | none
    let last ← match stop with
      | [] => some none
      | [v] => do some (some (← position fuel v))
      | _ => none
    return (env, prior, .copyWithin (← position fuel target) (← position fuel first) last)
  _root_.guard (method == letters "fill")
  let arg :: bounds := parts | none
  let (env, prior, v) ← operand fuel env prior [.root dst] arg
  let (start, stop) ← rangeBounds fuel bounds
  return (env, prior, .fill v start stop)

-- Capture the original receiver once. A copying operation changes the
-- active receiver for the rest of the chain. Each later argument reads
-- the heap produced by all preceding methods.
private def arrayChain (fuel : Nat) (env : Env) (prior : List Stmt)
    (base : List Item) (calls : List MethodCall) : Option (Env × List Stmt × Ref) := do
  let (env, prior, .path path) ← operand fuel env prior [] base | none
  let before ← steps (start env.cells) empty prior.reverse
  let original ← path.address before.delta.store before.vars
  let size ← (before.delta.store original).size
  let mut env := env
  let mut prior := Stmt.recordSource path original :: prior
  let mut active := original
  let mut n := size
  for call in calls do
    if call.1 == letters "filter" then
      let p ← predicateStep fuel env call.2
      let state ← steps (start env.cells) empty prior.reverse
      let values ← p.selected state.delta.store state.vars active (List.range n)
      _root_.guard (values.length < 4294967296)
      let dst := env.cells.length + 2
      env := {env with cells := env.cells ++ [ArrayOps.reserve values.length]}
      prior := .filterArray active dst n p :: prior
      active := dst
      n := values.length
    else if mapping call.1 then
      let op ← mapStep fuel env call
      let state ← steps (start env.cells) empty prior.reverse
      let values ← op.items state.delta.store state.vars active (List.range n)
      _root_.guard (values.length < 4294967296)
      let dst := env.cells.length + 2
      env := {env with cells := env.cells ++ [ArrayOps.reserve values.length]}
      prior := .mapArray active dst n op :: prior
      active := dst
      n := values.length
    else if patching call.1 then
      let (next, stmts, op) ← patchStep fuel env prior active call
      _root_.guard (op.allowed n)
      let dst := next.cells.length + 2
      env := {next with cells := next.cells ++ [ArrayOps.reserve (op.size n)]}
      prior := .patchArray active dst n op :: stmts
      active := dst
      n := op.size n
    else if joining call.1 then
      let (next, stmts, op) ← joinStep fuel env prior active call
      let state ← steps (start next.cells) empty stmts.reverse
      let values ← op.items state.delta.store state.vars active
      _root_.guard (values.length < 4294967296)
      let dst := next.cells.length + 2
      env := {next with cells := next.cells ++ [ArrayOps.reserve values.length]}
      prior := .joinArray active dst op :: stmts
      active := dst
      n := values.length
    else if copying call.1 then
      let (next, stmts, op) ← copyingStep fuel env prior active call
      let plan ← op.plan n
      let dst := next.cells.length + 2
      env := {next with cells := next.cells ++ [ArrayOps.reserve plan.length]}
      prior := .copyArray active dst n op :: stmts
      active := dst
      n := plan.length
    else
      let (next, stmts, op) ← methodStep fuel env prior active call
      env := next
      prior := .mutate active n op :: stmts
  return (env, prior, active)

-- A direct return uses a private slot beyond every preceding
-- declaration. Callback parameters are visible only within the arrow.
private def foldStep (fuel : Nat) (env : Env) (prior : List Stmt)
    (base : List Item) (calls : List MethodCall) (terminal : Bool) :
    Option (Env × List Stmt × Nat) := do
  let some (method, args) := calls.getLast? | none
  _root_.guard (folding method)
  let (env, prior, src) ← arrayChain fuel env prior base calls.dropLast
  let (.group 40 params :: tail) :: initial := args | none
  let [a,b] := params.splitOnP (Item.atCode 44) | none
  let acc ← callbackName env.typed a
  let value ← callbackName env.typed b
  _root_.guard (acc != value)
  let localEnv := callbackEnv (callbackEnv env (some acc) false) (some value) false
  let body ← term localEnv (← scalar fuel (← arrowTail env.typed "bigint" tail))
  let (env, prior, seed) ← match initial with
    | [] => some (env, prior, none)
    | [raw] => do
      let (next, stmts, arg) ← operand fuel env prior [.root src] raw
      some (next, stmts, some arg)
    | _ => none
  let before ← steps (start env.cells) empty prior.reverse
  let size ← (before.delta.store src).size
  let op : ArrayOps.Fold := ⟨method == letters "reduceRight", env.variables.length, body, seed⟩
  let id := if terminal then prior.length + 1 else env.variables.length
  return (env, .foldArray id src size op :: prior, id)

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
    if let some (base, calls) := methodChain fuel body then
      if calls.getLast?.any (fun call => folding call.1) then
        let (env, prior, id) ← foldStep fuel env prior base calls false
        let variables := (name, id, mutableVar) :: env.variables
        return ({env with variables}, prior)
      let (env, prior, dst) ← arrayChain fuel env prior base calls
      let id := env.variables.length
      let variables := (name, id, mutableVar) :: env.variables
      return ({env with variables}, .bind id (.path (.root dst)) :: prior)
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
  if let some (base, calls) := methodChain fuel raw then
    if let some (method, args) := calls.getLast? then
      if method == letters "forEach" then
        let (env, prior, src) ← arrayChain fuel env prior base calls.dropLast
        let before ← steps (start env.cells) empty prior.reverse
        let size ← (before.delta.store src).size
        let op ← eachStep fuel env args
        return (env, .forEach src size op :: prior)
    let (env, prior, _) ← arrayChain fuel env prior base calls
    return (env, prior)
  statement env prior fuel raw

private def parse (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (clean false text)
  let tokens ← lex text
  _root_.guard (tokens.all numberToken)
  let fuel := text.length
  let inputFile ← entry typed fuel (← group [] [] tokens)
  let some input := inputFile.input | none
  let stmts := inputFile.code.splitOnP (Item.atCode 59)
  let some [] := stmts.getLast? | none
  let some (.word ret :: result) := stmts.dropLast.getLast? | none
  _root_.guard (ret == letters "return")
  let (env, rev) ← stmts.dropLast.dropLast.foldlM (command fuel) ({input, typed}, [])
  let (env, rev, result) ← if let some (base, calls) := methodChain fuel result then do
    let (env, rev, id) ← foldStep fuel env rev base calls true
    some (env, rev, Term.path (.slot id))
  else do
    some (env, rev, ← term env (← scalar fuel result))
  _root_.guard (!env.cells.isEmpty)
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
