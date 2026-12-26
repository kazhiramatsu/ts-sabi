import EcmaSyntax
import JavaScript
import ProjectGraph
import EcmaSequences
import EcmaOptional

/- Decode only the emitted JavaScript character stream. There are no
   parameter types, signatures or postconditions in this reader. The JS
   parser is shared with the checks on output files, including statement
   boundaries and operator precedence. Malformed syntax outside the
   supported subset is also checked by the compiler's JS parser. -/
namespace ECMA
open Source

namespace Reader

private def constant (n : Ident) : Option Primitive.Value :=
  if n == letters "null" then some .null
  else if n == letters "undefined" then some .undef
  else if n == letters "NaN" then some (.num .nan)
  else if n == letters "Infinity" then some (.num (.ord 0x7ff0000000000000))
  else none

private def conversion (n : Ident) : Option Intrinsic :=
  if n == letters "Boolean" then some .boolean
  else if n == letters "Number" then some .number
  else if n == letters "BigInt" then some .bigInt
  else none

private def method (root field : Ident) : Option Intrinsic :=
  if root == letters "Math" then
    if field == letters "abs" then some .abs
    else if field == letters "floor" then some .floor
    else if field == letters "ceil" then some .ceil
    else if field == letters "trunc" then some .trunc
    else if field == letters "round" then some .round
    else if field == letters "sign" then some .sign
    else if field == letters "min" then some .min
    else if field == letters "max" then some .max
    else none
  else if root == letters "Number" then
    if field == letters "isNaN" then some .isNaN
    else if field == letters "isFinite" then some .isFinite
    else if field == letters "isInteger" then some .isInteger
    else if field == letters "isSafeInteger" then some .isSafeInteger
    else none
  else if root == letters "Object" && field == letters "is" then some .objectIs
  else none

-- Constants and standard globals cannot be shadowed, including by an
-- import or by a local declaration later in the same block.
-- Special bindings of function bodies are outside this direct-call subset.
private def binding (n : Ident) : Bool :=
  !n.isEmpty && !numberHead n && n.all wordUnit && (constant n).isNone &&
  (conversion n).isNone && n != letters "Math" && n != letters "Object" &&
  n != letters "arguments" && n != letters "eval" && !Template.reserved n

-- Named String.prototype calls retain their receiver, including when
-- the Reference is parenthesized. A detached value or computed method
-- has no rule. A textReceiver node represents GetValue before the first
-- argument, while method dispatch follows the last argument.
private def textMethod (field : Ident) : Option Intrinsic :=
  if field == letters "charAt" then some .charAt
  else if field == letters "at" then some .textAt
  else if field == letters "charCodeAt" then some .charCodeAt
  else if field == letters "codePointAt" then some .codePointAt
  else if field == letters "includes" then some .includes
  else if field == letters "startsWith" then some .startsWith
  else if field == letters "endsWith" then some .endsWith
  else if field == letters "indexOf" then some .indexOf
  else if field == letters "lastIndexOf" then some .lastIndexOf
  else if field == letters "slice" then some .slice
  else if field == letters "substring" then some .substring
  else if field == letters "concat" then some .concat
  else none

-- §13.13 requires parentheses between coalescing and logical operators.
-- Scalar.Expr.grouped records those parentheses until this check.
private def mixes (parent : Scalar.Binary) : Scalar.Expr → Bool
  | .binary op _ _ =>
    (parent == .coalesce && (op == .andOp || op == .orOp)) ||
      ((parent == .andOp || parent == .orOp) && op == .coalesce)
  | _ => false

-- A grouped callee ending in a chain, such as (x?.at)(i), may lose the
-- short-circuit before its argument list. Do not treat it as x?.at(i).
-- Parentheses on a value, such as (x?.at(i)).length, stay supported.
private def openChain : Scalar.Expr → Bool
  | .field receiver key => Optional.marker key || openChain receiver
  | .access receiver _ | .call receiver _ => openChain receiver
  | _ => false

mutual
  private def call (locals : List Ident) (tail : List Optional.Link)
      (optional : Option Ident) (args : List Expr) : Scalar.Expr → Option Expr
    | .grouped t => do
      _root_.guard (!openChain t)
      call locals tail optional args t
    | .var name => do
      _root_.guard optional.isNone
      if name.isEmpty then
        _root_.guard (2 ≤ args.length)
        return ← Optional.compile (.prim .sequence args) tail
      _root_.guard (!locals.contains name)
      if let some op := conversion name then return ← Optional.compile (.prim op args) tail
      return ← Optional.compile (.call name args) tail
    | .field receiver field => do
      if Optional.marker field then
        _root_.guard optional.isNone
        return ← call locals tail (some field) args receiver
      if let some op := textMethod field then
        let link := match optional with
          | none => Optional.Link.method op args
          | some slot => .optionalCall slot op args
        return ← value locals (link :: tail) receiver
      _root_.guard optional.isNone
      let .var root := receiver.ungroup | none
      _root_.guard (!locals.contains root)
      return ← Optional.compile (.prim (← method root field) args) tail
    | _ => none

  -- Collect each unparenthesized suffix in source order, then lower
  -- the entire chain at once. Keys and argument expressions are
  -- independent chains. Ordinary local lookup and single evaluation
  -- of the base are preserved by the generated lexical binding.
  private def value (locals : List Ident) (tail : List Optional.Link) : Scalar.Expr → Option Expr
    | .var n => do
      let base ← if locals.contains n then some (.var n) else (constant n).map Expr.lit
      return ← Optional.compile base tail
    | .bool b => Optional.compile (.lit (.bool b)) tail
    | .big k => Optional.compile (.lit (.big k)) tail
    | .num k | .natural k _ => Optional.compile (.lit (.num (.ord k))) tail
    | .str s => Optional.compile (.lit (.str s)) tail
    | .grouped e => do return ← Optional.compile (← value locals [] e) tail
    | .comma l r => do
      return ← Optional.compile (.prim .sequence [← value locals [] l, ← value locals [] r]) tail
    | .voided e => do
      return ← Optional.compile (.prim .sequence [← value locals [] e, .lit .undef]) tail
    | .numericValue e => do return ← Optional.compile (.una .numeric (← value locals [] e)) tail
    | .numericUpdate up e => do return ← Optional.compile (.una (if up then .inc else .dec) (← value locals [] e)) tail
    | .pos e => do return ← Optional.compile (.una .pos (← value locals [] e)) tail
    | .neg e => do return ← Optional.compile (.una .neg (← value locals [] e)) tail
    | .bitNot e => do return ← Optional.compile (.una .bitNot (← value locals [] e)) tail
    | .not e => do return ← Optional.compile (.una .not (← value locals [] e)) tail
    | .typeOf e => do return ← Optional.compile (.una .typeOf (← value locals [] e)) tail
    | .typeIs yes s e => do
      let op : Scalar.Binary := if yes then .eq else .ne
      return ← Optional.compile (.bin op (.una .typeOf (← value locals [] e)) (.lit (.str s))) tail
    | .binary op l r => do
      _root_.guard (!mixes op l && !mixes op r)
      return ← Optional.compile (.bin op (← value locals [] l) (← value locals [] r)) tail
    | .branch c t e => do
      return ← Optional.compile
        (.cond (← value locals [] c) (← value locals [] t) (← value locals [] e)) tail
    | .field receiver field => do
      if Optional.marker field then return ← value locals (.short field :: tail) receiver
      _root_.guard (field == letters "length")
      value locals (.length :: tail) receiver
    | .access receiver key => do
      if let .str _ := key.ungroup then none else
        value locals (.index (← value locals [] key) :: tail) receiver
    | .call target args => do call locals tail none (← arguments locals args) target
    | _ => none

  private def arguments (locals : List Ident) : Scalar.Expr → Option (List Expr)
    | .argsNil => some []
    | .argsCons x xs => do some ((← value locals [] x) :: (← arguments locals xs))
    | _ => none
end

-- Each path ends in a return. A marker from the shared block parser
-- may be erased only at that boundary, never inside an expression.
-- Freshness excludes a call to a shadowed name in the temporal dead zone.
private def statement (visible locals : List Ident) : Scalar.Expr → Option Expr
  | .returned _ e => value locals [] e
  | .comma first rest => do
    some (.prim .sequence [← value locals [] first, ← statement visible locals rest])
  | .branch c t e => do
    some (.cond (← value locals [] c) (← statement visible locals t) (← statement visible locals e))
  | .bind true n rhs rest => do
    -- Scalar.block checked that n is a let. Evaluate the RHS in the
    -- previous environment, then replace only n for the rest of this path.
    guard (binding n && locals.contains n)
    some (.bind n (← value locals [] rhs) (← statement visible locals rest))
  | .bind false n init rest => do
    guard (binding n && !visible.contains n && !locals.contains n)
    some (.bind n (← value locals [] init) (← statement visible (n :: locals) rest))
  | _ => none

private def readBody (visible : List Ident) (fuel : Nat) (d : JavaScript.Definition) : Option Expr := do
  let b := d.binding
  match ← Sequences.body fuel d.body with
    | [.group 123 items] => do
      -- This fixed marker records where the block parser saw return.
      -- No JS value is ever interpreted using the marker's type.
      statement visible b.parameters (← Scalar.block [] .bool fuel items)
    | items => do
      let (e, []) ← Scalar.parse fuel 1 items | none
      value b.parameters [] e

def procedure (file : Ident) (imports : Imports) (visible : List Ident)
    (fuel : Nat) (d : JavaScript.Definition) : Option Proc := do
  let b := d.binding
  guard (b.parameters.all binding && decide b.parameters.Nodup)
  let body ← readBody visible fuel d
  some ⟨file, imports, b.exported, b.name, b.parameters, body⟩

def file (name : Ident) (imports : Imports) (js : List Nat) : Option Program := do
  let defs ← JavaScript.definitions js
  let visible := imports.map Prod.fst ++ defs.map (·.binding.name)
  guard (!defs.isEmpty && visible.all binding && decide visible.Nodup)
  defs.mapM (procedure name imports visible js.length)

def imports (m : Project.Module) : Imports :=
  (m.imports.getD []).flatMap fun i => i.names.map fun n => (n, i.file)

def unit (m : Project.Module) : Option Program := file m.name (imports m) m.body

end Reader

-- Check all possible sites, including both arms of a conditional and
-- every argument, whether or not a particular evaluation reaches them.
mutual
  def sites : Expr → List (Ident × Nat)
    | .lit _ | .var _ => []
    | .una _ e => sites e
    | .bin _ l r | .bind _ l r => sites l ++ sites r
    | .cond c t e => sites c ++ sites t ++ sites e
    | .call n xs => (n, xs.length) :: argumentSites xs
    | .prim _ xs => argumentSites xs

  def argumentSites : List Expr → List (Ident × Nat)
    | [] => []
    | x :: xs => sites x ++ argumentSites xs
end

def Closed (p : Program) : Prop :=
  (p.map fun f => (f.file, f.name)).Nodup ∧
    ∀ f ∈ p, ∀ s ∈ sites f.body,
      (resolve p f.file f.imports s.1).map (·.params.length) = some s.2

instance (p : Program) : Decidable (Closed p) := by unfold Closed; infer_instance

-- Each imported binding is checked against the exporting file, even
-- when the binding never occurs in a body. The final module is the root.
def Linked (ms : List Project.Module) (p : Program) : Prop :=
  ms ≠ [] ∧ (ms.map Project.Module.name).Nodup ∧
  (∀ m ∈ ms, m.Prelude) ∧
  (∀ m ∈ ms, ∀ i ∈ m.imports.getD [], ∃ d ∈ ms,
    d.name = i.file ∧ Project.rank ms d < Project.rank ms m ∧
    ∀ n ∈ i.names, (findProc p d.name n).map Proc.exported = some true) ∧
  (∀ d ∈ ms, (ms.map Project.Module.name).getLast? = some d.name ∨ ∃ m ∈ ms, Project.Imports m d)

instance (ms : List Project.Module) (p : Program) : Decidable (Linked ms p) := by
  unfold Linked
  infer_instance

def read (js : List Nat) : Option Program := do
  let p ← Reader.file [] [] js
  if Closed p then some p else none

def readProject (ms : List Project.Module) : Option Program := do
  let p := (← ms.mapM Reader.unit).flatten
  if Closed p ∧ Linked ms p then some p else none

variable {js : List Nat} {ms : List Project.Module} {p : Program} {f g : Proc}
  {name file : Ident} {imps : Imports}

private theorem read_ok (h : read js = some p) : Reader.file [] [] js = some p ∧ Closed p := by
  obtain ⟨q, found, result⟩ := Option.bind_eq_some_iff.mp h
  split at result
  · cases result
    exact ⟨found, by assumption⟩
  · cases result

theorem read_closed (h : read js = some p) : Closed p := (read_ok h).2

private theorem project_ok (h : readProject ms = some p) :
    (∃ parts, ms.mapM Reader.unit = some parts ∧ p = parts.flatten) ∧ Closed p ∧ Linked ms p := by
  obtain ⟨parts, found, result⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at result
  split at result
  · cases result
    exact ⟨⟨parts, found, rfl⟩, by assumption⟩
  · cases result

theorem readProject_closed (h : readProject ms = some p) : Closed p := (project_ok h).2.1
theorem readProject_linked (h : readProject ms = some p) : Linked ms p := (project_ok h).2.2

theorem findProc_some (h : findProc p file name = some g) :
    g ∈ p ∧ g.file = file ∧ g.name = name := by
  unfold findProc at h
  have result := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at result
  exact ⟨List.mem_of_find?_eq_some h, result⟩

theorem resolve_some (h : resolve p file imps name = some g) :
    g ∈ p ∧ g.name = name ∧
      (g.file = file ∨ imps.lookup name = some g.file ∧ g.exported = true) := by
  unfold resolve at h
  cases key : imps.lookup name with
  | none =>
    rw [key] at h
    obtain ⟨mem, localFile, same⟩ := findProc_some h
    exact ⟨mem, same, Or.inl localFile⟩
  | some origin =>
    rw [key] at h
    obtain ⟨target, found, result⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨mem, localFile, same⟩ := findProc_some found
    cases showEq : target.exported <;> simp [guard, showEq] at result
    · cases result
    subst g
    exact ⟨mem, same, Or.inr ⟨congrArg some localFile.symm, showEq⟩⟩

theorem Closed.call (h : Closed p) (member : f ∈ p) {arity : Nat}
    (site : (name, arity) ∈ sites f.body) :
    ∃ g ∈ p, resolve p f.file f.imports name = some g ∧ g.params.length = arity ∧
      g.name = name ∧
      (g.file = f.file ∨ f.imports.lookup name = some g.file ∧ g.exported = true) := by
  obtain ⟨g, found, length⟩ := Option.map_eq_some_iff.mp (h.2 f member _ site)
  obtain ⟨mem, same, visible⟩ := resolve_some found
  exact ⟨_, mem, found, length, same, visible⟩

theorem Closed.unique (h : Closed p) (hf : f ∈ p) (hg : g ∈ p)
    (fileEq : f.file = g.file) (nameEq : f.name = g.name) : f = g := by
  have distinct := h.1
  clear h
  induction p with
  | nil => cases hf
  | cons a p ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp hf with rfl | left <;> rcases List.mem_cons.mp hg with rfl | right
    · rfl
    · exact (distinct.1 (List.mem_map.mpr ⟨_, right, Prod.ext fileEq.symm nameEq.symm⟩)).elim
    · exact (distinct.1 (List.mem_map.mpr ⟨_, left, Prod.ext fileEq nameEq⟩)).elim
    · exact ih left right distinct.2

-- The order of output definitions is preserved exactly, including
-- private helpers and the bodies used as postconditions by a client.
def Proc.identity (f : Proc) := (f.file, f.imports, f.exported, f.name, f.params)

def identities (file : Ident) (imports : Imports) (js : List Nat) :=
  ((JavaScript.definitions js).getD []).map fun d =>
    (file, imports, d.binding.exported, d.binding.name, d.binding.parameters)

private theorem fields {α β σ : Type} {xs : List α} {ys : List β} {decode : α → Option β}
    (project : β → σ) (expect : α → σ)
    (step : ∀ x y, decode x = some y → project y = expect x)
    (done : xs.mapM decode = some ys) : ys.map project = xs.map expect := by
  induction xs generalizing ys with
  | nil => simp at done; simp [done]
  | cons x xs ih =>
    rw [List.mapM_cons] at done
    obtain ⟨y, hit, result⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨tail, rest, result⟩ := Option.bind_eq_some_iff.mp result
    cases result
    simp only [List.map_cons, step _ _ hit, ih rest]

theorem Reader.file_identities (h : Reader.file file imps js = some p) :
    p.map Proc.identity = identities file imps js := by
  unfold Reader.file at h
  obtain ⟨ds, found, result⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, decode⟩ := Option.bind_eq_some_iff.mp result
  simp only [identities, found, Option.getD_some]
  refine fields _ _ ?_ decode
  intro x y hit
  unfold Reader.procedure at hit
  obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp result
  cases result
  rfl

theorem read_identities (h : read js = some p) :
    p.map Proc.identity = identities [] [] js :=
  Reader.file_identities (read_ok h).1

theorem readProject_identities (h : readProject ms = some p) :
    p.map Proc.identity = ms.flatMap fun m => identities m.name (Reader.imports m) m.body := by
  obtain ⟨parts, readParts, rfl⟩ := (project_ok h).1
  rw [List.map_flatten, List.flatMap_def]
  exact congrArg List.flatten (fields _ _ (fun _ _ hit => Reader.file_identities hit) readParts)

theorem Linked.decreases (h : Linked ms p) {m d : Project.Module}
    (edge : Project.Edge ms m d) : Project.rank ms d < Project.rank ms m := by
  obtain ⟨hm, _, i, hi, path⟩ := edge
  obtain ⟨target, _, key, earlier, _⟩ := h.2.2.2.1 m hm _ hi
  unfold Project.rank at earlier
  rwa [key, path] at earlier

theorem Linked.acyclic (h : Linked ms p) (m : Project.Module) :
    ¬ Relation.TransGen (Project.Edge ms) m m := by
  have strict {a b} (path : Relation.TransGen (Project.Edge ms) a b) :
      Project.rank ms b < Project.rank ms a := by
    induction path with
    | single first => exact h.decreases first
    | tail _ last ih => exact Nat.lt_trans (h.decreases last) ih
  intro cycle
  exact (Nat.lt_irrefl _) (strict cycle)

theorem Linked.reachable (h : Linked ms p) {m : Project.Module} {entry : Ident}
    (root : (ms.map Project.Module.name).getLast? = some entry) (hm : m ∈ ms) :
    Project.Reachable ms entry m := by
  induction m using (InvImage.wf (fun m => ms.length - Project.rank ms m) Nat.lt_wfRel.wf).induction with
  | h m ih =>
    rcases h.2.2.2.2 m hm with key | ⟨caller, member, imported⟩
    · exact .root hm (Option.some.inj (key.symm.trans root))
    have edge : Project.Edge ms caller m := ⟨member, hm, imported⟩
    have prior := h.decreases edge
    have bound : Project.rank ms m < ms.length := by
      simpa only [Project.rank, List.length_map] using List.idxOf_lt_length_iff.mpr
        (List.mem_map_of_mem (f := Project.Module.name) hm)
    refine .step (ih caller ?_ member) edge
    change ms.length - Project.rank ms caller < ms.length - Project.rank ms m
    omega

end ECMA
