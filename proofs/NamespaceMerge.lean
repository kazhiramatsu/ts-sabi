import NamespaceFunction

namespace ECMA.Namespaces
open Source

/- A namespace block has fresh lexical bindings even when an earlier
   block supplied its namespace object. Keep the initializer ancestry of
   every declaration until all bare names have been checked. Source and
   emitted code obtain their block numbers independently, in preorder. -/
def annotate (next : Nat) (active : List Nat) : Table → Table
  | [] => []
  | e :: es =>
    let owners := active.drop (active.length - e.scope.length)
    let inside := if e.fn.isNone then next :: owners else owners
    {e with blocks := owners} :: annotate (next+1) inside es

def classKey (x : Ident) : Bool :=
  Reader.spaceName x && !["prototype","caller","length","name","bind","call","apply"].any
    (fun key => x == letters key)

def staticSafe (seen : Table) (e : Entry) : Bool :=
  match e.scope with
  | [] => true
  | parent :: scope =>
    if e.exported && (lookup seen scope parent).any Entry.classSide then
      -- A static _ensures is a function like every other static method.
      classKey e.name || Effect.ensures.isSuffixOf e.name
    else true

def joins (old e : Entry) : Bool :=
  old.fn.isNone && e.fn.isNone && !e.classSide && e.exported == old.exported &&
    (e.exported || e.blocks == old.blocks)

def install (seen : Table) (e : Entry) : Option Table := do
  _root_.guard (staticSafe seen e)
  match lookup seen e.scope e.name with
  | none => return e :: seen
  | some old =>
    _root_.guard (joins old e)
    return seen

def merged (decls : Table) : Option Table :=
  (decls.foldlM install []).map List.reverse

def direct (decls : Table) (caller root : Entry) : Bool :=
  decls.any fun d => d.key == root.key && d.blocks.isSuffixOf caller.blocks &&
    !(d.classSide && d.fn.isSome)

-- In a later namespace block, tsc qualifies an exported reference from
-- an earlier one. In the JS pass the qualifier must already be present.
-- Require that the inserted object's lexical binding is visible and
-- that the very same member is reached.
def callPath (typed : Bool) (decls t : Table) (caller : Entry) (params : List Ident)
    (path : List Ident) : Option (List Ident) := do
  let x :: _ := path | none
  let root ← lexical t x caller.scope
  if direct decls caller root then return path
  _root_.guard (typed && root.exported && !(root.classSide && root.fn.isSome))
  let base :: _ := root.scope | none
  let obj ← lexical t base caller.scope
  _root_.guard (obj.key == root.scope && direct decls caller obj)
  let before ← target t caller.scope params path
  let after ← target t caller.scope params (base :: path)
  _root_.guard (decide (before = after))
  return base :: path

mutual
  def qualify (typed : Bool) (decls t : Table) (e : Entry) (params : List Ident) :
      Expr → Option Expr
    | .literal n => some (.literal n)
    | .variable x => some (.variable x)
    | .binary op a b => do
      return .binary op (← qualify typed decls t e params a)
        (← qualify typed decls t e params b)
    | .call path args => do
      return .call (← callPath typed decls t e params path)
        (← qualifyArgs typed decls t e params args)

  def qualifyArgs (typed : Bool) (decls t : Table) (e : Entry) (params : List Ident) :
      Arguments → Option Arguments
    | .nil => some .nil
    | .cons x xs => do
      return .cons (← qualify typed decls t e params x)
        (← qualifyArgs typed decls t e params xs)
end

def linkEntry (typed : Bool) (decls t : Table) (e : Entry) : Option Entry := do
  let some f := e.fn | return e
  if f.result.isNone then
    let spec ← lookup t e.scope (e.name ++ Effect.ensures)
    _root_.guard (spec.blocks == e.blocks && spec.classSide == e.classSide)
  let body ← qualify typed decls t e f.params f.body
  return {e with fn := some {f with body}}

def link (typed : Bool) (raw : Table) : Option Table := do
  let decls := annotate 1 [] raw
  let t ← merged decls
  t.mapM (linkEntry typed decls t)

theorem joins_iff (old e : Entry) :
    joins old e = true ↔ old.fn = none ∧ e.fn = none ∧ e.classSide = false ∧
      e.exported = old.exported ∧ (e.exported = true ∨ e.blocks = old.blocks) := by
  simp [joins,and_assoc]

theorem install_fresh {seen : Table} {e : Entry} (fresh : lookup seen e.scope e.name = none)
    (safe : staticSafe seen e = true) : install seen e = some (e :: seen) := by
  simp [install,fresh,safe,_root_.guard]

theorem install_reopen {seen : Table} {e old : Entry} (existing : lookup seen e.scope e.name = some old)
    (safe : staticSafe seen e = true) (same : joins old e = true) : install seen e = some seen := by
  simp [install,existing,safe,same,_root_.guard]

theorem install_conflict {seen : Table} {e old : Entry} (existing : lookup seen e.scope e.name = some old)
    (blocked : joins old e = false) : install seen e = none := by
  by_cases safe : staticSafe seen e = true <;> simp [install,existing,safe,blocked,_root_.guard,failure]

theorem direct_iff (decls : Table) (caller root : Entry) :
    direct decls caller root = true ↔ ∃ d ∈ decls, d.key = root.key ∧
      d.blocks.isSuffixOf caller.blocks = true ∧ (d.classSide = false ∨ d.fn = none) := by
  simp [direct,and_assoc]

theorem callPath_preserves {typed : Bool} {decls t : Table} {e : Entry}
    {params path normalized : List Ident}
    (ok : callPath typed decls t e params path = some normalized) :
    target t e.scope params normalized = target t e.scope params path := by
  cases path with
  | nil => contradiction
  | cons x xs =>
    simp [callPath,bind,Option.bind_eq_some_iff,_root_.guard,failure] at ok
    obtain ⟨root,_,ok⟩ := ok
    split at ok
    · rw [← Option.some.inj ok]
    · cases h : root.scope with
      | nil => simp [h] at ok
      | cons base _ =>
        simp [h,Option.bind_eq_some_iff] at ok
        grind

theorem javascript_direct {decls t : Table} {e : Entry}
    {params path normalized : List Ident}
    (ok : callPath false decls t e params path = some normalized) :
    path = normalized ∧ ∃ x xs root, path = x :: xs ∧ lexical t x e.scope = some root ∧
      direct decls e root = true := by
  cases path with
  | nil => contradiction
  | cons x xs =>
    simp [callPath,bind,Option.bind_eq_some_iff,_root_.guard,failure] at ok
    obtain ⟨root,found,visible,eq⟩ := ok
    exact ⟨eq,x,xs,root,rfl,found,visible⟩

/- Repeated namespace initializers do not add or remove any ordinary
   function, static method or postcondition. Signatures include the path,
   visibility, class membership and formal names, in source order. -/
abbrev Signature := Scope × Bool × Bool × List Ident × Option Ident

def signature (e : Entry) : Option Signature := e.fn.map fun f =>
  (e.key,e.exported,e.classSide,f.params,f.result)

def signatures (t : Table) := t.filterMap signature

theorem annotation_signatures (next : Nat) (active : List Nat) (raw : Table) :
    signatures (annotate next active raw) = signatures raw := by
  unfold signatures
  induction raw generalizing active next with
  | nil => rfl
  | cons e es ih =>
    rw [annotate,List.filterMap_cons,List.filterMap_cons,ih]
    rfl

theorem install_signatures {seen out : Table} {e : Entry} (ok : install seen e = some out) :
    signatures out.reverse = signatures seen.reverse ++ signatures [e] := by
  by_cases safe : staticSafe seen e = true
  · cases found : lookup seen e.scope e.name with
    | none =>
      rw [install_fresh found safe] at ok
      cases ok
      simp only [signatures,List.reverse_cons,List.filterMap_append]
    | some old =>
      by_cases same : joins old e = true
      · rw [install_reopen found safe same] at ok
        cases ok
        have empty := (joins_iff old e).mp same
        simp [signatures,signature,empty.2.1]
      · rw [install_conflict found (Bool.eq_false_iff.mpr same)] at ok
        contradiction
  · simp [install,safe,_root_.guard,failure] at ok

theorem fold_signatures {seen rows out : Table} (ok : rows.foldlM install seen = some out) :
    signatures out.reverse = signatures seen.reverse ++ signatures rows := by
  induction rows generalizing seen with
  | nil => simp at ok; simp [ok,signatures]
  | cons e es ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨next,moved,done⟩ := Option.bind_eq_some_iff.mp ok
    rw [ih done,install_signatures moved,List.append_assoc]
    have h : signatures [e] ++ signatures es = signatures (e :: es) :=
      (List.filterMap_append (f := signature) (l := [e]) (l' := es)).symm
    rw [h]

theorem merged_signatures {rows ready : Table} (ok : merged rows = some ready) :
    signatures ready = signatures rows := by
  obtain ⟨out,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact fold_signatures h

theorem linkEntry_signature {typed : Bool} {rows t : Table} {e out : Entry}
    (ok : linkEntry typed rows t e = some out) : signature out = signature e := by
  unfold linkEntry at ok
  cases h : e.fn with
  | none =>
    rw [h] at ok
    cases ok
    rfl
  | some f =>
    rw [h] at ok
    simp [bind] at ok
    split at ok
    · obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      simp [signature,h,Entry.key]
    · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      simp [signature,h,Entry.key]

theorem linkEntries_signatures {typed : Bool} {rows t entries ready : Table}
    (ok : entries.mapM (linkEntry typed rows t) = some ready) :
    signatures ready = signatures entries := by
  unfold signatures
  induction entries generalizing ready with
  | nil => simp at ok; simp [ok]
  | cons d ds ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨v,h,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨vs,done,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    rw [List.filterMap_cons,List.filterMap_cons,linkEntry_signature h,ih done]

theorem link_signatures {typed : Bool} {raw ready : Table}
    (ok : link typed raw = some ready) : signatures ready = signatures raw := by
  obtain ⟨_,collect,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [linkEntries_signatures ok,merged_signatures collect,annotation_signatures]

end ECMA.Namespaces
