import NamespaceProgram
import GuardSource

/- Closed two-file projects. The only available sibling for ./types.js
   is types.d.ts. There are no package exports, competing implementations,
   path mappings or runtime imports. We retain the resolution-mode from
   every import type, and check all namespace segments and the final type.
   Primitive unions and intersections are interpreted as sets of tags. -/
namespace ECMA.ImportTypes
open Source

abbrev Path := List Ident

structure Member where
  path : Path
  kind : Option Primitive.Ty
  deriving DecidableEq

abbrev Exports := List Member

inductive Mode where
  | inferred | esm | cjs
  deriving DecidableEq, Repr

structure Request where
  specifier : Ident
  mode : Mode
  qualified : Path
  deriving DecidableEq, Repr

def sibling := letters "types.d.ts"

def Request.resolve (r : Request) :=
  if r.specifier = letters "./types.js" then some sibling else none

-- For the closed sibling the two modes share a single destination.
-- Outside this snapshot their package lookup rules need not agree.
theorem Request.changeMode (r : Request) (m : Mode) :
    {r with mode := m}.resolve = r.resolve := rfl

def parents (scope : Path) : Path → List Path
  | [] | [_] => []
  | x :: y :: rest =>
    let child := scope ++ [x]
    child :: parents child (y :: rest)

def Request.visible (r : Request) (table : Exports) :=
  r.resolve == some sibling && !r.qualified.isEmpty &&
    (parents [] r.qualified).all (fun p => table.contains ⟨p, none⟩)

def Request.Visible (r : Request) (table : Exports) :=
  r.specifier = letters "./types.js" ∧ r.qualified ≠ [] ∧
    ∀ p ∈ parents [] r.qualified, (⟨p, none⟩ : Member) ∈ table

theorem Request.visible_iff (r : Request) (table : Exports) :
    r.visible table = true ↔ r.Visible table := by
  simp [visible, Visible, resolve, List.all_eq_true, and_assoc]

def Request.provides (r : Request) (table : Exports) (test : Primitive.Ty → Bool) :=
  r.visible table && table.any fun m => m.path == r.qualified && m.kind.any test

def Request.Binds (r : Request) (table : Exports) (ty : Primitive.Ty) :=
  r.Visible table ∧ (⟨r.qualified, some ty⟩ : Member) ∈ table

theorem Request.provides_iff (r : Request) (table : Exports) (test : Primitive.Ty → Bool) :
    r.provides table test = true ↔ ∃ ty, r.Binds table ty ∧ test ty = true := by
  simp only [provides, Bool.and_eq_true, visible_iff, List.any_eq_true, beq_iff_eq,
    Option.any_eq_true]
  constructor
  · rintro ⟨ok, ⟨m, kind⟩, mem, eq, ty, found, good⟩
    simp only at eq found
    subst m kind
    exact ⟨ty, ⟨ok, mem⟩, good⟩
  · rintro ⟨ty, ⟨ok, mem⟩, good⟩
    exact ⟨ok, ⟨r.qualified, some ty⟩, mem, rfl, ty, rfl, good⟩

private theorem unique_path {table : Exports} {x y : Member}
    (distinct : (table.map Member.path).Nodup) (left : x ∈ table) (right : y ∈ table)
    (same : x.path = y.path) : x = y := by
  induction table with
  | nil => contradiction
  | cons z tail ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp left with rfl | l <;>
      rcases List.mem_cons.mp right with rfl | r
    · rfl
    · exact False.elim (fresh (List.mem_map.mpr ⟨_, r, same.symm⟩))
    · exact False.elim (fresh (List.mem_map.mpr ⟨_, l, same⟩))
    · exact ih rest l r

theorem Request.Binds.unique {r : Request} {table : Exports} {a b : Primitive.Ty}
    (distinct : (table.map Member.path).Nodup) (left : r.Binds table a) (right : r.Binds table b) :
    a = b := by
  have eq := unique_path distinct left.2 right.2 (show
      (Member.mk r.qualified (some a)).path = (Member.mk r.qualified (some b)).path from rfl)
  exact Option.some.inj (congrArg Member.kind eq)

def sameDomain (tag : Primitive.Atom) (ty : Primitive.Ty) :=
  Primitive.assign ty (.atom tag) && Primitive.assign (.atom tag) ty

def Exact (tag : Primitive.Atom) (ty : Primitive.Ty) :=
  ∀ v, Primitive.accepts ty v ↔ v = tag

theorem sameDomain_iff (tag : Primitive.Atom) (ty : Primitive.Ty) :
    sameDomain tag ty = true ↔ Exact tag ty := by
  rw [sameDomain, Bool.and_eq_true, Primitive.assign_spec, Primitive.assign_spec]
  exact ⟨fun h v => ⟨h.1 v, h.2 v⟩, fun h => ⟨fun v => (h v).mp, fun v => (h v).mpr⟩⟩

theorem Exact.admits {tag : Primitive.Atom} {ty : Primitive.Ty} (exactly : Exact tag ty)
    (v : Primitive.Value) : Primitive.accepts ty v.tag ↔ v.tag = tag := exactly v.tag

structure Alias where
  name : Ident
  request : Request
  deriving DecidableEq, Repr

inductive Annotation where
  | primitive (ty : Primitive.Ty)
  | direct (request : Request)
  | localName (key : Ident)
  deriving DecidableEq

def Annotation.external : Annotation → Bool
  | .primitive _ => false
  | _ => true

def Annotation.check (table : Exports) (aliases : List Alias) (tag : Primitive.Atom) :
    Annotation → Bool
  | .primitive ty => sameDomain tag ty
  | .direct r => r.provides table (sameDomain tag)
  | .localName key => aliases.any fun a =>
    a.name == key && a.request.provides table (sameDomain tag)

def Annotation.Denotes (table : Exports) (aliases : List Alias) (tag : Primitive.Atom) :
    Annotation → Prop
  | .primitive ty => Exact tag ty
  | .direct r => ∃ ty, r.Binds table ty ∧ Exact tag ty
  | .localName key => ∃ a ∈ aliases, a.name = key ∧
    ∃ ty, a.request.Binds table ty ∧ Exact tag ty

theorem Annotation.check_iff (a : Annotation) (table : Exports) (aliases : List Alias)
    (tag : Primitive.Atom) :
    a.check table aliases tag = true ↔ a.Denotes table aliases tag := by
  cases a <;> simp [check, Denotes, sameDomain_iff, Request.provides_iff, List.any_eq_true]

structure Parameter where
  name : Ident
  annotation : Annotation
  deriving DecidableEq

structure Definition where
  name : Ident
  exported : Bool
  params : List Parameter
  result : Annotation
  body : Namespaces.Expr
  deriving DecidableEq

def Definition.spec (d : Definition) := Effect.ensures.isSuffixOf d.name

def Definition.fn (d : Definition) : Namespaces.Function :=
  let vars := d.params.map Parameter.name
  if d.spec then ⟨vars.dropLast, vars.getLast?, d.body⟩ else ⟨vars, none, d.body⟩

def Definition.entry (d : Definition) : Namespaces.Entry :=
  ⟨[], d.name, d.exported, some d.fn, false, []⟩

def Definition.external (d : Definition) :=
  d.result.external || d.params.any fun arg => arg.annotation.external

def Definition.output (d : Definition) : Primitive.Atom := if d.spec then .bool else .big

def Definition.check (m : Exports) (a : List Alias) (d : Definition) :=
  (d.params.all fun arg => arg.annotation.check m a .big) &&
  d.result.check m a d.output && (!d.spec || !d.params.isEmpty)

def Definition.Typed (m : Exports) (a : List Alias) (d : Definition) :=
  (∀ arg ∈ d.params, arg.annotation.Denotes m a .big) ∧
    d.result.Denotes m a d.output ∧ (d.spec = true → d.params ≠ [])

theorem Definition.check_iff (m : Exports) (a : List Alias) (d : Definition) :
    d.check m a = true ↔ d.Typed m a := by
  cases test : d.spec <;> simp [check, Typed, test, List.all_eq_true,
    Annotation.check_iff, and_assoc]

structure SourceFile where
  aliases : List Alias
  functions : List Definition
  deriving DecidableEq

def SourceFile.table (f : SourceFile) := f.functions.map Definition.entry

def SourceFile.check (m : Exports) (f : SourceFile) :=
  decide (m.map Member.path).Nodup && decide (f.aliases.map Alias.name).Nodup &&
    (f.aliases.all fun a => a.request.provides m (fun _ => true)) &&
    f.functions.any Definition.external && f.functions.all (Definition.check m f.aliases)

structure Linked (m : Exports) (f : SourceFile) : Prop where
  distinct : (m.map Member.path).Nodup
  fresh : (f.aliases.map Alias.name).Nodup
  aliases : ∀ a ∈ f.aliases, ∃ ty, a.request.Binds m ty
  used : ∃ d ∈ f.functions, d.external = true
  typed : ∀ d ∈ f.functions, d.Typed m f.aliases

theorem SourceFile.check_iff (m : Exports) (f : SourceFile) :
    f.check m = true ↔ Linked m f := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Request.provides_iff,
    and_true, List.any_eq_true, Definition.check_iff]
  constructor
  · rintro ⟨⟨⟨⟨distinct, fresh⟩, aliases⟩, used⟩, typed⟩
    exact ⟨distinct, fresh, aliases, used, typed⟩
  · intro h
    exact ⟨⟨⟨⟨h.distinct,h.fresh⟩,h.aliases⟩,h.used⟩,h.typed⟩

def Annotation.Mentions (as_ : List Alias) (r : Request) : Annotation → Prop
  | .primitive _ => False
  | .direct req => req = r
  | .localName key => (⟨key, r⟩ : Alias) ∈ as_

theorem Annotation.Denotes.origin {table : Exports} {as_ : List Alias} {tag : Primitive.Atom}
    {annotation : Annotation} (ok : annotation.Denotes table as_ tag)
    (external : annotation.external = true) :
    ∃ r ty, annotation.Mentions as_ r ∧ r.Binds table ty ∧ Exact tag ty := by
  cases annotation with
  | primitive => contradiction
  | direct req =>
    obtain ⟨ty, found, equal⟩ := ok
    exact ⟨req, ty, rfl, found, equal⟩
  | localName key =>
    obtain ⟨⟨name, r⟩, mem, eq, ty, found, equal⟩ := ok
    change name = key at eq
    subst name
    exact ⟨r, ty, mem, found, equal⟩

theorem Linked.imported {table : Exports} {f : SourceFile} (linked : Linked table f) :
    ∃ d ∈ f.functions, ∃ r ty, r.Binds table ty ∧
      ((d.result.Mentions f.aliases r ∧ Exact d.output ty) ∨
        ∃ p ∈ d.params, p.annotation.Mentions f.aliases r ∧ Exact .big ty) := by
  obtain ⟨d, mem, external⟩ := linked.used
  obtain ⟨args, result, _⟩ := linked.typed d mem
  rcases Bool.or_eq_true_iff.mp external with out | arg
  · obtain ⟨r, ty, mention, found, exactType⟩ := result.origin out
    exact ⟨d, mem, r, ty, found, .inl ⟨mention, exactType⟩⟩
  · obtain ⟨p, inside, used⟩ := List.any_eq_true.mp arg
    obtain ⟨r, ty, mention, found, exactType⟩ := (args p inside).origin used
    exact ⟨d, mem, r, ty, found, .inr ⟨p, inside, mention, exactType⟩⟩

end ECMA.ImportTypes
