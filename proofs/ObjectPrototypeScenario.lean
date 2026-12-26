import ObjectMembership

/- Complete finite observations of ordinary prototype changes. The
   current parent and candidate can each have an arbitrary finite
   chain. The descriptors on those chains may include getters. -/
namespace ECMA.Objects.Prototypes.Spec

structure Site where
  cls : ClassRefs
  methodRef : Ref

def acceptsKey : Key := .str [97,99,99,101,112,116,115] -- accepts

def Site.method (m : Site) : Descriptor := ⟨.data (.ref m.methodRef) true, false, true⟩

def Site.install (m : Site) (realm : ClassRealm) (s : Heap) : Heap :=
  let t := linkClass s realm m.cls .base
  put t m.cls.ctor ((t m.cls.ctor).define acceptsKey m.method)

-- The class has the default @@hasInstance. Installation links both
-- prototype chains and defines a non-enumerable public static method.
def Linked (s : Heap) (m : Site) : Prop :=
  (s m.cls.ctor).own prototypeKey =
    some ⟨.data (.ref m.cls.prototype) false, false, false⟩ ∧
  (s m.cls.ctor).own acceptsKey = some m.method

theorem Site.installed (m : Site) (realm : ClassRealm) (s : Heap) :
    Linked (m.install realm s) m := by
  have different : prototypeKey ≠ acceptsKey := by decide
  simp [Linked, Site.install, Obj.own_other _ different, linkClass]
  rfl

inductive Position where
  | same | separate | cycle
  deriving DecidableEq, Repr

structure Profile where
  position : Position
  extensible : Bool
  own : Bool
  inherited : Bool
  branded : Bool
  deriving DecidableEq, Repr

def Profile.moves (d : Profile) := d.position == .separate && d.extensible

def Profile.success (d : Profile) := d.position == .same || d.moves

def Profile.selected (d : Profile) (s : Heap) (x : Ref) (p : Option Ref) :=
  if d.moves then p else (s x).proto

def Profile.target (d : Profile) (s : Heap) (x : Ref) (p : Option Ref) :=
  if d.moves then reparent s x p else s

def Profile.log (d : Profile) (x : Ref) (p : Option Ref) : List Event :=
  if d.moves then [.prototype x p] else []

def Position.means (s : Heap) (x : Ref) (p : Option Ref) : Position → Prop
  | .same => (s x).proto = p
  | .separate => (s x).proto ≠ p ∧ ¬Reach s x p
  | .cycle => (s x).proto ≠ p ∧ Reach s x p

def Fits (s : Heap) (p : Option Ref) (fuel : Nat) := ∃ n, Depth s p n ∧ n ≤ fuel

structure Admitted (s : Heap) (m : Site) (x : Ref) (p : Option Ref) (fuel : Nat) : Prop where
  linked : Linked s m
  ordinary : x ≠ m.cls.ctor
  previous : Fits s (s x).proto fuel
  candidate : Fits s p fuel

-- All facts are measured on the input heap. In particular, inherited
-- and branded refer to the selected parent chain before mutation.
structure Describes (s : Heap) (m : Site) (x : Ref) (p : Option Ref) (fuel : Nat)
    (d : Profile) : Prop where
  position : d.position.means s x p
  extensible : (s x).extensible = d.extensible
  own : ((s x).own key).isSome = d.own
  inherited : hasAlong s key fuel (d.selected s x p) = some d.inherited
  branded : inherits s m.cls.prototype fuel (d.selected s x p) = some d.branded

variable {s t : Heap} {m : Site} {x : Ref} {p : Option Ref} {fuel : Nat} {d : Profile}

theorem Admitted.described (ok : Admitted s m x p fuel) :
    ∃ d, Describes s m x p fuel d := by
  have classified : ∃ pos : Position, pos.means s x p := by
    by_cases eq : (s x).proto = p
    · exact ⟨.same, eq⟩
    by_cases hit : Reach s x p
    · exact ⟨.cycle, eq, hit⟩
    · exact ⟨.separate, eq, hit⟩
  obtain ⟨pos, position⟩ := classified
  let init : Profile := ⟨pos, (s x).extensible, ((s x).own key).isSome, false, false⟩
  have fits : Fits s (init.selected s x p) fuel := by
    unfold Profile.selected
    split
    · exact ok.candidate
    · exact ok.previous
  obtain ⟨n, path, enough⟩ := fits
  obtain ⟨inherited, got⟩ := path.has enough key
  obtain ⟨branded, brand⟩ := path.inherits enough m.cls.prototype
  exact ⟨{ init with inherited, branded }, position, rfl, rfl, got, brand⟩

theorem Describes.conditions (facts : Describes s m x p fuel d) :
    (d.inherited = true ↔ HasAlong s key (d.selected s x p)) ∧
    (d.branded = true ↔ Reach s m.cls.prototype (d.selected s x p)) :=
  ⟨hasAlong_iff facts.inherited, inherits_iff facts.branded⟩

theorem Describes.change (facts : Describes s m x p fuel d) :
    Change s x p (d.target s x p) d.success (d.log x p) := by
  obtain ⟨pos, ext, _, _, _⟩ := facts
  obtain ⟨kind, openObj, own, inherited, branded⟩ := d
  cases kind with
  | same => exact .same pos
  | separate =>
    cases openObj
    · exact .locked pos.1 ext
    · exact .moved pos.1 ext pos.2
  | cycle =>
    cases openObj
    · exact .locked pos.1 ext
    · exact .cycle pos.1 ext pos.2

theorem Describes.repeated (facts : Describes s m x p fuel d) (ok : Admitted s m x p fuel) :
    ordinarySetPrototypeOf fuel x p (d.target s x p) =
      some ⟨d.target s x p, .ok d.success, []⟩ := by
  suffices ∀ {t success events}, Change s x p t success events →
      ordinarySetPrototypeOf fuel x p t = some ⟨t, .ok success, []⟩ from this facts.change
  intro t success events change
  obtain ⟨_, path, enough⟩ := ok.candidate
  cases change with
  | same eq => exact same_parent eq
  | locked ne closed => exact locked_parent ne closed
  | cycle ne openObj cycle => exact (Change.cycle ne openObj cycle).run path enough
  | moved => exact same_parent parent_here

theorem Admitted.linked_target (d : Profile) (ok : Admitted s m x p fuel) :
    Linked (d.target s x p) m := by
  have other : m.cls.ctor ≠ x := Ne.symm ok.ordinary
  have frame : d.target s x p m.cls.ctor = s m.cls.ctor := by
    unfold Profile.target
    split
    · exact parent_other other
    · rfl
  unfold Linked
  rw [frame]
  exact ok.linked

theorem Describes.probes (facts : Describes s m x p fuel d) :
    let t := d.target s x p
    hasAlong t key (fuel + 1) (some x) = some (d.own || d.inherited) ∧
    inherits t m.cls.prototype fuel (t x).proto = some d.branded := by
  have own : ((d.target s x p x).own key).isSome = d.own := by
    unfold Profile.target
    split
    · simpa [reparent, Obj.own] using facts.own
    · exact facts.own
  have moved : d.moves → ¬ Reach s x p := by
    intro yes
    obtain ⟨kind, _⟩ := (Bool.and_eq_true ..).mp yes
    have sep : d.position = .separate := by simpa using kind
    have pos := facts.position
    rw [sep] at pos
    exact pos.2
  have inherited := facts.inherited
  have branded := facts.branded
  dsimp only
  rw [hasAlong, own]
  unfold Profile.selected at inherited branded
  unfold Profile.target
  by_cases yes : d.moves
  · rw [ite_eq_left yes] at inherited branded ⊢
    rw [parent_here, hasAlong_reparent (moved yes), inherits_reparent (moved yes)]
    cases h : d.own <;> simp [inherited, branded]
  · rw [ite_eq_right yes] at inherited branded ⊢
    cases h : d.own <;> simp [inherited, branded]

-- All 48 profiles have ordinary witnesses. Allocation 0 is the item,
-- 1 its old parent, 2 a distinct candidate. A cycle uses 0 itself.
-- The value properties are accessors, so a mistaken read would matter.
namespace Witness

def site : Site := ⟨⟨4, 3⟩, 5⟩

def parent : Position → Option Ref
  | .same => some 1
  | .separate => some 2
  | .cycle => some 0

private def props (yes : Bool) : List (Key × Descriptor) :=
  if yes then [(key, ⟨.accessor (some 8) none, false, true⟩)] else []

private def initial (d : Profile) : Heap
  | 0 => {proto := some 1, extensible := d.extensible, props := props d.own}
  | 1 | 2 => {proto := if d.branded then some 3 else none, props := props d.inherited}
  | _ => {}

def heap (d : Profile) := site.install ⟨6,7⟩ (initial d)

private theorem old (d : Profile) : ∃ n, Depth (heap d) (some 1) n ∧ n ≤ 3 := by
  obtain ⟨p, e, o, i, b⟩ := d
  cases b
  · exact ⟨1, .next .root, by decide⟩
  · exact ⟨3, .next (.next (.next .root)), by decide⟩

theorem admitted (d : Profile) : Admitted (heap d) site 0 (parent d.position) 4 := by
  obtain ⟨n, chain, bound⟩ := old d
  refine ⟨Site.installed .., by decide, ⟨n, chain, Nat.le.step bound⟩, ?_⟩
  cases d.position with
  | same => exact ⟨n, chain, Nat.le.step bound⟩
  | cycle => exact ⟨n+1, .next chain, Nat.succ_le_succ bound⟩
  | separate =>
    obtain ⟨p, e, o, i, b⟩ := d
    cases b
    · exact ⟨1, .next .root, by decide⟩
    · exact ⟨3, .next (.next (.next .root)), by decide⟩

private theorem selected (d : Profile) :
    d.selected (heap d) 0 (parent d.position) = some 1 ∨
    d.selected (heap d) 0 (parent d.position) = some 2 := by
  obtain ⟨p, e, o, i, b⟩ := d
  cases p <;> cases e <;> first | exact .inl rfl | exact .inr rfl

theorem describes (d : Profile) : Describes (heap d) site 0 (parent d.position) 4 d := by
  constructor
  · cases d.position with
    | same => rfl
    | separate =>
      refine ⟨by change some 1 ≠ some (2 : Ref); decide, safe_clear (n := 3) ?_⟩
      obtain ⟨p, e, o, i, b⟩ := d
      cases b <;> rfl
    | cycle => exact ⟨by change some 1 ≠ some (0 : Ref); decide, .here⟩
  · rfl
  · obtain ⟨p, e, o, i, b⟩ := d
    cases o <;> rfl
  · rcases selected d with eq | eq <;> rw [eq] <;>
      obtain ⟨p, e, o, i, b⟩ := d <;> cases i <;> cases b <;> rfl
  · rcases selected d with eq | eq <;> rw [eq] <;>
      obtain ⟨p, e, o, i, b⟩ := d <;> cases b <;> rfl

end Witness

end ECMA.Objects.Prototypes.Spec
