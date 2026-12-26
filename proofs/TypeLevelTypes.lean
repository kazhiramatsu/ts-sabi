import SourceTemplate


namespace Source.TypeLevel

/- A type-only, strictNullChecks fragment. Empty unions are never;
   boolean is the union of both flags. An array stores its complete
   element union. A tuple stores a union at each fixed required slot.
   Mutable containers are assignable to their readonly counterparts.
   Record types contain nonempty sets of distinct named properties
   with scalar slots. No any, index
   signatures or contextual literal widening enters this algebra. -/
abbrev Name := List Nat
abbrev Text := List UInt16

inductive Atom where
  | unknown | string | number | bigint | symbol | null | undef
  | flag (v : Bool)
  | str (s : Text)
  | num (n : Int)
  | big (n : Int)
  deriving DecidableEq, Repr

def Atom.parent : Atom → Option Atom
  | .str _ => some .string
  | .num _ => some .number
  | .big _ => some .bigint
  | _ => none

def Atom.fits (a b : Atom) : Bool :=
  decide (a = b ∨ b = .unknown ∨ a.parent = some b)

theorem Atom.fits_refl (a : Atom) : a.fits a = true := by simp [fits]

theorem Atom.parent_terminal {a b : Atom} (h : a.parent = some b) : b.parent = none := by
  cases a <;> simp [parent] at h <;> subst b <;> rfl

theorem Atom.fits_trans {a b c : Atom} (ab : a.fits b = true) (bc : b.fits c = true) :
    a.fits c = true := by
  simp only [fits,decide_eq_true_eq] at ab bc ⊢
  rcases ab with rfl | rfl | parent
  · exact bc
  · rcases bc with rfl | rfl | bad
    · exact .inr (.inl rfl)
    · exact .inr (.inl rfl)
    · contradiction
  rcases bc with rfl | rfl | bad
  · exact .inr (.inr parent)
  · exact .inr (.inl rfl)
  · rw [parent_terminal parent] at bad
    contradiction

def covered {α : Type} (test : α → α → Bool) (src dst : List α) : Bool :=
  src.all fun x => dst.any (test x)

theorem covered_iff {α : Type} {test : α → α → Bool} {a b : List α} :
    covered test a b = true ↔ ∀ x ∈ a, ∃ y ∈ b, test x y = true := by
  simp [covered]

theorem covered_refl {α : Type} {test : α → α → Bool} (refl : ∀ x, test x x = true)
    (a : List α) : covered test a a = true :=
  covered_iff.mpr fun x mem => ⟨x,mem,refl x⟩

theorem covered_trans {α : Type} {test : α → α → Bool} {a b c : List α}
    (trans : ∀ {x y z}, test x y = true → test y z = true → test x z = true)
    (ab : covered test a b = true) (bc : covered test b c = true) :
    covered test a c = true := by
  apply covered_iff.mpr
  intro x mem
  obtain ⟨y,inside,fit⟩ := covered_iff.mp ab x mem
  obtain ⟨z,listed,fits⟩ := covered_iff.mp bc y inside
  exact ⟨z,listed,trans fit fits⟩

abbrev Slot := List Atom

def slotsFit : List Slot → List Slot → Bool
  | [],[] => true
  | a :: as,b :: bs => covered Atom.fits a b && slotsFit as bs
  | _,_ => false

theorem slots_refl (xs : List Slot) : slotsFit xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [slotsFit,covered_refl Atom.fits_refl,ih]

theorem slots_trans {xs ys zs : List Slot}
    (a : slotsFit xs ys = true) (b : slotsFit ys zs = true) : slotsFit xs zs = true := by
  induction xs generalizing ys zs with
  | nil => cases ys <;> cases zs <;> simp_all [slotsFit]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      cases zs with
      | nil => contradiction
      | cons z zs =>
        simp only [slotsFit,Bool.and_eq_true] at a b ⊢
        exact ⟨covered_trans Atom.fits_trans a.1 b.1,ih a.2 b.2⟩

def elementsFit (xs : List Slot) (s : Slot) := xs.all fun x => covered Atom.fits x s

theorem slots_elements {xs ys : List Slot} {s : Slot}
    (a : slotsFit xs ys = true) (b : elementsFit ys s = true) : elementsFit xs s = true := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [elementsFit,List.all_cons,slotsFit,Bool.and_eq_true] at a b ⊢
      exact ⟨covered_trans Atom.fits_trans a.1 b.1,ih a.2 b.2⟩

theorem elements_trans {xs : List Slot} {s t : Slot}
    (a : elementsFit xs s = true) (b : covered Atom.fits s t = true) :
    elementsFit xs t = true :=
  List.all_eq_true.mpr fun x mem => covered_trans Atom.fits_trans (List.all_eq_true.mp a x mem) b

def compatible (r s : Bool) : Bool := !r || s

theorem compatible_trans {a b c : Bool}
    (ab : compatible a b = true) (bc : compatible b c = true) : compatible a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [compatible]

structure Property where
  key : Text
  readonly : Bool
  optional : Bool
  values : Slot
  deriving DecidableEq, Repr

abbrev Fields := List Property

-- With strictNullChecks and exactOptionalPropertyTypes disabled,
-- reading an optional property includes undefined. Optionality itself
-- remains separate from an explicitly declared undefined alternative.
def Property.read (p : Property) : Slot :=
  if p.optional then p.values ++ [.undef] else p.values

theorem Property.read_iff {p : Property} {a : Atom} :
    a ∈ p.read ↔ a ∈ p.values ∨ (p.optional = true ∧ a = .undef) := by
  cases h : p.optional <;> simp [read,h]

-- A source must provide every required target property. Under strict
-- TypeScript's default object compatibility rule readonly restricts
-- writes via the alias, but does not change structural assignability.
def Property.accepts (target source : Property) : Bool :=
  target.key == source.key && compatible source.optional target.optional &&
    covered Atom.fits source.read target.read

theorem Property.accepts_refl (x : Property) : x.accepts x = true := by
  cases h : x.optional <;> simp [accepts,h,compatible,covered_refl Atom.fits_refl]

theorem Property.accepts_trans {a b c : Property}
    (ab : a.accepts b = true) (bc : b.accepts c = true) : a.accepts c = true := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq] at ab bc ⊢
  exact ⟨⟨ab.1.1.trans bc.1.1,compatible_trans bc.1.2 ab.1.2⟩,
    covered_trans Atom.fits_trans bc.2 ab.2⟩

def recordsFit (src dst : Fields) := covered Property.accepts dst src

theorem recordsFit_iff {src dst : Fields} :
    recordsFit src dst = true ↔ ∀ prop ∈ dst, ∃ actual ∈ src,
      (prop.key = actual.key ∧ compatible actual.optional prop.optional = true) ∧
      ∀ a ∈ actual.read, ∃ b ∈ prop.read, a.fits b = true := by
  simp [recordsFit,covered_iff,Property.accepts]

theorem recordsFit_extra {src dst extra : Fields} (ok : recordsFit src dst = true) :
    recordsFit (extra ++ src) dst = true := by
  apply recordsFit_iff.mpr
  intro prop mem
  obtain ⟨actual,inside,valid⟩ := recordsFit_iff.mp ok _ mem
  exact ⟨actual,List.mem_append_right _ inside,valid⟩

inductive Part where
  | scalar (a : Atom)
  | array (readonly : Bool) (elements : Slot)
  | tuple (readonly : Bool) (slots : List Slot)
  | record (fields : Fields)
  deriving DecidableEq, Repr

abbrev Ty := List Part

def Part.fits : Part → Part → Bool
  | .scalar a,.scalar b => a.fits b
  | _,.scalar b => decide (b = .unknown)
  | .record a,.record b => recordsFit a b
  | .array r a,.array s b => compatible r s && covered Atom.fits a b
  | .tuple r a,.array s b => compatible r s && elementsFit a b
  | .tuple r a,.tuple s b => compatible r s && slotsFit a b
  | _,_ => false

theorem Part.fits_refl (p : Part) : p.fits p = true := by
  cases p with
  | scalar a => exact a.fits_refl
  | record _ => exact covered_refl Property.accepts_refl _
  | array r _ => cases r <;> simp [fits,compatible,covered_refl Atom.fits_refl]
  | tuple r _ => cases r <;> simp [fits,compatible,slots_refl]

theorem Part.fits_top (p : Part) : p.fits (.scalar .unknown) = true := by
  cases p <;> simp [fits,Atom.fits]

theorem Part.fits_trans {a b c : Part} (ab : a.fits b = true) (bc : b.fits c = true) :
    a.fits c = true := by
  cases b with
  | scalar mid =>
    cases c with
    | array | tuple | record => contradiction
    | scalar last =>
      cases a with
      | scalar first => exact Atom.fits_trans ab bc
      | array | tuple | record =>
        simp [fits] at ab ⊢
        subst mid
        simpa [fits,Atom.fits,Atom.parent,eq_comm] using bc
  | array r elements =>
    cases c with
    | tuple | record => contradiction
    | scalar tag =>
      have top : tag = .unknown := of_decide_eq_true bc
      subst tag
      exact fits_top _
    | array s ys =>
      cases a with
      | scalar | record => contradiction
      | array =>
        simp only [fits,Bool.and_eq_true] at ab bc ⊢
        exact ⟨compatible_trans ab.1 bc.1,covered_trans Atom.fits_trans ab.2 bc.2⟩
      | tuple =>
        simp only [fits,Bool.and_eq_true] at ab bc ⊢
        exact ⟨compatible_trans ab.1 bc.1,elements_trans ab.2 bc.2⟩
  | tuple r ys =>
    cases a with
    | scalar | array | record => contradiction
    | tuple =>
      cases c with
      | record => contradiction
      | scalar tag =>
        have top : tag = .unknown := of_decide_eq_true bc
        subst tag
        exact fits_top _
      | array =>
        simp only [fits,Bool.and_eq_true] at ab bc ⊢
        exact ⟨compatible_trans ab.1 bc.1,slots_elements ab.2 bc.2⟩
      | tuple =>
        simp only [fits,Bool.and_eq_true] at ab bc ⊢
        exact ⟨compatible_trans ab.1 bc.1,slots_trans ab.2 bc.2⟩

  | record mid =>
    cases a with
    | scalar | array | tuple => contradiction
    | record first =>
      cases c with
      | array | tuple => contradiction
      | scalar tag =>
        have top : tag = .unknown := of_decide_eq_true bc
        subst tag
        exact fits_top _
      | record last => exact covered_trans Property.accepts_trans bc ab

-- Denotation is the downward closure of the union in the fragment's
-- assignability preorder. The query type need not occur in either union.
def Admits (t : Ty) (q : Part) := ∃ p ∈ t, q.fits p = true
def Subtype (a b : Ty) := ∀ q, Admits a q → Admits b q
def Equivalent (a b : Ty) := ∀ q, Admits a q ↔ Admits b q
def assignable (a b : Ty) := covered Part.fits a b
def equalTypes (a b : Ty) := assignable a b && assignable b a

theorem assignable_iff {a b : Ty} : assignable a b = true ↔ Subtype a b := by
  rw [assignable,covered_iff]
  constructor
  · rintro valid q ⟨x,mem,le⟩
    obtain ⟨y,inside,fit⟩ := valid x mem
    exact ⟨y,inside,Part.fits_trans le fit⟩
  · exact fun valid x mem => valid x ⟨x,mem,x.fits_refl⟩

theorem equalTypes_iff {a b : Ty} : equalTypes a b = true ↔ Equivalent a b := by
  rw [equalTypes,Bool.and_eq_true,assignable_iff,assignable_iff]
  exact ⟨fun valid q => ⟨valid.1 q,valid.2 q⟩,
    fun valid => ⟨fun q => (valid q).mp,fun q => (valid q).mpr⟩⟩

end Source.TypeLevel


namespace Source.TypeLevel

/- Union reduction removes redundant literal alternatives before a
   distributive conditional is evaluated. In particular a broad string
   absorbs every string literal, while arrays keep their element unions
   intact. A broad unknown absorbs all other parts. -/
def Part.parent : Part → Option Part
  | .scalar a => a.parent.map .scalar
  | _ => none

theorem Part.parent_fits {a b : Part} (ok : a.parent = some b) :
    a.fits b = true ∧ b.parent = none := by
  cases a with
  | array | tuple | record => contradiction
  | scalar x =>
    obtain ⟨y,p,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨by simp [fits,Atom.fits,p],by simp [parent,Atom.parent_terminal p]⟩

def normalize (t : Ty) : Ty :=
  if t.contains (.scalar .unknown) then [.scalar .unknown]
  else t.eraseDups.filter fun x => !(x.parent.any t.contains)

theorem normalized_member {t : Ty} {x : Part} (mem : x ∈ normalize t) : x ∈ t := by
  unfold normalize at mem
  split at mem
  · rename_i found
    obtain rfl := List.mem_singleton.mp mem
    exact List.contains_iff_mem.mp found
  · exact List.mem_eraseDups.mp (List.mem_filter.mp mem).1

theorem normalized_covers {t : Ty} {x : Part} (mem : x ∈ t) : Admits (normalize t) x := by
  unfold normalize
  split
  · exact ⟨_,List.mem_singleton_self _,x.fits_top⟩
  · cases parent : x.parent with
    | none =>
      exact ⟨x,List.mem_filter.mpr ⟨List.mem_eraseDups.mpr mem,by simp [parent]⟩,x.fits_refl⟩
    | some y =>
      by_cases listed : y ∈ t
      · obtain ⟨fits,last⟩ := Part.parent_fits parent
        exact ⟨y,List.mem_filter.mpr ⟨List.mem_eraseDups.mpr listed,by simp [last]⟩,fits⟩
      · exact ⟨x,List.mem_filter.mpr ⟨List.mem_eraseDups.mpr mem,by simp [parent,listed]⟩,x.fits_refl⟩

theorem normalize_exact (t : Ty) : Equivalent (normalize t) t := by
  intro q
  constructor
  · rintro ⟨x,mem,fit⟩
    exact ⟨x,normalized_member mem,fit⟩
  · rintro ⟨x,mem,fit⟩
    obtain ⟨y,present,le⟩ := normalized_covers mem
    exact ⟨y,present,Part.fits_trans fit le⟩

def unite (xs : List Ty) := normalize xs.flatten

theorem unite_iff {xs : List Ty} {q : Part} :
    Admits (unite xs) q ↔ ∃ t ∈ xs, Admits t q := by
  rw [unite,normalize_exact xs.flatten q]
  constructor
  · rintro ⟨p,mem,le⟩
    obtain ⟨t,listed,inside⟩ := List.mem_flatten.mp mem
    exact ⟨t,listed,p,inside,le⟩
  · rintro ⟨t,listed,p,inside,le⟩
    exact ⟨p,List.mem_flatten.mpr ⟨t,listed,inside⟩,le⟩

structure Difference where
  reverse : Bool
  offending : Part
  deriving DecidableEq, Repr

def miss (x y : Ty) := x.find? fun p => !(y.any p.fits)

def difference (x y : Ty) : Option Difference :=
  match miss x y with
  | some p => some ⟨false,p⟩
  | none => (miss y x).map (fun p => ⟨true,p⟩)

def Rejects (x y : Ty) (p : Part) : Prop := p ∈ x ∧ Admits x p ∧ ¬Admits y p

def Separates (x y : Ty) (d : Difference) :=
  if d.reverse then Rejects y x d.offending else Rejects x y d.offending

theorem miss_none {x y : Ty} : miss x y = none ↔ Subtype x y := by
  rw [← assignable_iff]
  simp [miss,List.find?_eq_none,assignable,covered]

theorem miss_some {x y : Ty} {p : Part} (bad : miss x y = some p) : Rejects x y p := by
  have listed := List.mem_of_find?_eq_some bad
  have absent := List.find?_some (p := fun a : Part => !(y.any a.fits)) bad
  refine ⟨listed,⟨p,listed,p.fits_refl⟩,?_⟩
  intro inside
  rw [List.any_eq_true.mpr inside] at absent
  contradiction

theorem difference_none {x y : Ty} : difference x y = none ↔ Equivalent x y := by
  rw [← equalTypes_iff,equalTypes,Bool.and_eq_true,assignable_iff,assignable_iff,
    ← miss_none,← miss_none]
  cases h : miss x y <;> simp [difference,h]

theorem difference_some {x y : Ty} {d : Difference} (bad : difference x y = some d) :
    Separates x y d := by
  unfold difference at bad
  cases found : miss x y with
  | some p =>
    rw [found] at bad
    cases bad
    exact miss_some found
  | none =>
    rw [found] at bad
    obtain ⟨p,got,rfl⟩ := Option.map_eq_some_iff.mp bad
    exact miss_some got

theorem Separates.refutes {x y : Ty} {d : Difference} (bad : Separates x y d) :
    ¬Equivalent x y := by
  intro eq
  unfold Separates at bad
  split at bad
  · exact bad.2.2 ((eq _).mpr bad.2.1)
  · exact bad.2.2 ((eq _).mp bad.2.1)

end Source.TypeLevel
