import TypeLevelSplit


namespace Source.TypeLevel

/- Template substitutions are finite literal unions. The domain consists
   of UTF-16 code unit sequences, including isolated surrogates. Numbers
   read from source are exact safe integers, whose template spelling is
   decimal. Bigint interpolation omits the literal's trailing n. -/

def spelling : Part → Option Text
  | .scalar (.str x) => some x
  | .scalar (.num n) | .scalar (.big n) => some (textUnits (toString n))
  | .scalar (.flag b) => some (textUnits (toString b))
  | .scalar .null => some (textUnits "null")
  | .scalar .undef => some (textUnits "undefined")
  | _ => none

abbrev Piece := List Text × Text

def Spells : List Piece → Text → Prop
  | [],s => s = []
  | (xs,last) :: rest,s => ∃ x ∈ xs, ∃ tail, Spells rest tail ∧ s = x ++ last ++ tail

def products : List Piece → List Text
  | [] => [[]]
  | (xs,last) :: rest =>
    let tails := products rest
    xs.flatMap fun x => tails.map (x ++ last ++ ·)

theorem products_iff {pieces : List Piece} {s : Text} :
    s ∈ products pieces ↔ Spells pieces s := by
  induction pieces generalizing s with
  | nil => simp [products,Spells]
  | cons piece rest ih =>
    obtain ⟨xs,last⟩ := piece
    simp [products,Spells,ih,eq_comm]

def strings (ss : List Text) : Ty := normalize (ss.map fun s => .scalar (.str s))

theorem strings_iff {ss : List Text} {s : Text} :
    Admits (strings ss) (.scalar (.str s)) ↔ s ∈ ss := by
  rw [strings,normalize_exact _ _]
  constructor
  · rintro ⟨p,mem,fit⟩
    obtain ⟨t,listed,rfl⟩ := List.mem_map.mp mem
    simp [Part.fits,Atom.fits,Atom.parent] at fit
    exact fit.symm ▸ listed
  · intro mem
    exact ⟨_,List.mem_map_of_mem mem,Part.fits_refl _⟩

-- Reject oversized intermediate products before constructing any
-- strings. No successful decision drops an alternative, even when a
-- later never would make the final result empty.
def budget : List Piece → Nat
  | [] => 1
  | (xs,_) :: rest => (max 1 xs.length) * budget rest

def width : List Piece → Nat
  | [] => 0
  | (xs,last) :: rest =>
    (xs.map List.length).foldl max 0 + last.length + width rest

def expandTemplate (initial : Text) (pieces : List Piece) : Option Ty := do
  _root_.guard (budget pieces ≤ 128 && initial.length + width pieces ≤ 4096)
  return strings ((products pieces).map (initial ++ ·))

theorem template_exact {initial s : Text} {pieces : List Piece} {out : Ty}
    (ok : expandTemplate initial pieces = some out) :
    Admits out (.scalar (.str s)) ↔ ∃ suffix, Spells pieces suffix ∧ s = initial ++ suffix := by
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  rw [strings_iff,List.mem_map]
  simp only [products_iff,eq_comm]

-- Exactly one unconstrained infer placeholder, between literal texts.
-- Reconstruct the candidate before accepting, preventing an overlap
-- between the two affixes from masquerading as an empty capture.
def capture (before after input : Text) : Option Text :=
  let x := (input.drop before.length).take (input.length - before.length - after.length)
  if input == before ++ x ++ after then some x else none

theorem capture_iff {before after input x : Text} :
    capture before after input = some x ↔ input = before ++ x ++ after := by
  constructor
  · intro ok
    simp only [capture] at ok
    split at ok
    · cases ok
      exact eq_of_beq (by assumption)
    · contradiction
  · rintro rfl
    simp [capture]

def Part.capture (before after : Text) : Part → Option Text
  | .scalar (.str s) => TypeLevel.capture before after s
  | _ => none

def inferTemplate (before after : Text) (input : Ty) : Option Ty := do
  if input.isEmpty then
    return if before.isEmpty && after.isEmpty then [] else [.scalar .string]
  return strings (← input.mapM (Part.capture before after))

theorem inferTemplate_never (before after : Text) :
    inferTemplate before after [] =
      some (if before.isEmpty && after.isEmpty then [] else [.scalar .string]) := rfl

end Source.TypeLevel


namespace Source.TypeLevel

/- A tuple rest inferred from several sources combines candidates by
   removing subtypes. For example the candidates [1] and [number] give
   [number]. This reduction is specific to inference. A plain union
   retains both alternatives for subsequent distributive conditionals. -/

def insertCandidate (p : Part) (ts : Ty) : Ty :=
  if ts.any p.fits then ts else p :: ts.filter (fun t => !(t.fits p))

theorem insertCandidate_exact (p : Part) (ts : Ty) : Equivalent (insertCandidate p ts) (p :: ts) := by
  intro q
  unfold insertCandidate
  split
  · rename_i covered
    obtain ⟨x,mem,fit⟩ := List.any_eq_true.mp covered
    constructor
    · rintro ⟨a,inside,ok⟩
      exact ⟨a,List.mem_cons_of_mem _ inside,ok⟩
    · rintro ⟨a,inside,ok⟩
      rcases List.mem_cons.mp inside with rfl | prior
      · exact ⟨x,mem,Part.fits_trans ok fit⟩
      · exact ⟨a,prior,ok⟩
  · constructor
    · rintro ⟨x,mem,fit⟩
      rcases List.mem_cons.mp mem with rfl | inside
      · exact ⟨_,List.mem_cons_self,fit⟩
      · exact ⟨x,List.mem_cons_of_mem _ (List.mem_filter.mp inside).1,fit⟩
    · rintro ⟨x,mem,fit⟩
      rcases List.mem_cons.mp mem with rfl | inside
      · exact ⟨_,List.mem_cons_self,fit⟩
      · cases sub : x.fits p with
        | true => exact ⟨p,List.mem_cons_self,Part.fits_trans fit sub⟩
        | false =>
          exact ⟨x,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨inside,by simp [sub]⟩),fit⟩

def reduceCandidates (ts : Ty) : Ty := ts.foldr insertCandidate []

theorem reduceCandidates_exact (ts : Ty) : Equivalent (reduceCandidates ts) ts := by
  induction ts with
  | nil => exact fun _ => Iff.rfl
  | cons t ts ih =>
    intro q
    change Admits (insertCandidate t (reduceCandidates ts)) q ↔ _
    rw [insertCandidate_exact _ _ q]
    have cons (tail : Ty) : Admits (t :: tail) q ↔ q.fits t = true ∨ Admits tail q := by
      simp [Admits]
    rw [cons,cons,ih q]

inductive Rest where
  | exact
  | skip
  | capture (name : Name)
  deriving DecidableEq, Repr

def Rest.openEnded : Rest → Bool
  | .exact => false
  | _ => true

def Rest.binder : Rest → Option Name
  | .capture x => some x
  | _ => none

structure TuplePattern where
  readonly : Bool
  before : List (Option Name)
  rest : Rest
  after : List (Option Name)
  deriving DecidableEq, Repr

structure Slice where
  fixed : List Slot
  middle : Part
  deriving DecidableEq, Repr

namespace TuplePattern

def fields (p : TuplePattern) := p.before ++ p.after

def names (p : TuplePattern) : List Name :=
  ((p.fields.filterMap id) ++ p.rest.binder.toList).eraseDups

def compatibleLength (p : TuplePattern) (n : Nat) : Bool :=
  if p.rest.openEnded then p.fields.length ≤ n else p.fields.length == n

def inspect (p : TuplePattern) : Part → Option Slice
  | .scalar _ | .record _ => none
  | .array r elems => do
    _root_.guard (compatible r p.readonly && p.rest.openEnded && p.fields.isEmpty)
    return ⟨[],.array false elems⟩
  | .tuple r xs => do
    _root_.guard (compatible r p.readonly && p.compatibleLength xs.length)
    let head := xs.take p.before.length
    let middle := (xs.drop p.before.length).take (xs.length - p.fields.length)
    let tail := xs.drop (xs.length - p.after.length)
    return ⟨head ++ tail,.tuple false middle⟩

theorem inspect_tuple {p : TuplePattern} {r : Bool} {xs : List Slot} :
    (p.inspect (.tuple r xs)).isSome = true ↔
      compatible r p.readonly = true ∧ p.compatibleLength xs.length = true := by
  by_cases ok : compatible r p.readonly = true ∧ p.compatibleLength xs.length = true <;>
    simp [inspect,_root_.guard,failure,ok]

theorem inspect_array {p : TuplePattern} {r : Bool} {xs : Slot} :
    (p.inspect (.array r xs)).isSome = true ↔
      compatible r p.readonly = true ∧ p.rest.openEnded = true ∧ p.fields = [] := by
  by_cases ok : compatible r p.readonly = true ∧ p.rest.openEnded = true ∧ p.fields = [] <;>
    simp [inspect,_root_.guard,failure,and_assoc,ok]

-- The prefix and suffix remain aligned with their infer binders. A
-- captured middle is a fresh mutable tuple, even for readonly inputs.
theorem inspect_split {p : TuplePattern} {r : Bool} {front back : List Slot}
    (middle : List Slot) (left : p.before.length = front.length)
    (right : p.after.length = back.length) (writable : compatible r p.readonly = true)
    (rest : p.rest.openEnded = true) :
    p.inspect (.tuple r (front ++ middle ++ back)) =
      some ⟨front ++ back,.tuple false middle⟩ := by
  have n : (front ++ middle ++ back).length - p.fields.length = middle.length := by
    simp only [List.length_append,fields,left,right]
    omega
  have m : (front ++ middle ++ back).length - p.after.length = (front ++ middle).length := by
    simp only [List.length_append,right,Nat.add_sub_cancel]
  have ok : p.compatibleLength (front ++ middle ++ back).length = true := by
    simp [compatibleLength,rest,fields,left,right]
  simp only [inspect,n,m,left,writable,ok,Bool.true_and,_root_.guard,ite_true,pure_bind]
  have last : (front ++ middle ++ back).drop (front ++ middle).length = back := by
    exact List.drop_left
  rw [last]
  simp

def candidate (p : TuplePattern) (x : Name) (s : Slice) : Ty :=
  if p.rest.binder == some x then [s.middle]
  else ((p.fields.zip s.fixed).flatMap fun field =>
    if field.1 == some x then field.2.map Part.scalar else [])

def inferred (p : TuplePattern) (x : Name) (rows : List Slice) : Ty :=
  let rest := p.rest.binder == some x
  if rows.isEmpty then
    if rest then [.array false [.unknown]] else [.scalar .unknown]
  else
    let candidates := rows.flatMap (p.candidate x)
    if rest then reduceCandidates candidates else normalize candidates

theorem inferred_iff {p : TuplePattern} {x : Name} {rows : List Slice} {q : Part}
    (nonempty : rows ≠ []) :
    Admits (p.inferred x rows) q ↔ ∃ row ∈ rows, Admits (p.candidate x row) q := by
  have eq : Equivalent (p.inferred x rows) (rows.flatMap (p.candidate x)) := by
    simp only [inferred,List.isEmpty_iff,nonempty,ite_false]
    split
    · exact reduceCandidates_exact _
    · exact normalize_exact _
  rw [eq q]
  constructor
  · rintro ⟨a,mem,fit⟩
    obtain ⟨row,listed,inside⟩ := List.mem_flatMap.mp mem
    exact ⟨row,listed,a,inside,fit⟩
  · rintro ⟨row,listed,a,inside,fit⟩
    exact ⟨a,List.mem_flatMap.mpr ⟨row,listed,inside⟩,fit⟩

theorem rest_never {p : TuplePattern} {x : Name} (rest : p.rest.binder = some x) :
    p.inferred x [] = [.array false [.unknown]] := by simp [inferred,rest]

theorem fixed_never {p : TuplePattern} {x : Name} (fixed : p.rest.binder ≠ some x) :
    p.inferred x [] = [.scalar .unknown] := by simp [inferred,fixed]

end TuplePattern

end Source.TypeLevel


namespace Source.TypeLevel

/- A Code is a checked type expression interpreted in its parameter
   environment. Only a reference to a bound parameter is marked naked.
   Earlier alias bodies close over their own declarations. Calls start
   with fresh parameter bindings. No recursive alias is admitted. -/
abbrev Env := List (Name × Ty)

structure Code where
  eval : Env → Option Ty
  naked : Option Name := none

def Code.constant (t : Ty) : Code := ⟨fun _ => some t,none⟩
def Code.param (x : Name) : Code := ⟨fun env => env.lookup x,some x⟩

def Code.union (xs : List Code) : Code :=
  ⟨fun env => (xs.mapM (fun c : Code => c.eval env)).map unite,none⟩

def leaf : Part → Option Atom
  | .scalar atom => some atom
  | _ => none

def slot (t : Ty) : Option Slot := t.mapM leaf

def Code.array (readonly : Bool) (x : Code) : Code where
  eval env := do
    let field ← slot (← x.eval env)
    return [.array readonly field]

def Code.tuple (readonly : Bool) (xs : List Code) : Code where
  eval env := do
    let fields ← xs.mapM fun x => (x.eval env).bind slot
    return [.tuple readonly fields]

def Part.elements (readonly : Bool) : Part → Option Slot
  | .array r elements => if compatible r readonly then some elements else none
  | .tuple r fields => if compatible r readonly then some fields.flatten else none
  | .scalar _ | .record _ => none

-- A non-distributed never supplies no inference candidate. By contrast
-- a concrete empty tuple supplies the empty element union.
def inferElements (readonly : Bool) (input : Ty) : Option Ty := do
  if input.isEmpty then return [.scalar .unknown]
  let candidates ← input.mapM (Part.elements readonly)
  return normalize (candidates.flatten.map Part.scalar)

theorem infer_never (r : Bool) : inferElements r [] = some [.scalar .unknown] := rfl

theorem infer_array {r wanted : Bool} (ok : compatible r wanted = true) (s : Slot) :
    inferElements wanted [.array r s] = some (normalize (s.map Part.scalar)) := by
  simp [inferElements,Part.elements,ok]

theorem infer_empty_tuple :
    inferElements true [.tuple true []] = some [] := rfl

theorem infer_readonly_refused (s : Slot) : inferElements false [.array true s] = none := rfl

theorem mapM_values {α β : Type} {apply : α → Option β} {xs : List α} {ys : List β}
    (ok : xs.mapM apply = some ys) (y : β) :
    y ∈ ys ↔ ∃ x ∈ xs, apply x = some y := by
  induction xs generalizing ys with
  | nil => simp at ok; simp [ok]
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨value,mapped,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,rest,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    simp [mapped,ih rest,eq_comm]

theorem inferred_member {r : Bool} {input out : Ty} (nonempty : input ≠ [])
    (ok : inferElements r input = some out) (q : Part) :
    Admits out q ↔ ∃ p ∈ input, ∃ s, p.elements r = some s ∧ ∃ a ∈ s, q.fits (.scalar a) = true := by
  simp only [inferElements,List.isEmpty_iff,nonempty,ite_false] at ok
  obtain ⟨slots,done,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  rw [normalize_exact _ q]
  constructor
  · rintro ⟨_,mem,fit⟩
    obtain ⟨a,inside,rfl⟩ := List.mem_map.mp mem
    obtain ⟨s,listed,memberOf⟩ := List.mem_flatten.mp inside
    obtain ⟨p,found,selected⟩ := (mapM_values done _).mp listed
    exact ⟨p,found,s,selected,a,memberOf,fit⟩
  · rintro ⟨p,found,s,selected,a,memberOf,fit⟩
    have listed := (mapM_values done s).mpr ⟨p,found,selected⟩
    exact ⟨_,List.mem_map_of_mem (List.mem_flatten.mpr ⟨s,listed,memberOf⟩),fit⟩

/- The full checker can split multi-valued tuple slots to match a
   discriminated union of tuples. Omit such negative comparisons.
   A positive ordinary inclusion already suffices. -/
def Part.canSplit : Part → Bool
  | .tuple _ slots => slots.any fun s => s.length > 1
  | .record fields => fields.any fun f => f.read.length > 1
  | _ => false

def Part.isTuple : Part → Bool
  | .tuple _ _ => true
  | _ => false

def Part.isRecord : Part → Bool
  | .record _ => true
  | _ => false

def Part.isSequence : Part → Bool
  | .array _ _ | .tuple _ _ => true
  | _ => false

def Part.hasPrototype : Part → Bool
  | .record _ | .scalar .null | .scalar .undef | .scalar .unknown => false
  | _ => true

def Part.missingInherited : Part → Part → Bool
  | .record src,.record dst =>
    dst.any fun property => objectMembers.contains property.key &&
      !(src.any fun p => p.key == property.key)
  | _,_ => false

-- Primitives and arrays have standard-library properties, so a failed
-- comparison against a record could still succeed in the compiler.
-- Likewise some multi-valued discriminants can split across alternatives.
def comparable (src dst : Ty) : Bool :=
  assignable src dst ||
    (!(dst.any Part.isRecord && src.any Part.hasPrototype) &&
      -- unknown can be assigned to {} | null | undefined even though
      -- none of those constituents separately covers it.
      !(dst.contains (.record []) && src.contains (.scalar .unknown)) &&
      !(src.any Part.isRecord && dst.any Part.isSequence) &&
      !(src.any fun part => dst.any part.missingOptional) &&
      !(src.any fun part => dst.any part.missingInherited) &&
      (dst.length ≤ 1 || !(dst.any Part.isTuple || dst.any Part.isRecord) || !src.any Part.canSplit))

theorem negative_no_inherited {src dst : Ty} (checked : comparable src dst = true)
    (no : assignable src dst = false) {x y : Part} (left : x ∈ src) (right : y ∈ dst) :
    x.missingInherited y = false := by
  cases bad : x.missingInherited y with
  | false => rfl
  | true =>
    have potential : (src.any fun part => dst.any part.missingInherited) = true :=
      List.any_eq_true.mpr ⟨x,left,List.any_eq_true.mpr ⟨y,right,bad⟩⟩
    simp [comparable,no,potential] at checked

-- This is a partial extension at direct assignment sites only. Keep
-- the original preorder for inference, normalization, and denotation.
namespace Direct

def comparable (a b : Ty) : Bool := Source.TypeLevel.comparable a b || (pair a b).isSome

theorem comparable_outside {x y : Ty} (off : pair x y = none) :
    comparable x y = Source.TypeLevel.comparable x y := by
  simp [comparable,off]

theorem prior_outside {x y : Ty} (old : Source.TypeLevel.comparable x y = true) :
    pair x y = none := by
  cases found : pair x y with
  | none => rfl
  | some ab =>
    obtain ⟨a,b⟩ := ab
    have no := pair_misses found
    obtain ⟨rfl,rfl,missing,_⟩ := pair_iff.mp found
    simp [Source.TypeLevel.comparable,no,missing] at old

theorem mutual_prior {x y : Ty} (left : Source.TypeLevel.comparable x y = true)
    (right : Source.TypeLevel.comparable y x = true) :
    Mutual x y ↔ Equivalent x y :=
  mutual_outside (prior_outside left) (prior_outside right)

theorem difference_prior {x y : Ty} (left : Source.TypeLevel.comparable x y = true)
    (right : Source.TypeLevel.comparable y x = true) :
    difference x y = Source.TypeLevel.difference x y :=
  difference_outside (prior_outside left) (prior_outside right)

-- An offending constituent remains a counterexample on its own.
-- In the original comparison domain a negative result cannot hide a
-- missing optional property. In the extension the source is a singleton.
theorem Refused.singleton {x y : Ty} {p : Part} (bad : Refused x y p)
    (checked : comparable x y = true) : ¬Assigns [p] y := by
  intro accepts
  simp only [comparable,Bool.or_eq_true] at checked
  rcases checked with old | added
  · rcases accepts with fits | ⟨a,b,hit,_⟩
    · exact bad.1.2.2 (fits p ⟨p,by simp,p.fits_refl⟩)
    obtain ⟨eq,rfl,missing,_⟩ := pair_iff.mp hit
    cases eq
    have no : Source.TypeLevel.assignable x [.record b] = false := by
      cases yes : Source.TypeLevel.assignable x [.record b] with
      | false => rfl
      | true => exact False.elim (bad.2 (.inl (Source.TypeLevel.assignable_iff.mp yes)))
    have absent : (x.any fun q => [Part.record b].any q.missingOptional) = true :=
      List.any_eq_true.mpr ⟨_,bad.1.1,List.any_eq_true.mpr ⟨_,by simp,missing⟩⟩
    rw [Source.TypeLevel.comparable,no,absent] at old
    simp at old
  · obtain ⟨⟨a,b⟩,hit⟩ := Option.isSome_iff_exists.mp added
    obtain ⟨rfl,rfl,_⟩ := pair_iff.mp hit
    have eq : p = .record a := List.mem_singleton.mp bad.1.1
    exact bad.2 (eq ▸ accepts)

theorem Separates.singleton {x y : Ty} {d : Difference} (bad : Separates x y d)
    (left : comparable x y = true) (right : comparable y x = true) :
    if d.reverse then ¬Assigns [d.offending] x else ¬Assigns [d.offending] y := by
  cases e : d.reverse <;> simp [Separates,e] at bad ⊢
  · exact bad.singleton left
  · exact bad.singleton right

end Direct

def comparablePair (a b : Ty) : Bool := Direct.comparable a b && Direct.comparable b a

def Code.template (initial : Text) (holes : List (Code × Text)) : Code where
  eval env := do
    let pieces ← holes.mapM fun (arg,last) => do
      let values ← arg.eval env
      return (← values.mapM spelling,last)
    expandTemplate initial pieces

theorem lookup_scoped (get : Name → Ty) (env : Env) {x : Name} {names : List Name}
    (mem : x ∈ names) :
    (names.map (fun y => (y,get y)) ++ env).lookup x = some (get x) := by
  induction names with
  | nil => contradiction
  | cons y ys ih =>
    by_cases eq : x = y
    · simp [eq]
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,ih ((List.mem_cons.mp mem).resolve_left eq)]

namespace TuplePattern

def bindings (p : TuplePattern) (rows : List Slice) : Env :=
  p.names.map fun x => (x,p.inferred x rows)

def matchTuple (p : TuplePattern) (input : Ty) : Option Env :=
  (input.mapM p.inspect).map p.bindings

theorem lookup_bindings {p : TuplePattern} {rows : List Slice} {x : Name}
    (env : Env) (mem : x ∈ p.names) :
    (p.bindings rows ++ env).lookup x = some (p.inferred x rows) := by
  exact lookup_scoped (fun y => p.inferred y rows) env mem

theorem tuple_candidate {p : TuplePattern} {input : Ty} {rows : List Slice}
    {x : Name} {q : Part} (nonempty : input ≠ []) (ok : input.mapM p.inspect = some rows) :
    Admits (p.inferred x rows) q ↔
      ∃ part ∈ input, ∃ row, p.inspect part = some row ∧ Admits (p.candidate x row) q := by
  have someRow : rows ≠ [] := by
    cases input with
    | nil => contradiction
    | cons h t =>
      rw [List.mapM_cons] at ok
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      simp
  rw [inferred_iff someRow]
  constructor
  · rintro ⟨row,inside,valid⟩
    obtain ⟨part,listed,found⟩ := (mapM_values ok row).mp inside
    exact ⟨part,listed,row,found,valid⟩
  · rintro ⟨part,listed,row,found,valid⟩
    exact ⟨row,(mapM_values ok row).mpr ⟨part,listed,found⟩,valid⟩

end TuplePattern


/- Required object pattern fields are covariant. All occurrences of a
   binder contribute to one inferred union. Each source alternative must
   satisfy the fixed guards before a blocked conditional can succeed.
   Scalar inputs with library properties, arrays, inherited members, and
   optional pattern fields are outside this rule. -/

structure FieldPattern where
  key : Text
  binder : Option Name
  constraint : Slot
  deriving DecidableEq, Repr

def FieldPattern.expected (f : FieldPattern) : Property :=
  ⟨f.key,false,false,if f.binder.isSome then [.unknown] else f.constraint⟩

structure ObjectPattern where
  members : List FieldPattern
  deriving DecidableEq, Repr

namespace ObjectPattern

def names (p : ObjectPattern) := (p.members.filterMap FieldPattern.binder).eraseDups
def requirements (p : ObjectPattern) : Fields := p.members.map FieldPattern.expected

def supported (p : ObjectPattern) (input : Ty) : Bool :=
  !(input.any Part.hasPrototype) &&
    !(input.any fun part => part.missingInherited (.record p.requirements))

def accepts (p : ObjectPattern) (input : Ty) : Bool :=
  input.all fun part => part.fits (.record p.requirements)

theorem accepts_iff {p : ObjectPattern} {input : Ty} :
    p.accepts input = true ↔ ∀ src ∈ input, ∃ fields, src = .record fields ∧
      ∀ pat ∈ p.members, ∃ field ∈ fields, pat.key = field.key ∧ field.optional = false ∧
        ∀ a ∈ field.read, ∃ b ∈ pat.expected.read, a.fits b = true := by
  rw [accepts,List.all_eq_true]
  apply forall_congr'
  intro part
  apply forall_congr'
  intro _
  cases part <;> simp [Part.fits,recordsFit_iff,requirements,FieldPattern.expected,compatible,and_assoc]

def selected (p : ObjectPattern) (x : Name) (field : Property) : Bool :=
  !field.optional && p.members.any fun pat => pat.key == field.key && pat.binder == some x

def candidates (p : ObjectPattern) (x : Name) : Part → Slot
  | .record fields => (fields.filter (p.selected x)).flatMap Property.values
  | _ => []

theorem candidate_iff {p : ObjectPattern} {x : Name} {a : Atom} {part : Part} :
    a ∈ p.candidates x part ↔
      ∃ fields, part = .record fields ∧ ∃ field ∈ fields, field.optional = false ∧
        (∃ pat ∈ p.members, pat.key = field.key ∧ pat.binder = some x) ∧ a ∈ field.values := by
  cases part <;> simp [candidates,selected,and_assoc]

def inferred (p : ObjectPattern) (x : Name) (input : Ty) : Ty :=
  if input.isEmpty then [.scalar .unknown]
  else normalize ((input.flatMap (p.candidates x)).map Part.scalar)

theorem inferred_iff {p : ObjectPattern} {input : Ty} {x : Name} {q : Part}
    (nonempty : input ≠ []) :
    Admits (p.inferred x input) q ↔ ∃ fields, .record fields ∈ input ∧
      ∃ field ∈ fields, field.optional = false ∧
        (∃ pat ∈ p.members, pat.key = field.key ∧ pat.binder = some x) ∧
        ∃ a ∈ field.values, q.fits (.scalar a) = true := by
  simp only [inferred,List.isEmpty_iff,nonempty,ite_false]
  rw [normalize_exact _ q]
  constructor
  · rintro ⟨_,inside,fit⟩
    obtain ⟨a,listed,rfl⟩ := List.mem_map.mp inside
    obtain ⟨part,mem,value⟩ := List.mem_flatMap.mp listed
    obtain ⟨fields,rfl,f,found,required,selected,here⟩ := candidate_iff.mp value
    exact ⟨fields,mem,f,found,required,selected,a,here,fit⟩
  · rintro ⟨fields,mem,f,found,required,selected,a,here,fit⟩
    have value := candidate_iff (p := p) (part := .record fields) (x := x) (a := a) |>.mpr
      ⟨fields,rfl,f,found,required,selected,here⟩
    exact ⟨_,List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_,mem,value⟩),fit⟩

theorem no_candidate (p : ObjectPattern) (x : Name) : p.inferred x [] = [.scalar .unknown] := rfl

def bindings (p : ObjectPattern) (input : Ty) : Env :=
  p.names.map fun x => (x,p.inferred x input)

theorem lookup_bindings {p : ObjectPattern} {input : Ty} {x : Name}
    (env : Env) (mem : x ∈ p.names) :
    (p.bindings input ++ env).lookup x = some (p.inferred x input) := by
  exact lookup_scoped (fun y => p.inferred y input) env mem

end ObjectPattern

-- Two unconstrained covariant candidates, possibly with the same
-- name. All alternatives have to match in a non-distributed test.
structure SplitPattern where
  initial : Text
  between : Text
  finalText : Text
  left : Name
  right : Name

namespace SplitPattern

def matchPart (pat : SplitPattern) : Part → Option (Text × Text)
  | .scalar (.str s) => do
    let body ← capture pat.initial pat.finalText s
    Template.split pat.between body
  | _ => none

def Captures (pat : SplitPattern) (p : Part) (a b : Text) : Prop :=
  ∃ body, p = .scalar (.str (pat.initial ++ body ++ pat.finalText)) ∧
    ((pat.between = [] ∧ Template.Character body a b) ∨
     (pat.between ≠ [] ∧ Template.First pat.between body a b))

theorem matchPart_iff {pat : SplitPattern} {p : Part} {a b : Text} :
    pat.matchPart p = some (a,b) ↔ pat.Captures p a b := by
  constructor
  · intro ok
    cases p with
    | scalar x =>
      cases x <;> try contradiction
      obtain ⟨body,affixes,cut⟩ := Option.bind_eq_some_iff.mp ok
      rw [capture_iff.mp affixes]
      exact ⟨body,rfl,Template.split_iff.mp cut⟩
    | array | tuple | record => contradiction
  · rintro ⟨body,rfl,cut⟩
    have affixes : capture pat.initial pat.finalText
        (pat.initial ++ body ++ pat.finalText) = some body := capture_iff.mpr rfl
    exact Option.bind_eq_some_iff.mpr ⟨body,affixes,Template.split_iff.mpr cut⟩

-- An undelimited pattern without a candidate infers never. A fixed
-- literal anywhere in the pattern gives both variables a string bound.
def empty (pat : SplitPattern) : Ty :=
  if pat.initial.isEmpty && pat.between.isEmpty && pat.finalText.isEmpty
  then [] else [.scalar .string]

def bindings (pat : SplitPattern) (parts : List (Text × Text)) : Env :=
  let left := if parts.isEmpty then pat.empty else strings (parts.map Prod.fst)
  let right := if parts.isEmpty then pat.empty else strings (parts.map Prod.snd)
  if pat.left = pat.right then [(pat.left,unite [left,right])]
  else [(pat.left,left),(pat.right,right)]

theorem projections {pat : SplitPattern} {input : Ty} {pairs : List (Text × Text)}
    (ok : input.mapM pat.matchPart = some pairs) (pick : Text × Text → Text) (s : Text) :
    Admits (strings (pairs.map pick)) (.scalar (.str s)) ↔
      ∃ p ∈ input, ∃ a b, pat.Captures p a b ∧ pick (a,b) = s := by
  rw [strings_iff]
  constructor
  · intro member
    obtain ⟨⟨a,b⟩,inList,eq⟩ := List.mem_map.mp member
    obtain ⟨p,original,matchOk⟩ := (mapM_values ok _).mp inList
    exact ⟨p,original,a,b,matchPart_iff.mp matchOk,eq⟩
  · rintro ⟨p,mem,a,b,hit,rfl⟩
    exact List.mem_map.mpr ⟨(a,b),(mapM_values ok _).mpr ⟨p,mem,matchPart_iff.mpr hit⟩,rfl⟩

theorem repeated {pat : SplitPattern} {input : Ty} {pairs : List (Text × Text)}
    (ok : input.mapM pat.matchPart = some pairs) (somePair : pairs ≠ [])
    (same : pat.left = pat.right) (s : Text) :
    ∃ t, pat.bindings pairs = [(pat.left,t)] ∧
      (Admits t (.scalar (.str s)) ↔
        ∃ p ∈ input, ∃ a b, pat.Captures p a b ∧ (a = s ∨ b = s)) := by
  refine ⟨unite [strings (pairs.map Prod.fst),strings (pairs.map Prod.snd)],?_,?_⟩
  · simp [bindings,List.isEmpty_iff,somePair,same]
  · rw [unite_iff]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨_,(rfl|rfl),admitted⟩
      · obtain ⟨p,m,a,b,c,h⟩ := (projections ok Prod.fst s).mp admitted
        exact ⟨p,m,a,b,c,.inl h⟩
      · obtain ⟨p,m,a,b,c,h⟩ := (projections ok Prod.snd s).mp admitted
        exact ⟨p,m,a,b,c,.inr h⟩
    · rintro ⟨p,m,a,b,c,(h|h)⟩
      · exact ⟨_,.inl rfl,(projections ok Prod.fst s).mpr ⟨p,m,a,b,c,h⟩⟩
      · exact ⟨_,.inr rfl,(projections ok Prod.snd s).mpr ⟨p,m,a,b,c,h⟩⟩

end SplitPattern

inductive Pattern where
  | ordinary (rhs : Code)
  | elements (readonly : Bool) (binder : Name)
  | whole (binder : Name)
  | template (before after : Text) (binder : Name)
  | twoCaptures (pat : SplitPattern)
  | tuple (p : TuplePattern)
  | record (p : ObjectPattern)

def Pattern.binders : Pattern → List Name
  | .ordinary _ => []
  | .tuple p => p.names
  | .record p => p.names
  | .elements _ x | .whole x | .template _ _ x => [x]
  | .twoCaptures pat => [pat.left,pat.right]

def Pattern.choose (env : Env) (input : Ty) (yes no : Code) : Pattern → Option Ty
  | .ordinary rhs => do
    let target ← rhs.eval env
    _root_.guard (Direct.comparable input target)
    if Direct.assignable input target then yes.eval env else no.eval env
  | .elements readonly binder =>
    match inferElements readonly input with
    | none => no.eval env
    | some value => yes.eval ((binder,value) :: env)
  | .whole binder => yes.eval ((binder,input) :: env)
  | .record p => do
    _root_.guard (p.supported input)
    if p.accepts input then yes.eval (p.bindings input ++ env) else no.eval env
  | .tuple p =>
    match p.matchTuple input with
    | none => no.eval env
    | some localEnv => yes.eval (localEnv ++ env)
  | .twoCaptures pat =>
    match input.mapM pat.matchPart with
    | none => no.eval env
    | some pairs => yes.eval (pat.bindings pairs ++ env)
  | .template before after binder =>
    match inferTemplate before after input with
    | none => no.eval env
    | some value => yes.eval ((binder,value) :: env)

theorem split_scope {pat : SplitPattern} {env : Env} {input : Ty} {pairs : List (Text × Text)}
    (hit : input.mapM pat.matchPart = some pairs) (yes no : Code) :
    Pattern.choose env input yes no (.twoCaptures pat) =
      yes.eval (pat.bindings pairs ++ env) := by simp [Pattern.choose,hit]

theorem split_miss {pat : SplitPattern} {env : Env} {input : Ty}
    (miss : input.mapM pat.matchPart = none) (yes no : Code) :
    Pattern.choose env input yes no (.twoCaptures pat) = no.eval env := by
  simp [Pattern.choose,miss]

-- A same-named inferred variable hides the original parameter only in
-- the success branch. A failed match retains the caller's environment.
theorem infer_scope {env : Env} {input value : Ty} {r : Bool} (x : Name) (no : Code)
    (matched : inferElements r input = some value) :
    Pattern.choose env input (.param x) no (.elements r x) = some value := by
  simp [Pattern.choose,matched,Code.param]

theorem infer_fallback {env : Env} {input : Ty} {r : Bool} (x : Name) (yes no : Code)
    (missed : inferElements r input = none) :
    Pattern.choose env input yes no (.elements r x) = no.eval env := by
  simp [Pattern.choose,missed]

def distribute (x : Name) (env : Env) (input : Ty) (eval : Env → Ty → Option Ty) : Option Ty :=
  (input.mapM fun p => eval ((x,[p]) :: env) [p]).map unite

theorem distribute_never (x : Name) (env : Env) (eval : Env → Ty → Option Ty) :
    distribute x env [] eval = some [] := rfl

theorem distribute_exact {x : Name} {env : Env} {input out : Ty}
    {eval : Env → Ty → Option Ty} (ok : distribute x env input eval = some out) (q : Part) :
    Admits out q ↔ ∃ p ∈ input, ∃ t, eval ((x,[p]) :: env) [p] = some t ∧ Admits t q := by
  obtain ⟨results,done,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [unite_iff]
  constructor
  · rintro ⟨t,listed,accepted⟩
    obtain ⟨p,memberOf,read⟩ := (mapM_values done t).mp listed
    exact ⟨p,memberOf,t,read,accepted⟩
  · rintro ⟨p,memberOf,t,read,accepted⟩
    exact ⟨t,(mapM_values done t).mpr ⟨p,memberOf,read⟩,accepted⟩

def Code.conditional (blocked : Bool) (subject : Code) (test : Pattern) (yes no : Code) :
    Code where
  eval env := do
    let input ← subject.eval env
    match if blocked then none else subject.naked with
    | none => test.choose env input yes no
    | some x => distribute x env input fun localEnv p => test.choose localEnv p yes no

theorem parameter_case {env : Env} {input : Ty} {x : Name}
    (present : env.lookup x = some input) (test : Pattern) (yes no : Code) :
    (Code.conditional false (.param x) test yes no).eval env =
      distribute x env input (fun localEnv p => test.choose localEnv p yes no) := by
  simp [Code.conditional,Code.param,present]

theorem blocked_case {env : Env} {input : Ty} {subject : Code}
    (present : subject.eval env = some input) (test : Pattern) (yes no : Code) :
    (Code.conditional true subject test yes no).eval env = test.choose env input yes no := by
  simp [Code.conditional,present]

-- In ordinary conditional types branch selection is a direct assignment
-- check. In particular the true branch still sees the original argument.
theorem Pattern.ordinary_iff {env : Env} {input out : Ty} {yes no rhs : Code} :
    (Pattern.ordinary rhs).choose env input yes no = some out ↔
      ∃ target, rhs.eval env = some target ∧ Direct.comparable input target = true ∧
        ((Direct.Assigns input target ∧ yes.eval env = some out) ∨
          (¬Direct.Assigns input target ∧ no.eval env = some out)) := by
  cases found : rhs.eval env with
  | none => simp [Pattern.choose,found]
  | some target =>
    cases checked : Direct.comparable input target <;>
      cases pass : Direct.assignable input target <;>
      simp [Pattern.choose,found,checked,_root_.guard,failure,pass,← Direct.assignable_iff]

theorem Pattern.ordinary_prior {env : Env} {input target : Ty} {yes no rhs : Code}
    (found : rhs.eval env = some target) (old : comparable input target = true) :
    (Pattern.ordinary rhs).choose env input yes no =
      if assignable input target then yes.eval env else no.eval env := by
  have off := Direct.prior_outside old
  simp [Pattern.choose,found,Direct.comparable_outside off,Direct.assignable_outside off,
    old,_root_.guard]

structure Parameter where
  name : Name
  bound : Option Ty

structure Definition where
  name : Name
  params : List Parameter
  body : Code

abbrev Table := List Definition

def Parameter.allows (p : Parameter) (t : Ty) :=
  p.bound.all fun constraint => Direct.comparable t constraint && Direct.assignable t constraint

theorem Parameter.allows_prior {p : Parameter} {t : Ty}
    (old : ∀ c, p.bound = some c → comparable t c = true) :
    p.allows t = p.bound.all (assignable t) := by
  cases h : p.bound with
  | none => simp [allows,h]
  | some c =>
    have off := Direct.prior_outside (old c h)
    simp [allows,h,Direct.comparable_outside off,Direct.assignable_outside off,old c h]

def Definition.apply (d : Definition) (values : List Ty) : Option Ty := do
  _root_.guard (d.params.length == values.length)
  _root_.guard ((d.params.zip values).all fun arg => arg.1.allows arg.2)
  d.body.eval ((d.params.map Parameter.name).zip values)

def Code.call (d : Definition) (arguments : List Code) : Code where
  eval env := do d.apply (← arguments.mapM (·.eval env))

theorem applies_iff {d : Definition} {values : List Ty} {out : Ty} :
    d.apply values = some out ↔ d.params.length = values.length ∧
      (∀ p ∈ d.params.zip values, ∀ constraint, p.1.bound = some constraint →
        Direct.comparable p.2 constraint = true ∧ Direct.Assigns p.2 constraint) ∧
      d.body.eval ((d.params.map Parameter.name).zip values) = some out := by
  have pair : ((d.params.zip values).all fun arg => arg.1.allows arg.2) = true ↔
      (∀ p ∈ d.params.zip values, ∀ constraint, p.1.bound = some constraint →
        Direct.comparable p.2 constraint = true ∧ Direct.Assigns p.2 constraint) := by
    simp [Parameter.allows,Option.all_eq_true,List.all_eq_true,Direct.assignable_iff]
  rw [← pair]
  constructor
  · intro ok
    obtain ⟨_,arity,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,bounds,ok⟩ := Option.bind_eq_some_iff.mp ok
    simp [_root_.guard,failure] at arity bounds
    exact ⟨arity,by simpa using bounds,ok⟩
  · rintro ⟨arity,bounds,ok⟩
    simp [Definition.apply,arity,bounds,ok,_root_.guard]


theorem capture_member {input out : Ty} {before after s : Text}
    (nonempty : input ≠ []) (ok : inferTemplate before after input = some out) :
    Admits out (.scalar (.str s)) ↔ .scalar (.str (before ++ s ++ after)) ∈ input := by
  simp only [inferTemplate,List.isEmpty_iff,nonempty,ite_false] at ok
  obtain ⟨candidates,done,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  rw [strings_iff,mapM_values done s]
  constructor
  · rintro ⟨p,mem,hit⟩
    cases p with
    | scalar a =>
      cases a <;> try contradiction
      rw [← capture_iff.mp hit]
      exact mem
    | array | tuple | record => contradiction
  · intro mem
    exact ⟨_,mem,capture_iff.mpr rfl⟩

theorem capture_success {env : Env} {before after value : Text} (x : Name) (fallback : Code) :
    Pattern.choose env [.scalar (.str (before ++ value ++ after))] (.param x) fallback
      (.template before after x) = some (strings [value]) := by
  have ok : capture before after (before ++ value ++ after) = some value := capture_iff.mpr rfl
  rw [List.append_assoc] at ok
  simp [Pattern.choose,inferTemplate,Part.capture,ok,Code.param]


theorem tuple_scope {env : Env} {p : TuplePattern} {input : Ty}
    {rows : List Slice} {x : Name} (fallback : Code) (mem : x ∈ p.names)
    (matched : input.mapM p.inspect = some rows) :
    Pattern.choose env input (.param x) fallback (.tuple p) = some (p.inferred x rows) := by
  simp [Pattern.choose,TuplePattern.matchTuple,matched,Code.param,TuplePattern.lookup_bindings env mem]

theorem tuple_fallback {env : Env} {p : TuplePattern} {input : Ty} (yes no : Code)
    (failed : input.mapM p.inspect = none) :
    Pattern.choose env input yes no (.tuple p) = no.eval env := by
  simp [Pattern.choose,TuplePattern.matchTuple,failed]


theorem object_scope {env : Env} {input : Ty} {x : Name} {p : ObjectPattern}
    (fallback : Code) (mem : x ∈ p.names) (safe : p.supported input = true)
    (matched : p.accepts input = true) :
    Pattern.choose env input (.param x) fallback (.record p) = some (p.inferred x input) := by
  simp [Pattern.choose,Code.param,_root_.guard,safe,matched,ObjectPattern.lookup_bindings env mem]

theorem object_fallback {env : Env} {input : Ty} {p : ObjectPattern} {bad : Part}
    (yes no : Code) (safe : p.supported input = true) (mem : bad ∈ input)
    (failed : bad.fits (.record p.requirements) = false) :
    Pattern.choose env input yes no (.record p) = no.eval env := by
  have miss : ¬p.accepts input = true := fun h => by
    have ok := List.all_eq_true.mp h bad mem
    rw [failed] at ok
    contradiction
  simp [Pattern.choose,_root_.guard,safe,miss]

theorem object_unsupported {env : Env} {input : Ty} {p : ObjectPattern}
    (yes no : Code) (excluded : p.supported input = false) :
    Pattern.choose env input yes no (.record p) = none := by
  simp [Pattern.choose,_root_.guard,excluded,failure]

end Source.TypeLevel


namespace Source.TypeLevel

/- A finite parameter ranges over unions of *all* subsets of its
   bound, including the empty union (never). The specification quantifies
   predicates on the parts, independently of subset enumeration order. -/
def subsets : Ty → List Ty
  | [] => [[]]
  | p :: ps =>
    let rest := subsets ps
    rest ++ rest.map (p :: ·)

theorem subsets_count (d : Ty) : (subsets d).length = 2 ^ d.length := by
  induction d with
  | nil => rfl
  | cons p ps ih => simp [subsets,ih,Nat.pow_succ,Nat.mul_two]

theorem filter_mem (pick : Part → Bool) (d : Ty) : d.filter pick ∈ subsets d := by
  induction d with
  | nil => simp [subsets]
  | cons p ps ih =>
    cases h : pick p with
    | false => exact List.mem_append_left _ (by simpa [h] using ih)
    | true => exact List.mem_append_right _ (by simpa [h] using List.mem_map_of_mem (f := (p :: ·)) ih)

def values (d : Ty) : List Ty := (subsets d).map fun parts => d.filter parts.contains

theorem values_iff {d x : Ty} :
    x ∈ values d ↔ ∃ pick : Part → Bool, d.filter pick = x := by
  constructor
  · intro found
    obtain ⟨parts,_,eq⟩ := List.mem_map.mp found
    exact ⟨parts.contains,eq⟩
  · rintro ⟨pick,rfl⟩
    refine List.mem_map.mpr ⟨_,filter_mem pick d,List.filter_congr ?_⟩
    intro p mem
    simp [mem]

def Chosen : List Ty → List Ty → Prop
  | [],[] => True
  | d :: ds,t :: ts => (∃ pick : Part → Bool, d.filter pick = t) ∧ Chosen ds ts
  | _,_ => False

def instantiations : List Ty → List (List Ty)
  | [] => [[]]
  | d :: ds =>
    let rest := instantiations ds
    (values d).flatMap fun t => rest.map (t :: ·)

theorem instantiations_iff {ds xs : List Ty} : xs ∈ instantiations ds ↔ Chosen ds xs := by
  induction ds generalizing xs with
  | nil => cases xs <;> simp [instantiations,Chosen]
  | cons d ds ih =>
    cases xs <;> simp [instantiations,Chosen,values_iff,ih]

theorem chosen_admits {ds xs : List Ty} (h : Chosen ds xs) (n : Nat) (d t : Ty)
    (a : ds[n]? = some d) (b : xs[n]? = some t) : Subtype t d := by
  induction ds generalizing n xs with
  | nil => simp at a
  | cons domain ds ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨⟨pick,rfl⟩,rest⟩ := h
      cases n with
      | zero =>
        cases a
        cases b
        exact fun q ⟨p,mem,fit⟩ => ⟨p,(List.mem_filter.mp mem).1,fit⟩
      | succ n => exact ih rest n a b

def finite : Part → Bool
  | .scalar (.str _) | .scalar (.num _) | .scalar (.big _) | .scalar (.flag _)
  | .scalar .null | .scalar .undef => true
  | _ => false

def domains (ps : List Parameter) : Option (List Ty) := do
  let ds ← ps.mapM Parameter.bound
  _root_.guard (ds.flatten.length ≤ 10 && ds.flatten.all finite)
  return ds

structure Job where
  name : Name
  domains : List Ty
  apply : List Ty → Option (Ty × Ty)

def Job.Holds (j : Job) : Prop :=
  ∀ xs, Chosen j.domains xs → ∃ a b, j.apply xs = some (a,b) ∧ Direct.Mutual a b

structure Row where
  inputs : List Ty
  actual : Ty
  expected : Ty
  deriving DecidableEq, Repr

structure Task where
  name : Name
  rows : List Row
  deriving DecidableEq, Repr

def Task.Holds (t : Task) := ∀ row ∈ t.rows, Direct.Mutual row.actual row.expected

def Job.run (j : Job) (xs : List Ty) : Option Row :=
  (j.apply xs).map fun out => ⟨xs,out.1,out.2⟩

def Job.prepare (j : Job) : Option Task :=
  (instantiations j.domains |>.mapM j.run).map (Task.mk j.name)

theorem mapM_inputs {α β : Type} {apply : α → Option β} {xs : List α} {ys : List β}
    (ok : xs.mapM apply = some ys) {x : α} (mem : x ∈ xs) :
    ∃ y ∈ ys, apply x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b,mapped,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,rest,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    rcases List.mem_cons.mp mem with rfl | inside
    · exact ⟨b,by simp,mapped⟩
    · obtain ⟨y,listed,eq⟩ := ih rest inside
      exact ⟨y,List.mem_cons_of_mem _ listed,eq⟩

theorem Job.prepared {j : Job} {t : Task} (ok : j.prepare = some t) :
    t.name = j.name ∧ (instantiations j.domains).mapM j.run = some t.rows := by
  obtain ⟨_,done,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨rfl,done⟩

theorem Job.row_origin {j : Job} {t : Task} (ok : j.prepare = some t) {r : Row}
    (listed : r ∈ t.rows) :
    Chosen j.domains r.inputs ∧ j.apply r.inputs = some (r.actual,r.expected) := by
  obtain ⟨inputs,mem,eq⟩ := (mapM_values (prepared ok).2 _).mp listed
  obtain ⟨⟨a,b⟩,done,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨instantiations_iff.mp mem,done⟩

theorem Job.prepared_iff {j : Job} {t : Task} (ok : j.prepare = some t) :
    t.Holds ↔ j.Holds := by
  constructor
  · intro valid inputs chosen
    obtain ⟨r,listed,done⟩ := mapM_inputs (prepared ok).2 (instantiations_iff.mpr chosen)
    obtain ⟨⟨a,b⟩,eq,rfl⟩ := Option.map_eq_some_iff.mp done
    exact ⟨a,b,eq,valid _ listed⟩
  · intro valid row listed
    obtain ⟨chosen,eq⟩ := row_origin ok listed
    obtain ⟨a,b,done,equal⟩ := valid _ chosen
    rw [eq] at done
    cases done
    exact equal


theorem product_count (ds : List Ty) :
    (instantiations ds).length = 2 ^ ds.flatten.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have count (xs : List Ty) : (xs.flatMap (fun t => (instantiations ds).map (t :: ·))).length =
        xs.length * (instantiations ds).length := by
      induction xs with
      | nil => simp
      | cons x xs h =>
        rw [List.flatMap_cons,List.length_append,List.length_map,h,List.length_cons,
          Nat.succ_mul,Nat.add_comm]
    rw [instantiations,count,values,List.length_map,subsets_count,ih,
      List.flatten_cons,List.length_append,Nat.pow_add]

theorem mapped_eq {α β γ : Type} {fn : α → Option β} {xs : List α} {ys : List β}
    (ok : xs.mapM fn = some ys) (inValue : α → γ) (outValue : β → γ)
    (step : ∀ a b, fn a = some b → outValue b = inValue a) :
    ys.map outValue = xs.map inValue := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨bs,rest,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    simp [step a b hit,ih rest]

theorem Job.inputs {j : Job} {t : Task} (ok : j.prepare = some t) :
    t.rows.map Row.inputs = instantiations j.domains := by
  have eq := mapped_eq (prepared ok).2 id Row.inputs (by
    intro xs row done
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp done
    rfl)
  simpa using eq

theorem Job.count {j : Job} {t : Task} (ok : j.prepare = some t) :
    t.rows.length = 2 ^ j.domains.flatten.length := by
  rw [← List.length_map (f := Row.inputs),inputs ok,product_count]

end Source.TypeLevel


namespace Source.TypeLevel

/- Property names are UTF-16 strings. An object union admits only
   keys common to every alternative. Indexed access collects property
   values across all combinations of record and key, rejecting a missing
   property even when other branches can supply it. -/

def fieldNames (fields : Fields) : List Text := fields.map Property.key

def commonKeys (rows : List Fields) : List Text :=
  ((rows.flatMap fieldNames).filter fun k =>
    rows.all fun fields => (fieldNames fields).contains k).eraseDups

theorem commonKeys_iff {rows : List Fields} {k : Text} (nonempty : rows ≠ []) :
    k ∈ commonKeys rows ↔ ∀ fields ∈ rows, ∃ prop ∈ fields, prop.key = k := by
  simp only [commonKeys,List.mem_eraseDups,List.mem_filter,List.mem_flatMap,List.all_eq_true,
    List.contains_iff_mem,fieldNames,List.mem_map]
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  obtain ⟨x,mem⟩ := List.exists_mem_of_ne_nil rows nonempty
  exact ⟨x,mem,h x mem⟩

def asFields : Part → Option Fields
  | .record fields => some fields
  | _ => none

def asKey : Part → Option Text
  | .scalar (.str k) => some k
  | _ => none

theorem fields_origin {src : Ty} {rows : List Fields} {fields : Fields}
    (ok : src.mapM asFields = some rows) :
    fields ∈ rows ↔ .record fields ∈ src := by
  rw [mapM_values ok]
  constructor
  · rintro ⟨part,mem,eq⟩
    cases part <;> cases eq
    exact mem
  · exact fun mem => ⟨_,mem,rfl⟩

theorem key_origin {src : Ty} {keys : List Text} {k : Text}
    (ok : src.mapM asKey = some keys) :
    k ∈ keys ↔ .scalar (.str k) ∈ src := by
  rw [mapM_values ok]
  constructor
  · rintro ⟨part,mem,eq⟩
    cases part with
    | scalar a => cases a <;> cases eq; exact mem
    | record | array | tuple => contradiction
  · exact fun mem => ⟨_,mem,rfl⟩

def keysOf (src : Ty) : Option Ty := do
  if src.isEmpty then return [.scalar .string,.scalar .number,.scalar .symbol]
  if src == [.scalar .unknown] then return []
  return strings (commonKeys (← src.mapM asFields))

theorem keyof_never :
    keysOf [] = some [.scalar .string,.scalar .number,.scalar .symbol] := rfl

theorem keyof_unknown : keysOf [.scalar .unknown] = some [] := rfl

theorem keyof_exact {src out : Ty} {k : Text} (nonempty : src ≠ [])
    (ordinary : src ≠ [.scalar .unknown]) (ok : keysOf src = some out) :
    Admits out (.scalar (.str k)) ↔
      ∀ fields, .record fields ∈ src → ∃ prop ∈ fields, prop.key = k := by
  simp only [keysOf,List.isEmpty_iff,nonempty,beq_iff_eq,ordinary,ite_false] at ok
  obtain ⟨rows,done,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  obtain ⟨part,mem⟩ := List.exists_mem_of_ne_nil src nonempty
  obtain ⟨row,inside,_⟩ := mapM_inputs done mem
  rw [strings_iff,commonKeys_iff (List.ne_nil_of_mem inside)]
  simp only [fields_origin done]

def fieldValues (fields : Fields) (k : Text) : Option Slot :=
  if (fieldNames fields).contains k then
    some ((fields.filter fun prop => prop.key == k).flatMap Property.read)
  else none

theorem field_present {fields : Fields} {k : Text} :
    (fieldValues fields k).isSome = true ↔ ∃ prop ∈ fields, prop.key = k := by
  simp [fieldValues,fieldNames]

theorem field_member {fields : Fields} {k : Text} {values : Slot} {a : Atom}
    (ok : fieldValues fields k = some values) :
    a ∈ values ↔ ∃ prop ∈ fields, prop.key = k ∧ a ∈ prop.read := by
  unfold fieldValues at ok
  split at ok
  · cases ok
    simp [and_assoc]
  · contradiction

def selection (rows : List Fields) (keys : List Text) : List (Fields × Text) :=
  rows.flatMap fun fields => keys.map (fields,·)

theorem selection_iff {rows : List Fields} {keys : List Text} {fields : Fields} {k : Text} :
    (fields,k) ∈ selection rows keys ↔ fields ∈ rows ∧ k ∈ keys := by
  simp [selection]

def indexed (src ks : Ty) : Option Ty := do
  if src.isEmpty || ks.isEmpty then return []
  let rows ← src.mapM asFields
  let keys ← ks.mapM asKey
  let slots ← (selection rows keys).mapM (fun pair => fieldValues pair.1 pair.2)
  return normalize (slots.flatten.map Part.scalar)

theorem index_never (src : Ty) : indexed src [] = some [] := by simp [indexed]
theorem never_index (ks : Ty) : indexed [] ks = some [] := by simp [indexed]

theorem indexed_exact {src ks out : Ty} {q : Part} (ok : indexed src ks = some out) :
    Admits out q ↔ ∃ fields, .record fields ∈ src ∧ ∃ k, .scalar (.str k) ∈ ks ∧
      ∃ prop ∈ fields, prop.key = k ∧ ∃ a ∈ prop.read, q.fits (.scalar a) = true := by
  by_cases empty : src = [] ∨ ks = []
  · rcases empty with rfl | rfl <;> simp [index_never,never_index] at ok <;> simp [Admits,ok]
  simp only [indexed,Bool.or_eq_true,List.isEmpty_iff,empty,ite_false] at ok
  obtain ⟨rows,records,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨keys,names,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨slots,values,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  rw [normalize_exact _ q]
  constructor
  · rintro ⟨_,inside,fit⟩
    obtain ⟨a,listed,rfl⟩ := List.mem_map.mp inside
    obtain ⟨slot,found,mem⟩ := List.mem_flatten.mp listed
    obtain ⟨⟨fields,k⟩,selected,load⟩ := (mapM_values values _).mp found
    obtain ⟨row,key⟩ := selection_iff.mp selected
    obtain ⟨prop,here,matchKey,memberOf⟩ := (field_member load).mp mem
    exact ⟨fields,(fields_origin records).mp row,k,(key_origin names).mp key,
      prop,here,matchKey,a,memberOf,fit⟩
  · rintro ⟨fields,inside,k,listed,prop,found,matchKey,a,mem,fit⟩
    have pair := selection_iff.mpr ⟨(fields_origin records).mpr inside,(key_origin names).mpr listed⟩
    obtain ⟨slot,here,load⟩ := mapM_inputs values pair
    have chosen := field_member (a := a) load |>.mpr ⟨prop,found,matchKey,mem⟩
    exact ⟨_,List.mem_map_of_mem (List.mem_flatten.mpr ⟨slot,here,chosen⟩),fit⟩

structure PropertyExpr where
  key : Text
  readonly : Bool
  optional : Bool
  body : Code

def PropertyExpr.eval (env : Env) (p : PropertyExpr) : Option Property := do
  return ⟨p.key,p.readonly,p.optional,← slot (← p.body.eval env)⟩

def Code.record (properties : List PropertyExpr) : Code where
  eval env := do
    return [.record (← properties.mapM (PropertyExpr.eval env))]

def Code.keys (x : Code) : Code where
  eval env := do keysOf (← x.eval env)

def Code.access (x keys : Code) : Code where
  eval env := do indexed (← x.eval env) (← keys.eval env)


theorem indexed_present {src ks out : Ty} {fields : Fields} {k : Text}
    (ok : indexed src ks = some out) (row : .record fields ∈ src)
    (key : .scalar (.str k) ∈ ks) : ∃ prop ∈ fields, prop.key = k := by
  have nonempty := List.ne_nil_of_mem row
  have nonemptyKeys := List.ne_nil_of_mem key
  simp only [indexed,Bool.or_eq_true,List.isEmpty_iff,nonempty,nonemptyKeys,
    or_self,ite_false] at ok
  obtain ⟨rows,records,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨keys,names,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨slots,values,_⟩ := Option.bind_eq_some_iff.mp ok
  have pair := selection_iff.mpr ⟨(fields_origin records).mpr row,(key_origin names).mpr key⟩
  obtain ⟨_,_,load⟩ := mapM_inputs values pair
  exact field_present.mp (Option.isSome_iff_exists.mpr ⟨_,load⟩)

theorem strings_mem {names : List Text} {k : Text} :
    .scalar (.str k) ∈ strings names ↔ k ∈ names := by
  constructor
  · intro h
    obtain ⟨v,mem,eq⟩ := List.mem_map.mp (normalized_member h)
    cases eq
    exact mem
  · intro mem
    have noTop : .scalar .unknown ∉ names.map (fun s => Part.scalar (.str s)) := by simp
    simp [strings,normalize,noTop,Part.parent,Atom.parent,mem]

theorem keyof_member {src keys : Ty} {k : Text} (nonempty : src ≠ [])
    (ordinary : src ≠ [.scalar .unknown]) (ok : keysOf src = some keys) :
    .scalar (.str k) ∈ keys ↔
      ∀ fields, .record fields ∈ src → ∃ prop ∈ fields, prop.key = k := by
  rw [← keyof_exact nonempty ordinary ok]
  simp only [keysOf,List.isEmpty_iff,nonempty,beq_iff_eq,ordinary,ite_false] at ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  rw [strings_mem,strings_iff]

-- T[keyof T] observes only properties present in every constituent.
-- Values of a common property may differ among them.
theorem values_exact {src keys out : Ty} {q : Part}
    (names : keysOf src = some keys) (ok : indexed src keys = some out) :
    Admits out q ↔ ∃ fields, .record fields ∈ src ∧ ∃ prop ∈ fields,
      (∀ other, .record other ∈ src → ∃ field ∈ other, field.key = prop.key) ∧
      ∃ a ∈ prop.read, q.fits (.scalar a) = true := by
  rw [indexed_exact ok]
  have key {fields : Fields} (mem : .record fields ∈ src) (k : Text) :=
    keyof_member (k := k) (List.ne_nil_of_mem mem) (by rintro rfl; simp at mem) names
  constructor
  · rintro ⟨fields,mem,k,selected,prop,inside,rfl,valid⟩
    exact ⟨fields,mem,prop,inside,(key mem _).mp selected,valid⟩
  · rintro ⟨fields,mem,prop,inside,shared,valid⟩
    exact ⟨fields,mem,_,(key mem _).mpr shared,prop,inside,rfl,valid⟩

end Source.TypeLevel


namespace Source.TypeLevel

/- Mapped types over keyof a naked parameter act separately on each
   object alternative. The bound variable takes one string key at a time.
   A closed source instead maps the intersection of keys once. Reject
   closed unions when their shared property modifiers disagree. -/

namespace Mapping

inductive Change where
  | keep | add | remove
  deriving DecidableEq, Repr

def Change.apply : Change → Bool → Bool
  | .keep, old => old
  | .add, _ => true
  | .remove, _ => false

structure Label where
  key : Text
  readonly : Bool
  optional : Bool
  deriving DecidableEq, Repr

def label (p : Property) : Label := ⟨p.key,p.readonly,p.optional⟩

structure Rules where
  readonly : Change
  optional : Change
  deriving DecidableEq, Repr

def Rules.transform (rules : Rules) (src : Label) (values : Slot) : Property :=
  let next := if src.optional && rules.optional == .remove then values.filter (· != .undef)
    else values
  ⟨src.key,rules.readonly.apply src.readonly,rules.optional.apply src.optional,next⟩

theorem retained (src : Label) (values : Slot) :
    (Rules.mk .keep .keep).transform src values =
      ⟨src.key,src.readonly,src.optional,values⟩ := by
  simp [Rules.transform,Change.apply]

theorem made_readonly (change : Change) (src : Label) (values : Slot) :
    ((Rules.mk .add change).transform src values).readonly = true := rfl

theorem made_mutable (change : Change) (src : Label) (values : Slot) :
    ((Rules.mk .remove change).transform src values).readonly = false := rfl

theorem optional_read (change : Change) (src : Label) (values : Slot) :
    ((Rules.mk change .add).transform src values).read = values ++ [.undef] := by
  simp [Property.read,Rules.transform,Change.apply]

theorem required_read (change : Change) (src : Label) (values : Slot) :
    ((Rules.mk change .remove).transform src values).read =
      if src.optional then values.filter (· != .undef) else values := by
  simp [Property.read,Rules.transform,Change.apply]

def pick (k : Text) (fields : Fields) : Option Label :=
  (fields.find? fun p => p.key == k).map label

def shared (rows : List Fields) (k : Text) : Option Label := do
  let first :: others ← rows.mapM (pick k) | none
  _root_.guard (others.all (· == first))
  return first

theorem shared_all {rows : List Fields} {k : Text} {s : Label}
    (ok : shared rows k = some s) {fields : Fields} (mem : fields ∈ rows) :
    s.key = k ∧ ∃ p ∈ fields, label p = s := by
  obtain ⟨labels,done,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases labels with
  | nil => contradiction
  | cons head tail =>
    obtain ⟨_,same,eq⟩ := Option.bind_eq_some_iff.mp eq
    have sameHead : head = s := Option.some.inj eq
    subst s
    have all : ∀ v ∈ tail, v = head := by simpa [_root_.guard,failure] using same
    obtain ⟨v,listed,hit⟩ := mapM_inputs done mem
    have ident : v = head := (List.mem_cons.mp listed).elim id (all v)
    subst v
    obtain ⟨p,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨eq_of_beq (List.find?_some (p := fun q : Property => q.key == k) found),
      p,List.mem_of_find?_eq_some found,rfl⟩

structure Mapper where
  rules : Rules
  binder : Name
  value : Code

def Mapper.one (m : Mapper) (env : Env) (item : Label) : Option Property := do
  let result ← m.value.eval ((m.binder,[.scalar (.str item.key)]) :: env)
  return m.rules.transform item (← slot result)

def Mapper.members (m : Mapper) (env : Env) (labels : List Label) : Option Fields :=
  labels.mapM (m.one env)

theorem Mapper.one_iff {m : Mapper} {env : Env} {item : Label} {p : Property} :
    m.one env item = some p ↔ ∃ result values,
      m.value.eval ((m.binder,[.scalar (.str item.key)]) :: env) = some result ∧
      slot result = some values ∧ m.rules.transform item values = p := by
  constructor
  · intro ok
    obtain ⟨result,done,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨values,selected,eq⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨result,values,done,selected,Option.some.inj eq⟩
  · rintro ⟨result,values,done,selected,rfl⟩
    simp [one,done,selected]

theorem Mapper.members_iff {m : Mapper} {env : Env} {labels : List Label} {fields : Fields}
    (ok : m.members env labels = some fields) {p : Property} :
    p ∈ fields ↔ ∃ item ∈ labels, m.one env item = some p := by
  exact mapM_values ok p

theorem Mapper.keys {m : Mapper} {env : Env} {labels : List Label} {fields : Fields}
    (ok : m.members env labels = some fields) : fieldNames fields = labels.map Label.key := by
  refine mapped_eq ok _ _ ?_
  intro item p hit
  obtain ⟨_,_,_,_,rfl⟩ := Mapper.one_iff.mp hit
  rfl

structure Builder where
  members : Env → List Label → Option Fields

def Mapper.builder (m : Mapper) : Builder := ⟨m.members⟩

def Builder.branch (m : Builder) (env : Env) (name : Name) (source : Part) : Option Part := do
  let fields ← asFields source
  return .record (← m.members ((name,[source]) :: env) (fields.map label))

def Builder.homomorphic (m : Builder) (env : Env) (name : Name) (input : Ty) : Option Ty :=
  (input.mapM (m.branch env name)).map normalize

theorem Builder.distributes {m : Builder} {env : Env} {name : Name} {input out : Ty}
    (ok : m.homomorphic env name input = some out) (q : Part) :
    Admits out q ↔ ∃ fields, .record fields ∈ input ∧ ∃ mapped,
      m.members ((name,[.record fields]) :: env) (fields.map label) = some mapped ∧
      q.fits (.record mapped) = true := by
  obtain ⟨parts,done,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [normalize_exact _ q]
  constructor
  · rintro ⟨part,inside,fit⟩
    obtain ⟨source,mem,hit⟩ := (mapM_values done _).mp inside
    obtain ⟨fields,found,hit⟩ := Option.bind_eq_some_iff.mp hit
    have eq : source = .record fields := by cases source <;> cases found; rfl
    subst source
    obtain ⟨mapped,selected,hit⟩ := Option.bind_eq_some_iff.mp hit
    cases hit
    exact ⟨fields,mem,mapped,selected,fit⟩
  · rintro ⟨fields,mem,mapped,selected,fit⟩
    exact ⟨_,(mapM_values done _).mpr
      ⟨_,mem,by simp [branch,asFields,selected]⟩,fit⟩

theorem Builder.never (m : Builder) (env : Env) (name : Name) :
    m.homomorphic env name [] = some [] := rfl

def Builder.concrete (m : Builder) (env : Env) (input : Ty) : Option Fields := do
  let rows ← input.mapM asFields
  _root_.guard (!rows.isEmpty)
  let labels ← (commonKeys rows).mapM (shared rows)
  m.members env labels

abbrev Mapper.branch (m : Mapper) := m.builder.branch
abbrev Mapper.homomorphic (m : Mapper) := m.builder.homomorphic
abbrev Mapper.concrete (m : Mapper) := m.builder.concrete

theorem Mapper.distributes {m : Mapper} {env : Env} {name : Name} {input out : Ty}
    (ok : m.homomorphic env name input = some out) (q : Part) :
    Admits out q ↔ ∃ fields, .record fields ∈ input ∧ ∃ mapped,
      m.members ((name,[.record fields]) :: env) (fields.map label) = some mapped ∧
      q.fits (.record mapped) = true := Builder.distributes ok q

theorem Mapper.never (m : Mapper) (env : Env) (name : Name) :
    m.homomorphic env name [] = some [] := rfl

theorem Mapper.concrete_keys {m : Mapper} {env : Env} {input : Ty} {fields : Fields}
    (ok : m.concrete env input = some fields) :
    ∃ rows, input.mapM asFields = some rows ∧ fieldNames fields = commonKeys rows := by
  obtain ⟨rows,records,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,guarded,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨labels,sharedFields,done⟩ := Option.bind_eq_some_iff.mp ok
  have notNil : rows ≠ [] := by simpa [_root_.guard,failure] using guarded
  obtain ⟨row,inside⟩ := List.exists_mem_of_ne_nil rows notNil
  refine ⟨rows,records,?_⟩
  rw [Mapper.keys (m := m) done]
  have eq := mapped_eq sharedFields id Label.key (fun _ _ same => (shared_all same inside).1)
  simpa using eq

inductive Domain where
  | parameter (name : Name)
  | closed (source : Code)
  | literals (names : List Text)

def Builder.code (m : Builder) (domain : Domain) : Code where
  eval env := do
    match domain with
    | .parameter name => m.homomorphic env name (← env.lookup name)
    | .closed source => return [.record (← m.concrete env (← source.eval env))]
    | .literals names =>
      let labels := names.eraseDups.map fun key => Label.mk key false false
      return [.record (← m.members env labels)]

abbrev Mapper.code (m : Mapper) := m.builder.code

end Mapping

end Source.TypeLevel


namespace Source.TypeLevel

-- Only identities on finite unions of string literals are admitted for
-- K & string. A nonstring operand is outside this intersection rule.
def Code.intersectString (source : Code) : Code where
  eval env := do
    let t ← source.eval env
    let _ ← t.mapM asKey
    return t

theorem intersect_string_exact {source : Code} {env : Env} {out : Ty}
    (ok : source.intersectString.eval env = some out) :
    source.eval env = some out ∧ ∀ x ∈ out, ∃ k, x = .scalar (.str k) := by
  obtain ⟨_,sourceOk,eq⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,keys,eq⟩ := Option.bind_eq_some_iff.mp eq
  cases eq
  refine ⟨sourceOk,?_⟩
  intro x mem
  obtain ⟨k,_,hit⟩ := mapM_inputs keys mem
  cases x with
  | scalar a => cases a <;> cases hit; exact ⟨_,rfl⟩
  | record | array | tuple => contradiction

namespace Mapping

/- Each source key can produce zero, one or several names. A never
   drops the key. For a collision, evaluate the value expression once
   at the union of *all original keys*. When source modifiers disagree,
   decline the operation rather than selecting an order-dependent one. -/

structure Route where
  source : Label
  targets : List Text
  deriving DecidableEq, Repr

structure Remapper where
  mapper : Mapper
  name : Code

def Remapper.route (r : Remapper) (env : Env) (src : Label) : Option Route := do
  let out ← r.name.eval ((r.mapper.binder,[.scalar (.str src.key)]) :: env)
  return ⟨src,← out.mapM asKey⟩

theorem Remapper.route_target {r : Remapper} {env : Env} {src : Label} {route : Route}
    (ok : r.route env src = some route) :
    route.source = src ∧ ∃ out, r.name.eval ((r.mapper.binder,[.scalar (.str src.key)]) :: env) =
      some out ∧ ∀ k, k ∈ route.targets ↔ .scalar (.str k) ∈ out := by
  obtain ⟨out,eval,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨names,keys,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact ⟨rfl,out,eval,fun _ => key_origin keys⟩

theorem Remapper.drops {r : Remapper} {env : Env} {src : Label}
    (never : r.name.eval ((r.mapper.binder,[.scalar (.str src.key)]) :: env) = some []) :
    r.route env src = some ⟨src,[]⟩ := by simp [route,never]

def destinations (routes : List Route) : List Text := (routes.flatMap Route.targets).eraseDups

def origins (routes : List Route) (k : Text) : List Label :=
  (routes.filter fun item => item.targets.contains k).map Route.source

theorem destinations_iff {routes : List Route} {k : Text} :
    k ∈ destinations routes ↔ ∃ item ∈ routes, k ∈ item.targets := by
  simp [destinations]

theorem origins_iff {routes : List Route} {k : Text} {src : Label} :
    src ∈ origins routes k ↔ ∃ item ∈ routes, k ∈ item.targets ∧ item.source = src := by
  simp [origins,and_assoc]

theorem Remapper.origins_exact {r : Remapper} {env : Env} {labels : List Label}
    {routes : List Route} {k : Text} {src : Label}
    (ok : labels.mapM (r.route env) = some routes) :
    src ∈ origins routes k ↔ src ∈ labels ∧
      ∃ out, r.name.eval ((r.mapper.binder,[.scalar (.str src.key)]) :: env) = some out ∧
        .scalar (.str k) ∈ out := by
  rw [origins_iff]
  constructor
  · rintro ⟨item,inside,hit,rfl⟩
    obtain ⟨label,source,done⟩ := (mapM_values ok item).mp inside
    obtain ⟨same,out,eq,mem⟩ := route_target done
    rw [same]
    exact ⟨source,out,eq,(mem _).mp hit⟩
  · rintro ⟨inside,out,eq,mem⟩
    obtain ⟨item,source,done⟩ := mapM_inputs ok inside
    obtain ⟨same,_,valid,listed⟩ := route_target done
    rw [eq] at valid
    cases valid
    exact ⟨item,source,(listed _).mpr mem,same⟩

def sameModifiers (x y : Label) := x.readonly == y.readonly && x.optional == y.optional

def Remapper.merge (r : Remapper) (env : Env) (routes : List Route) (k : Text) :
    Option Property := do
  let sources := origins routes k
  let first :: tail := sources | none
  _root_.guard (tail.all (sameModifiers first))
  let keys := strings (sources.map Label.key)
  let value ← r.mapper.value.eval ((r.mapper.binder,keys) :: env)
  return r.mapper.rules.transform {first with key := k} (← slot value)

theorem Remapper.merge_exact {r : Remapper} {env : Env} {routes : List Route}
    {k : Text} {p : Property} (ok : r.merge env routes k = some p) :
    p.key = k ∧ ∃ first ∈ origins routes k,
      (∀ other ∈ origins routes k, first.readonly = other.readonly ∧ first.optional = other.optional) ∧
      ∃ value values, r.mapper.value.eval ((r.mapper.binder,strings ((origins routes k).map Label.key)) :: env) =
        some value ∧ slot value = some values ∧
        r.mapper.rules.transform {first with key := k} values = p := by
  unfold merge at ok
  generalize origins routes k = sources at ok ⊢
  cases sources with
  | nil => contradiction
  | cons first more =>
    obtain ⟨_,gate,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨value,eval,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨values,selected,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    have all : ∀ x ∈ more, first.readonly = x.readonly ∧ first.optional = x.optional := by
      simpa [_root_.guard,failure,sameModifiers] using gate
    exact ⟨rfl,first,List.mem_cons_self,by simpa using all,value,values,eval,selected,rfl⟩

def Remapper.members (r : Remapper) (env : Env) (labels : List Label) : Option Fields := do
  let routes ← labels.mapM (r.route env)
  _root_.guard ((routes.flatMap Route.targets).length ≤ 512)
  (destinations routes).mapM (r.merge env routes)

theorem Remapper.keys {r : Remapper} {env : Env} {labels : List Label} {fields : Fields}
    (ok : r.members env labels = some fields) :
    ∃ routes, labels.mapM (r.route env) = some routes ∧
      fieldNames fields = destinations routes ∧
      ∀ p ∈ fields, r.merge env routes p.key = some p := by
  obtain ⟨routes,plan,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp ok
  have eq := mapped_eq done id Property.key (fun _ _ hit => (merge_exact hit).1)
  refine ⟨routes,plan,by simpa [fieldNames] using eq,?_⟩
  intro p mem
  obtain ⟨k,_,hit⟩ := (mapM_values done p).mp mem
  rw [(merge_exact hit).1]
  exact hit

theorem Remapper.covers {r : Remapper} {env : Env} {labels : List Label} {fields : Fields}
    (ok : r.members env labels = some fields) (k : Text) :
    k ∈ fieldNames fields ↔ ∃ src ∈ labels, ∃ out,
      r.name.eval ((r.mapper.binder,[.scalar (.str src.key)]) :: env) = some out ∧
        .scalar (.str k) ∈ out := by
  obtain ⟨routes,plan,eq,_⟩ := keys ok
  rw [eq,destinations_iff]
  constructor
  · rintro ⟨item,inside,hit⟩
    have origin : item.source ∈ origins routes k := origins_iff.mpr ⟨item,inside,hit,rfl⟩
    exact ⟨_,(origins_exact plan).mp origin⟩
  · rintro ⟨src,inside,out,done,hit⟩
    obtain ⟨item,mem,kIn,_⟩ := origins_iff.mp ((origins_exact plan).mpr ⟨inside,out,done,hit⟩)
    exact ⟨item,mem,kIn⟩

private theorem dedup_distinct (keys : List Text) : keys.eraseDups.Nodup := by
  cases keys with
  | nil => exact List.nodup_nil
  | cons key tail =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,dedup_distinct _⟩
termination_by keys.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem Remapper.distinct {r : Remapper} {env : Env} {labels : List Label} {fields : Fields}
    (ok : r.members env labels = some fields) : (fieldNames fields).Nodup := by
  obtain ⟨routes,_,eq,_⟩ := keys ok
  rw [eq]
  exact dedup_distinct _

def Remapper.builder (r : Remapper) : Builder := ⟨r.members⟩

end Mapping

end Source.TypeLevel


namespace Source.TypeLevel

/- Witnesses carry printable source spelling, but counterexample proofs
   additionally exhibit the original types and a rejected constituent. -/
def hex (n : Nat) := if n < 10 then n + 48 else n + 55

def quoteUnit (u : UInt16) : List Nat :=
  let c := u.toNat
  if c == 34 || c == 92 then [92,c] else
  if 32 ≤ c && c < 127 then [c] else
    [92,117,hex (c / 4096),hex (c / 256 % 16),hex (c / 16 % 16),hex (c % 16)]

def Atom.render : Atom → List Nat
  | .unknown => letters "unknown"
  | .string => letters "string"
  | .number => letters "number"
  | .bigint => letters "bigint"
  | .symbol => letters "symbol"
  | .null => letters "null"
  | .undef => letters "undefined"
  | .flag b => letters (toString b)
  | .str s => 34 :: (s.flatMap quoteUnit ++ [34])
  | .num n => letters (toString n)
  | .big n => letters (toString n) ++ [110]

def renderUnion (xs : List (List Nat)) : List Nat :=
  if xs.isEmpty then letters "never" else List.intercalate (letters " | ") xs

def renderSlot (xs : Slot) := renderUnion (xs.map Atom.render)

def Property.render (p : Property) : List Nat :=
  (if p.readonly then letters "readonly " else []) ++ (Atom.str p.key).render ++
    (if p.optional then [63,58,32] else [58,32]) ++ renderSlot p.values

def Part.render : Part → List Nat
  | .scalar a => a.render
  | .record [] => [123,125]
  | .record fields => [123,32] ++ List.intercalate [59,32] (fields.map Property.render) ++ [32,125]
  | .array readonly s =>
    let atom := renderSlot s
    let inner := if s.length > 1 then [40] ++ atom ++ [41] else atom
    (if readonly then letters "readonly " else []) ++ inner ++ [91,93]
  | .tuple readonly slots =>
    (if readonly then letters "readonly " else []) ++
      [91] ++ List.intercalate [44,32] (slots.map renderSlot) ++ [93]

def render (t : Ty) := renderUnion (t.map Part.render)

structure Witness where
  name : Name
  inputs : List (List Nat)
  returned : List Nat
  wanted : List Nat
  reverse : Bool
  offending : List Nat
  deriving DecidableEq, Repr

def Row.witness (name : Name) (r : Row) (d : Difference) : Witness :=
  ⟨name,r.inputs.map render,render r.actual,render r.expected,d.reverse,d.offending.render⟩

def Row.failure (name : Name) (r : Row) : Option Witness :=
  (Direct.difference r.actual r.expected).map (r.witness name)

def Task.failure (t : Task) : Option Witness := t.rows.findSome? (Row.failure t.name)

def Job.Refutes (j : Job) (w : Witness) : Prop :=
  ∃ r : Row, ∃ d : Difference, Chosen j.domains r.inputs ∧
    j.apply r.inputs = some (r.actual,r.expected) ∧
    Direct.Separates r.actual r.expected d ∧ r.witness j.name d = w

theorem Job.Refutes.invalid {j : Job} {w : Witness} (bad : j.Refutes w) : ¬j.Holds := by
  rintro valid
  obtain ⟨r,d,chosen,done,diff,_⟩ := bad
  obtain ⟨a,b,eq,fits⟩ := valid _ chosen
  rw [done] at eq
  cases eq
  exact diff.refutes fits

theorem Task.failure_none {t : Task} : t.failure = none ↔ t.Holds := by
  simp [failure,List.findSome?_eq_none_iff,Holds,Row.failure,Direct.difference_none]

theorem Task.failure_some {t : Task} {j : Job} {w : Witness}
    (ok : j.prepare = some t) (bad : t.failure = some w) : j.Refutes w := by
  obtain ⟨before,r,after,split,hit,_⟩ := List.findSome?_eq_some_iff.mp bad
  obtain ⟨d,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨chosen,eq⟩ := j.row_origin ok (r := r) (by simp [split])
  exact ⟨r,d,chosen,eq,Direct.difference_some found,by rw [(Job.prepared ok).1]⟩

end Source.TypeLevel
