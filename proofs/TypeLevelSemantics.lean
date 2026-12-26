import TypeLevelTypes


namespace Source.TypeLevel

/- Template substitutions are finite literal unions. The domain consists
   of UTF-16 code unit sequences, including isolated surrogates. Numbers
   read from source are exact safe integers, whose template spelling is
   decimal. Bigint interpolation omits the literal's trailing n. -/

def textUnits (s : String) : Text := (letters s).flatMap codeUnits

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
  | .scalar _ => none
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
  | .scalar _ => none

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
  | _ => false

def Part.isTuple : Part → Bool
  | .tuple _ _ => true
  | _ => false

def comparable (src dst : Ty) : Bool :=
  dst.length ≤ 1 || !dst.any Part.isTuple || !src.any Part.canSplit || assignable src dst

def comparablePair (a b : Ty) : Bool := comparable a b && comparable b a

def Code.template (initial : Text) (holes : List (Code × Text)) : Code where
  eval env := do
    let pieces ← holes.mapM fun (arg,last) => do
      let values ← arg.eval env
      return (← values.mapM spelling,last)
    expandTemplate initial pieces

namespace TuplePattern

def bindings (p : TuplePattern) (rows : List Slice) : Env :=
  p.names.map fun x => (x,p.inferred x rows)

def matchTuple (p : TuplePattern) (input : Ty) : Option Env :=
  (input.mapM p.inspect).map p.bindings

theorem lookup_bindings {p : TuplePattern} {rows : List Slice} {x : Name}
    (env : Env) (mem : x ∈ p.names) :
    (p.bindings rows ++ env).lookup x = some (p.inferred x rows) := by
  unfold bindings
  generalize p.names = names at mem ⊢
  induction names with
  | nil => contradiction
  | cons y ys ih =>
    by_cases eq : x = y
    · simp [eq]
    · simp [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,ih ((List.mem_cons.mp mem).resolve_left eq)]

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

inductive Pattern where
  | ordinary (rhs : Code)
  | elements (readonly : Bool) (binder : Name)
  | whole (binder : Name)
  | template (before after : Text) (binder : Name)
  | tuple (p : TuplePattern)

def Pattern.binders : Pattern → List Name
  | .ordinary _ => []
  | .tuple p => p.names
  | .elements _ x | .whole x | .template _ _ x => [x]

def Pattern.choose (env : Env) (input : Ty) (yes no : Code) : Pattern → Option Ty
  | .ordinary rhs => do
    let target ← rhs.eval env
    _root_.guard (comparable input target)
    if assignable input target then yes.eval env else no.eval env
  | .elements readonly binder =>
    match inferElements readonly input with
    | none => no.eval env
    | some value => yes.eval ((binder,value) :: env)
  | .whole binder => yes.eval ((binder,input) :: env)
  | .tuple p =>
    match p.matchTuple input with
    | none => no.eval env
    | some localEnv => yes.eval (localEnv ++ env)
  | .template before after binder =>
    match inferTemplate before after input with
    | none => no.eval env
    | some value => yes.eval ((binder,value) :: env)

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

structure Parameter where
  name : Name
  bound : Option Ty

structure Definition where
  name : Name
  params : List Parameter
  body : Code

abbrev Table := List Definition

def Parameter.allows (p : Parameter) (t : Ty) :=
  p.bound.all fun constraint => comparable t constraint && assignable t constraint

def Definition.apply (d : Definition) (values : List Ty) : Option Ty := do
  _root_.guard (d.params.length == values.length)
  _root_.guard ((d.params.zip values).all fun arg => arg.1.allows arg.2)
  d.body.eval ((d.params.map Parameter.name).zip values)

def Code.call (d : Definition) (arguments : List Code) : Code where
  eval env := do d.apply (← arguments.mapM (·.eval env))

theorem applies_iff {d : Definition} {values : List Ty} {out : Ty} :
    d.apply values = some out ↔ d.params.length = values.length ∧
      (∀ p ∈ d.params.zip values, ∀ constraint, p.1.bound = some constraint →
        comparable p.2 constraint = true ∧ Subtype p.2 constraint) ∧
      d.body.eval ((d.params.map Parameter.name).zip values) = some out := by
  have pair : ((d.params.zip values).all fun arg => arg.1.allows arg.2) = true ↔
      (∀ p ∈ d.params.zip values, ∀ constraint, p.1.bound = some constraint →
        comparable p.2 constraint = true ∧ Subtype p.2 constraint) := by
    simp [Parameter.allows,Option.all_eq_true,List.all_eq_true,assignable_iff]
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
    | array | tuple => contradiction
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
  ∀ xs, Chosen j.domains xs → ∃ a b, j.apply xs = some (a,b) ∧ Equivalent a b

structure Row where
  inputs : List Ty
  actual : Ty
  expected : Ty
  deriving DecidableEq, Repr

structure Task where
  name : Name
  rows : List Row
  deriving DecidableEq, Repr

def Task.Holds (t : Task) := ∀ row ∈ t.rows, Equivalent row.actual row.expected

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

def Part.render : Part → List Nat
  | .scalar a => a.render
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
  (difference r.actual r.expected).map (r.witness name)

def Task.failure (t : Task) : Option Witness := t.rows.findSome? (Row.failure t.name)

def Job.Refutes (j : Job) (w : Witness) : Prop :=
  ∃ r : Row, ∃ d : Difference, Chosen j.domains r.inputs ∧
    j.apply r.inputs = some (r.actual,r.expected) ∧
    Separates r.actual r.expected d ∧ r.witness j.name d = w

theorem Job.Refutes.invalid {j : Job} {w : Witness} (bad : j.Refutes w) : ¬j.Holds := by
  rintro valid
  obtain ⟨r,d,chosen,done,diff,_⟩ := bad
  obtain ⟨a,b,eq,fits⟩ := valid _ chosen
  rw [done] at eq
  cases eq
  exact diff.refutes fits

theorem Task.failure_none {t : Task} : t.failure = none ↔ t.Holds := by
  simp [failure,List.findSome?_eq_none_iff,Holds,Row.failure,difference_none]

theorem Task.failure_some {t : Task} {j : Job} {w : Witness}
    (ok : j.prepare = some t) (bad : t.failure = some w) : j.Refutes w := by
  obtain ⟨before,r,after,split,hit,_⟩ := List.findSome?_eq_some_iff.mp bad
  obtain ⟨d,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨chosen,eq⟩ := j.row_origin ok (r := r) (by simp [split])
  exact ⟨r,d,chosen,eq,difference_some found,by rw [(Job.prepared ok).1]⟩

end Source.TypeLevel
