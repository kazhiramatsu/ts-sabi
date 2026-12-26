import TypeLevelIndex
import TypeLevelString
import TypeLevelQuery

namespace Source.TypeLevel

/- Closed, strict, unaugmented ES library. The model assumes the
   meanings of the selected lib.es5.d.ts aliases in TypeScript 7.1.
   Their names are reserved only when the source declares no same-named
   alias. Helpers in the library retain their original lexical scope.
   The differential suite also checks the compiler's actual aliases.
   Those finite checks are outside the Lean proof. -/
namespace Utility

def kept (includeMatches : Bool) (dst : Ty) (part : Part) :=
  Direct.assignable [part] dst == includeMatches

def select (includeMatches : Bool) (src dst : Ty) : Option Ty := do
  _root_.guard (src.all fun p => Direct.comparable [p] dst)
  return normalize (src.filter (kept includeMatches dst))

theorem kept_iff {take : Bool} {dst : Ty} {part : Part} :
    kept take dst part = true ↔ (Direct.Assigns [part] dst ↔ take = true) := by
  rw [← Direct.assignable_iff]
  cases take <;> cases eq : Direct.assignable [part] dst <;> simp [kept,eq]

theorem select_prior {take : Bool} {src dst : Ty}
    (old : ∀ p ∈ src, comparable [p] dst = true) :
    select take src dst =
      some (normalize (src.filter fun p => assignable [p] dst == take)) := by
  have checked : (src.all fun p => Direct.comparable [p] dst) = true :=
    List.all_eq_true.mpr fun p mem => by simp [Direct.comparable,old p mem]
  have same : src.filter (kept take dst) = src.filter (fun p => assignable [p] dst == take) := by
    apply List.filter_congr
    intro p mem
    rw [kept,Direct.assignable_outside (Direct.prior_outside (old p mem))]
  simp [select,checked,_root_.guard,same]

-- The test must be applied to the actual constituent before normalization.
-- A narrower admitted component need not have the same test result.
theorem selected_part {src dst out : Ty} {take : Bool} {p : Part}
    (ok : select take src dst = some out) (listed : p ∈ out) :
    p ∈ src ∧ Direct.comparable [p] dst = true ∧
      (Direct.Assigns [p] dst ↔ take = true) := by
  obtain ⟨_,gate,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  have checked : (src.all fun q => Direct.comparable [q] dst) = true := by
    simpa [_root_.guard,failure] using gate
  obtain ⟨before,keep⟩ := List.mem_filter.mp (normalized_member listed)
  exact ⟨before,List.all_eq_true.mp checked p before,kept_iff.mp keep⟩

theorem selection_exact {src dst out : Ty} {take : Bool} {q : Part}
    (ok : select take src dst = some out) :
    Admits out q ↔ ∃ p ∈ src, (Direct.Assigns [p] dst ↔ take = true) ∧ q.fits p = true := by
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  rw [normalize_exact _ q]
  simp [Admits,List.mem_filter,and_assoc,kept_iff]

theorem disjoint {src dst yes no : Ty} {p : Part}
    (extract : select true src dst = some yes)
    (exclude : select false src dst = some no) (hit : p ∈ yes) : p ∉ no := by
  intro clash
  have pass := (selected_part extract hit).2.2.mpr rfl
  exact Bool.false_ne_true ((selected_part exclude clash).2.2.mp pass)

theorem partition {src dst yes no : Ty}
    (extract : select true src dst = some yes)
    (exclude : select false src dst = some no) :
    Equivalent (unite [yes,no]) src := by
  intro q
  rw [unite_iff]
  constructor
  · rintro ⟨t,mem,fit⟩
    rcases List.mem_cons.mp mem with rfl | last
    · obtain ⟨p,listed,_,valid⟩ := (selection_exact extract).mp fit
      exact ⟨p,listed,valid⟩
    · obtain rfl := List.mem_singleton.mp last
      obtain ⟨p,listed,_,valid⟩ := (selection_exact exclude).mp fit
      exact ⟨p,listed,valid⟩
  · rintro ⟨p,listed,fit⟩
    by_cases ok : Direct.Assigns [p] dst
    · exact ⟨yes,by simp,(selection_exact extract).mpr ⟨p,listed,by simp [ok],fit⟩⟩
    · exact ⟨no,by simp,(selection_exact exclude).mpr ⟨p,listed,by simp [ok],fit⟩⟩

theorem partition_direct {src dst yes no : Ty}
    (extract : select true src dst = some yes)
    (exclude : select false src dst = some no) :
    Direct.Mutual (unite [yes,no]) src :=
  Direct.mutual_of_equivalent (partition extract exclude)

-- NonNullable<T> is T & {}. In particular unknown becomes {}, and
-- individual scalar, tuple, array and record alternatives stay intact.
def nonNullPart : Part → Option Part
  | .scalar .null | .scalar .undef => none
  | .scalar .unknown => some (.record [])
  | part => some part

def nonNullable (src : Ty) := normalize (src.filterMap nonNullPart)

theorem nonNullable_exact {src : Ty} {q : Part} :
    Admits (nonNullable src) q ↔ ∃ p ∈ src, ∃ t, nonNullPart p = some t ∧ q.fits t = true := by
  rw [nonNullable,normalize_exact _ q]
  constructor
  · rintro ⟨t,listed,fit⟩
    obtain ⟨p,inside,hit⟩ := List.mem_filterMap.mp listed
    exact ⟨p,inside,t,hit,fit⟩
  · rintro ⟨p,inside,t,hit,fit⟩
    exact ⟨t,List.mem_filterMap.mpr ⟨p,inside,hit⟩,fit⟩

theorem nonNullable_unknown : nonNullable [.scalar .unknown] = [.record []] := rfl
theorem nonNullable_absent : nonNullable [.scalar .null,.scalar .undef] = [] := rfl

def record (keys value : Ty) : Option Ty := do
  let names ← keys.mapM asKey
  let vals ← slot value
  return [.record (names.eraseDups.map fun key => ⟨key,false,false,vals⟩)]

theorem record_exact {keys value out : Ty} (ok : record keys value = some out) :
    ∃ fields values, out = [.record fields] ∧ slot value = some values ∧
      ∀ p, p ∈ fields ↔ .scalar (.str p.key) ∈ keys ∧
        p.readonly = false ∧ p.optional = false ∧ p.values = values := by
  obtain ⟨names,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨values,valid,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  refine ⟨_,values,rfl,valid,?_⟩
  intro p
  cases p
  simp [key_origin read]
  grind

def source := letters "$Source"
def keyName := letters "$Key"

def copy (rules : Mapping.Rules) : Mapping.Mapper :=
  ⟨rules,keyName,.access (.param source) (.param keyName)⟩

def rewrite (rules : Mapping.Rules) (src : Ty) : Option Ty :=
  (copy rules).homomorphic [] source src

theorem rewrite_exact {src out : Ty} {rules : Mapping.Rules} (ok : rewrite rules src = some out)
    (q : Part) :
    Admits out q ↔ ∃ fields, .record fields ∈ src ∧ ∃ mapped,
      (copy rules).members [(source,[.record fields])] (fields.map Mapping.label) = some mapped ∧
        q.fits (.record mapped) = true := Mapping.Mapper.distributes ok q

-- A direct copy { [P in keyof T]: T[P] } in the standard library or
-- the source can map index signatures of arrays and fixed tuple slots.
-- Required treats the array index as optional. Fixed tuple positions
-- are required even when their explicit value type contains undefined.
-- The type algebra has no optional tuples and so excludes adding ? to
-- a nonempty tuple. Empty tuples have no positions to update.
def addUndefined (s : Slot) : Slot :=
  if s.contains .unknown || s.contains .undef then s else s ++ [.undef]

theorem addUndefined_iff {s : Slot} {a : Atom} :
    a ∈ addUndefined s ↔ a ∈ s ∨ a = .undef ∧ .unknown ∉ s := by
  by_cases known : Atom.unknown ∈ s
  · simp [addUndefined,known]
  by_cases present : Atom.undef ∈ s
  · simp [addUndefined,known,present]
    rintro rfl
    exact present
  simp [addUndefined,known,present]

def indexValues (change : Mapping.Change) (s : Slot) : Slot :=
  match change with
  | .keep => s
  | .add => addUndefined s
  | .remove => s.filter (· != .undef)

theorem index_required {s : Slot} {a : Atom} :
    a ∈ indexValues .remove s ↔ a ∈ s ∧ a ≠ .undef := by
  simp [indexValues]

theorem index_roundtrip (s : Slot) :
    indexValues .remove (indexValues .add s) = indexValues .remove s := by
  simp only [indexValues,addUndefined]
  split <;> simp

def transform (m : Mapping.Mapper) (env : Env) (x : Name) : Part → Option Part
  | .scalar .unknown => some (.record [])
  | .scalar a => some (.scalar a)
  | .array r s => some (.array (m.rules.readonly.apply r) (indexValues m.rules.optional s))
  | .tuple r ss =>
    if m.rules.optional == .add && !ss.isEmpty then none
    else some (.tuple (m.rules.readonly.apply r) ss)
  | .record fields => m.branch env x (.record fields)

def mapCopy (m : Mapping.Mapper) (env : Env) (x : Name) (src : Ty) : Option Ty :=
  (src.mapM (transform m env x)).map normalize

theorem mapCopy_exact {m : Mapping.Mapper} {env : Env} {x : Name} {src out : Ty}
    (ok : mapCopy m env x src = some out) (q : Part) :
    Admits out q ↔ ∃ p ∈ src, ∃ mapped, transform m env x p = some mapped ∧ q.fits mapped = true := by
  obtain ⟨parts,done,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [normalize_exact _ q]
  constructor
  · rintro ⟨part,listed,fit⟩
    obtain ⟨p,inside,hit⟩ := (mapM_values done _).mp listed
    exact ⟨p,inside,part,hit,fit⟩
  · rintro ⟨p,inside,part,hit,fit⟩
    exact ⟨part,(mapM_values done _).mpr ⟨p,inside,hit⟩,fit⟩

theorem mapCopy_records {src : Ty} (only : ∀ p ∈ src, p.isRecord = true)
    (m : Mapping.Mapper) (env : Env) (x : Name) :
    mapCopy m env x src = m.homomorphic env x src := by
  suffices equal : src.mapM (transform m env x) = src.mapM (m.branch env x) from
    congrArg (Option.map normalize) equal
  induction src with
  | nil => rfl
  | cons p ps ih =>
    have record := only p List.mem_cons_self
    have tail := ih fun q mem => only q (List.mem_cons_of_mem _ mem)
    cases p <;> try contradiction
    simp only [List.mapM_cons,tail,transform]

theorem excludes_optional_tuple {m : Mapping.Mapper} {env : Env} {x : Name}
    {src out : Ty} {r : Bool} {s : Slot} {ss : List Slot}
    (ok : mapCopy m env x src = some out) (add : m.rules.optional = .add) :
    .tuple r (s :: ss) ∉ src := by
  intro listed
  obtain ⟨parts,done,_⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨part,inside,hit⟩ := mapM_inputs done listed
  simp [transform,add] at hit

def sequenceOrObject (rules : Mapping.Rules) (src : Ty) :=
  mapCopy (copy rules) [] source src

theorem sequenceOrObject_records {src : Ty} (only : ∀ p ∈ src, p.isRecord = true)
    (rules : Mapping.Rules) :
    sequenceOrObject rules src = rewrite rules src :=
  mapCopy_records only _ _ _

theorem readonly_array (r : Bool) (s : Slot) :
    sequenceOrObject ⟨.add,.keep⟩ [.array r s] = some [.array true s] := rfl

theorem required_array (r : Bool) (s : Slot) :
    sequenceOrObject ⟨.keep,.remove⟩ [.array r s] = some [.array r (s.filter (· != .undef))] := rfl

theorem partial_array (r : Bool) (s : Slot) :
    sequenceOrObject ⟨.keep,.add⟩ [.array r s] = some [.array r (addUndefined s)] := rfl

theorem required_tuple (r : Bool) (ss : List Slot) :
    sequenceOrObject ⟨.keep,.remove⟩ [.tuple r ss] = some [.tuple r ss] := rfl

theorem readonly_tuple (r : Bool) (ss : List Slot) :
    sequenceOrObject ⟨.add,.keep⟩ [.tuple r ss] = some [.tuple true ss] := rfl

theorem mutable_array (r : Bool) (s : Slot) :
    sequenceOrObject ⟨.remove,.keep⟩ [.array r s] = some [.array false s] := rfl

theorem mutable_tuple (r : Bool) (ss : List Slot) :
    sequenceOrObject ⟨.remove,.keep⟩ [.tuple r ss] = some [.tuple false ss] := rfl

theorem readonly_refutes_array (s : Slot) :
    assignable [.array true s] [.array false s] = false := rfl

theorem readonly_refutes_tuple (ss : List Slot) :
    assignable [.tuple true ss] [.tuple false ss] = false := rfl

theorem required_after_partial (r : Bool) (s : Slot) :
    (sequenceOrObject ⟨.keep,.add⟩ [.array r s]).bind (sequenceOrObject ⟨.keep,.remove⟩) =
      sequenceOrObject ⟨.keep,.remove⟩ [.array r s] := by
  rw [partial_array, Option.bind_some, required_array, required_array]
  have roundtrip : (addUndefined s).filter (· != Atom.undef) = s.filter (· != Atom.undef) :=
    index_roundtrip s
  rw [roundtrip]

theorem copy_unknown (rules : Mapping.Rules) :
    sequenceOrObject rules [.scalar .unknown] = some [.record []] := rfl

def direct (m : Mapping.Mapper) (x : Name) : Code where
  eval env := do mapCopy m env x (← env.lookup x)

def selectNames (pick : Bool) (rows : List Fields) (names : List Text) :=
  (commonKeys rows).filter fun key => names.contains key == pick

def project (pick : Bool) (src keys : Ty) : Option Ty := do
  let rows ← src.mapM asFields
  _root_.guard (!rows.isEmpty)
  let names ← keys.mapM asKey
  _root_.guard (!pick || names.all (commonKeys rows).contains)
  let labels ← (selectNames pick rows names).mapM (Mapping.shared rows)
  return [.record (← (copy ⟨.keep,.keep⟩).members [(source,src)] labels)]

theorem project_keys {pick : Bool} {src keys out : Ty}
    (ok : project pick src keys = some out) :
    ∃ fields, out = [.record fields] ∧
      ∀ k, k ∈ fieldNames fields ↔
        (∀ row, .record row ∈ src → ∃ p ∈ row, p.key = k) ∧
        (.scalar (.str k) ∈ keys ↔ pick = true) := by
  obtain ⟨rows,records,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,gate,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨names,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨labels,shared,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨fields,members,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  have nonempty : rows ≠ [] := by simpa [_root_.guard,failure] using gate
  obtain ⟨row,inside⟩ := List.exists_mem_of_ne_nil rows nonempty
  have labelsEq : labels.map Mapping.Label.key = selectNames pick rows names := by
    simpa using mapped_eq shared id Mapping.Label.key
      (fun _ _ present => (Mapping.shared_all present inside).1)
  refine ⟨fields,rfl,?_⟩
  intro k
  rw [Mapping.Mapper.keys members,labelsEq,selectNames,List.mem_filter,commonKeys_iff nonempty]
  cases pick <;> simp [fields_origin records,key_origin read]

inductive Op where
  | partialObject | requiredObject | readonlyObject | pick | omit | recordOf
  | exclude | extract | nonnullable
  | stringCase (kind : LiteralCase.Kind)
  deriving DecidableEq, Repr

def Op.name : Op → Name
  | .partialObject => letters "Partial"
  | .requiredObject => letters "Required"
  | .readonlyObject => letters "Readonly"
  | .pick => letters "Pick"
  | .omit => letters "Omit"
  | .recordOf => letters "Record"
  | .exclude => letters "Exclude"
  | .extract => letters "Extract"
  | .nonnullable => letters "NonNullable"
  | .stringCase .upper => letters "Uppercase"
  | .stringCase .lower => letters "Lowercase"
  | .stringCase .capitalize => letters "Capitalize"
  | .stringCase .uncapitalize => letters "Uncapitalize"

def Op.unary : Op → Bool
  | .partialObject | .requiredObject | .readonlyObject | .nonnullable | .stringCase _ => true
  | _ => false

def Op.run : Op → Ty → Ty → Option Ty
  | .partialObject, t, _ => sequenceOrObject ⟨.keep,.add⟩ t
  | .requiredObject, t, _ => sequenceOrObject ⟨.keep,.remove⟩ t
  | .readonlyObject, t, _ => sequenceOrObject ⟨.add,.keep⟩ t
  | .pick, t, k => project true t k
  | .omit, t, k => project false t k
  | .recordOf, k, t => record k t
  | .exclude, t, u => select false t u
  | .extract, t, u => select true t u
  | .nonnullable, t, _ => some (nonNullable t)
  | .stringCase k, t, _ => LiteralCase.apply k t

def Op.definition (op : Op) : Definition :=
  let params := if op.unary then [Parameter.mk source none]
    else [Parameter.mk source none,Parameter.mk keyName none]
  let body : Code := {eval := fun env => do
    let t ← env.lookup source
    let u ← if op.unary then some [] else env.lookup keyName
    op.run t u}
  ⟨op.name,params,body⟩

theorem Op.definition_unary {op : Op} (arity : op.unary = true) (t : Ty) :
    op.definition.apply [t] = op.run t [] := by
  cases op <;> first | rfl | contradiction

theorem Op.definition_binary {op : Op} (arity : op.unary = false) (t k : Ty) :
    op.definition.apply [t,k] = op.run t k := by
  cases op <;> first | rfl | contradiction

def library : Table :=
  ([.partialObject,.requiredObject,.readonlyObject,.pick,.omit,.recordOf,
    .exclude,.extract,.nonnullable,.stringCase .upper,.stringCase .lower,
    .stringCase .capitalize,.stringCase .uncapitalize] : List Op).map Op.definition

def available (declared : List Name) : Table :=
  library.filter fun d => !declared.contains d.name

theorem available_iff {d : Definition} {declared : List Name} :
    d ∈ available declared ↔ d ∈ library ∧ d.name ∉ declared := by
  simp [available]

theorem shadowed {x : Name} {declared : List Name} (localName : x ∈ declared) :
    (available declared).find? (fun d => d.name == x) = none := by
  apply List.find?_eq_none.mpr
  intro d mem
  have ne : d.name ≠ x := fun eq => (available_iff.mp mem).2 (eq ▸ localName)
  simp [ne]

end Utility

end Source.TypeLevel


namespace Source.TypeLevel

/- Type literals share the ordinary token scanner and UTF-16 escape
   decoder. A private token above the Unicode range keeps template
   substitutions separate from ordinary quoted types and parentheses.
   Angle brackets and a following '=' are separate type punctuation
   even across whitespace. Nested templates and braces in substitutions are excluded. -/
namespace Reader

def marker := 0x110000

private inductive LexState where
  | code
  | quote (delimiter : Nat) (escape : Bool)
  | line
  | block (star : Bool)

-- A postfix [] or [K] cannot start on a new line. In a file such
-- as "type A = [1, 2]\n[0];" the bracket begins a separate expression
-- statement. At a line break, admit '[' only where a fresh tuple or
-- mapped property can begin. The tokens here are in reverse order.
private def canBeginBracket (inHole : Bool) : List Token → Bool
  | [] => inHole
  | .gap :: tail => canBeginBracket inHole tail
  | .word w :: _ => w == letters "readonly" || w == letters "extends" || w == letters "keyof"
  | .punct c :: _ => [40,44,58,60,61,63,91,123,124].contains c
  | .quoted _ :: _ => false

-- An expression cannot start an "as" assertion across a line terminator.
-- Restrict this check to the value declaration currently being scanned.
private def inConstant (rev : List Token) : Bool :=
  let statement := (rev.takeWhile (· != .punct 59)).reverse
  match statement with
  | .word x :: _ => x == letters "const" ||
      (x == letters "export" && statement[1]? == some (.word (letters "const")))
  | _ => false

-- Source.scan drops most line terminators. At an opening bracket or
-- potential "as" after a line break, inspect the actual preceding
-- tokens even across comments. Earlier tokens include template literals
-- already consumed by expand. Each prefix is scanned once.
private def chunk (earlier : List Token) (inHole : Bool) (state : LexState) (line : Bool)
    (out : List Token) (acc : List Nat) : List Nat → Option (List Token × Option (List Nat))
  | [] => do
    _root_.guard (!inHole)
    return (out.reverse ++ (← Source.scan .code [] [] acc.reverse),none)
  | n :: rest => do
    match state with
    | .quote q escaped =>
      let next := if !escaped && n == q then LexState.code else .quote q (!escaped && n == 92)
      chunk earlier inHole next false out (n::acc) rest
    | .line =>
      chunk earlier inHole (if lineEnd n then .code else .line) (line || lineEnd n) out (n::acc) rest
    | .block star =>
      let next := if star && n == 47 then LexState.code else .block (n == 42)
      chunk earlier inHole next (line || lineEnd n) out (n::acc) rest
    | .code =>
      if n == 96 || (inHole && n == 125) then
        _root_.guard ((inHole && n == 125) || (!inHole && n == 96))
        return (out.reverse ++ (← Source.scan .code [] [] acc.reverse),some rest)
      _root_.guard (!inHole || n != 123)
      if n == 34 || n == 39 then return ← chunk earlier inHole (.quote n false) false out (n::acc) rest
      if n == 47 then
        match rest with
        | 47 :: tail => return ← chunk earlier inHole .line line out (47::n::acc) tail
        | 42 :: tail => return ← chunk earlier inHole (.block false) line out (42::n::acc) tail
        | _ => none
      if line && (n == 91 || (n == 97 && rest.head? == some 115)) then
        let prior := (← Source.scan .code [] [] acc.reverse).reverse ++ out
        _root_.guard (if n == 91 then canBeginBracket inHole prior else !inConstant (prior ++ earlier))
        return ← chunk earlier inHole .code false prior [n] rest
      let nextLine := lineEnd n || (line && space n)
      chunk earlier inHole .code nextLine out (n::acc) rest

-- A backslash and the following character form one lexical unit.
-- Newlines in unescaped literal text normalize to a single cooked LF.
private def segment (acc : List Nat) : List Nat → Option (Token × Bool × List Nat)
  | [] | [92] => none
  | 96 :: rest => do
    _root_.guard (decode acc.reverse).isSome
    return (.quoted acc.reverse,false,rest)
  | 36 :: 123 :: rest => do
    _root_.guard (decode acc.reverse).isSome
    return (.quoted acc.reverse,true,rest)
  | 92 :: 13 :: 10 :: rest => segment (10::13::92::acc) rest
  | 92 :: n :: rest => segment (n::92::acc) rest
  | 13 :: 10 :: rest | 13 :: rest | 10 :: rest => segment (110::92::acc) rest
  | n :: rest => segment (n::acc) rest

private def holes : Nat → List Nat → Option (List Token × List Nat)
  | 0,_ => none
  | fuel+1,raw => do
    let (inner,some tail) ← chunk [] true .code false [] [] raw | none
    let grouped ← group [] [] (inner.filter fun t => t != .gap)
    _root_.guard (!grouped.isEmpty)
    let (piece,more,rest) ← segment [] tail
    let tokens := [.punct marker,.punct 40] ++ inner ++ [.punct 41,piece]
    if !more then return (tokens,rest)
    let (others,ending) ← holes fuel rest
    return (tokens ++ others,ending)

private def expand (out : List Token) : Nat → List Nat → Option (List Token)
  | 0,_ => none
  | fuel+1,raw => do
    let (ts,body) ← chunk out false .code false [] [] raw
    let prior := ts.reverse ++ out
    let some input := body | return prior.reverse
    let (initial,more,tail) ← segment [] input
    if !more then return ← expand (initial::prior) fuel tail
    let (parts,rest) ← holes tail.length tail
    let literal := [.punct 40,initial] ++ parts ++ [.punct 41]
    expand (literal.reverse ++ prior) fuel rest

def tokenize (text : List Nat) : Option (List Token) := do
  _root_.guard (text.all (· < marker))
  if !text.contains 96 && (!text.contains 91 || !text.any lineEnd) then
    let tokens ← Source.lex text
    if !tokens.contains (.word (letters "const")) || !text.any lineEnd then return tokens
  let body := match text with
    | 35 :: 33 :: rest => rest.dropWhile (fun n => !lineEnd n)
    | _ => text
  expand [] (body.length+1) body

end Reader

end Source.TypeLevel


namespace Source.TypeLevel

/- Parentheses and square brackets have already been grouped by Source.
   This pass keeps separators inside type arguments and nested true
   branches distinct from separators of the enclosing expression. -/
namespace Reader

abbrev Items := List Item

def separate (sep : Item → Bool) (angles : Nat) (acc : Items) (done : List Items) :
    Items → Option (List Items)
  | [] => if angles = 0 then some (acc.reverse :: done).reverse else none
  | t :: ts =>
    if t.atCode 60 then separate sep (angles+1) (t::acc) done ts
    else if t.atCode 62 then
      if angles = 0 then none else separate sep (angles-1) (t::acc) done ts
    else if angles = 0 && sep t then separate sep 0 [] (acc.reverse :: done) ts
    else separate sep angles (t::acc) done ts

def parts (n : Nat) (ts : Items) := separate (Item.atCode n) 0 [] [] ts

def cut (sep : Item → Bool) (angles pending : Nat) (acc : Items) : Items → Option (Items × Items)
  | [] => none
  | t :: ts =>
    if t.atCode 60 then cut sep (angles+1) pending (t::acc) ts
    else if t.atCode 62 then
      if angles = 0 then none else cut sep (angles-1) pending (t::acc) ts
    else if angles > 0 then cut sep angles pending (t::acc) ts
    else if pending = 0 && sep t then some (acc.reverse,ts)
    else if t.atCode 63 then cut sep 0 (pending+1) (t::acc) ts
    else if t.atCode 58 then
      if pending = 0 then none else cut sep 0 (pending-1) (t::acc) ts
    else cut sep 0 pending (t::acc) ts

def angles : Items → Option Items
  | .punct 60 :: ts => do
    let .punct 62 :: body := ts.reverse | none
    return body.reverse
  | _ => none

def identifier (w : Name) : Bool :=
  !w.isEmpty && !numberHead w && w.all (fun c => c < 128 && wordUnit c) &&
  !Template.reserved w && !(["any","never","unknown","string","number","bigint",
    "boolean","symbol","object","undefined","readonly","Array","ReadonlyArray",
    "infer","keyof","unique","type","as","is","asserts","intrinsic"].any fun s => letters s == w)

def primitive (w : Name) : Option Ty :=
  if w == letters "never" then some [] else
  if w == letters "unknown" then some [.scalar .unknown] else
  if w == letters "string" then some [.scalar .string] else
  if w == letters "number" then some [.scalar .number] else
  if w == letters "bigint" then some [.scalar .bigint] else
  if w == letters "symbol" then some [.scalar .symbol] else
  if w == letters "null" then some [.scalar .null] else
  if w == letters "undefined" then some [.scalar .undef] else
  if w == letters "true" then some [.scalar (.flag true)] else
  if w == letters "false" then some [.scalar (.flag false)] else
  if w == letters "boolean" then some [.scalar (.flag false),.scalar (.flag true)] else none

def numeric (negative : Bool) (w : Name) : Option Code := do
  return .constant [.scalar (← Query.numeric negative w).atom]

def reference (table : Table) (locals : List Name) (w : Name) (args : List Code) : Option Code := do
  if locals.contains w then
    _root_.guard args.isEmpty
    return .param w
  let d ← table.find? (fun d => d.name == w)
  _root_.guard (d.params.length == args.length)
  return .call d args

def binder : Items → Option Name
  | [.word k,.word x] => if k == letters "infer" && identifier x then some x else none
  | _ => none

def fixedBinder (items : Items) : Option (Option Name) := do
  if let [.word name] := items then
    _root_.guard (name == letters "unknown")
    return none
  return some (← binder items)

def spread : Items → Option Rest
  | .punct 46 :: .punct 46 :: .punct 46 :: tail => do
    if let [.word name,.group 91 []] := tail then
      _root_.guard (name == letters "unknown")
      return .skip
    return .capture (← binder tail)
  | _ => none

def tupleInference (readonly : Bool) (ts : Items) : Option Pattern := do
  let pieces ← parts 44 ts
  let (left,tail) := pieces.span (fun x => (spread x).isNone)
  let before ← left.mapM fixedBinder
  let (rest,after) ← match tail with
    | [] => some (Rest.exact,[])
    | field :: right => Prod.mk <$> spread field <*> right.mapM fixedBinder
  let p : TuplePattern := ⟨readonly,before,rest,after⟩
  -- Repeated fixed binders collect covariant candidates. A combined
  -- fixed and rest binder would mix scalar and tuple constraints.
  _root_.guard (!p.names.isEmpty || rest.openEnded)
  if let some x := rest.binder then
    _root_.guard (!p.fields.contains (some x))
  return .tuple p

def unwrap : Items → Option Items
  | [.group 91 inside] => do
    let [one] ← parts 44 inside | none
    _root_.guard (!one.isEmpty)
    return one
  | _ => none

def substitutions (sub : Items → Option Code) : Items → Option (List (Code × Text))
  | [] => some []
  | .punct sep :: .group 40 inner :: .quoted last :: rest => do
    _root_.guard (sep == marker)
    return (← sub inner,← decode last) :: (← substitutions sub rest)
  | _ => none

def propertyName : Item → Option Text
  | .quoted raw => decode raw
  | .word w => do
    _root_.guard (!w.isEmpty && !numberHead w && w.all (fun c => c < 128 && wordUnit c))
    return w.flatMap codeUnits
  | _ => none

def property (sub : Items → Option Code) (ts : Items) : Option PropertyExpr := do
  let (readonly,core) := match ts with
    | _ :: .punct 58 :: _ | _ :: .punct 63 :: .punct 58 :: _ => (false,ts)
    | .word word :: rest => if word == letters "readonly" then (true,rest) else (false,ts)
    | _ => (false,ts)
  let key :: after := core | none
  let (optional,rhs) ← match after with
    | .punct 58 :: value => some (false,value)
    | .punct 63 :: .punct 58 :: value => some (true,value)
    | _ => none
  return ⟨← propertyName key,readonly,optional,← sub rhs⟩

def memberChunks (ts : Items) : Option (List Items) := do
  let sections ← separate (fun item => item.atCode 44 || item.atCode 59) 0 [] [] ts
  let chunks := match sections.reverse with
    | [] :: rest => rest.reverse
    | _ => sections
  return chunks

def objectType (sub : Items → Option Code) (ts : Items) : Option Code := do
  let props ← (← memberChunks ts).mapM (property sub)
  _root_.guard ((ts.isEmpty || !props.isEmpty) && decide (props.map PropertyExpr.key).Nodup)
  return .record props

def simpleSlot : Items → Option Slot
  | [.quoted raw] => return [.str (← decode raw)]
  | [.word word] => do
    if numberHead word then return ← slot (← (← numeric false word).eval [])
    slot (← primitive word)
  | [.punct 45,.word word] => do slot (← (← numeric true word).eval [])
  | _ => none

def fieldPattern (ts : Items) : Option FieldPattern := do
  let core := match ts with
    | _ :: .punct 58 :: _ => ts
    | .word w :: rest => if w == letters "readonly" then rest else ts
    | _ => ts
  let name :: .punct 58 :: rhs := core | none
  let key ← propertyName name
  if let some x := binder rhs then return ⟨key,some x,[]⟩
  let fields ← (← parts 124 rhs).mapM simpleSlot
  return ⟨key,none,fields.flatten⟩

def objectInference (ts : Items) : Option Pattern := do
  let fields ← (← memberChunks ts).mapM fieldPattern
  let pattern := ObjectPattern.mk fields
  _root_.guard (!pattern.names.isEmpty && decide (fields.map FieldPattern.key).Nodup)
  return .record pattern

def inference : Items → Option Pattern
  | [.group 123 members] => objectInference members
  | [.group 91 fields] => tupleInference false fields
  | [.word w,.group 91 fields] => do
    _root_.guard (w == letters "readonly")
    tupleInference true fields
  | [.group 40 [.quoted initial,.punct sep,.group 40 inner,.quoted final]] => do
    _root_.guard (sep == marker)
    let before ← decode initial
    let after ← decode final
    _root_.guard (Template.safeEnd before && Template.safeStart after)
    return .template before after (← binder inner)
  | [.group 40 [.quoted initial,.punct one,.group 40 left,.quoted middle,
       .punct two,.group 40 right,.quoted final]] => do
    _root_.guard (one == marker && two == marker)
    let before ← decode initial
    let sep ← decode middle
    let after ← decode final
    _root_.guard (Template.safeEnd before && Template.safeStart sep &&
      Template.safeEnd sep && Template.safeStart after)
    return .twoCaptures ⟨before,sep,after,← binder left,← binder right⟩
  | [.group 40 inner,.group 91 []] => return .elements false (← binder inner)
  | [.word k,.group 40 inner,.group 91 []] => do
    _root_.guard (k == letters "readonly")
    return .elements true (← binder inner)
  | .word w :: args => do
    if let some x := binder (.word w :: args) then return .whole x
    _root_.guard (w == letters "Array" || w == letters "ReadonlyArray")
    return .elements (w == letters "ReadonlyArray") (← binder (← angles args))
  | _ => none

def change (matchesToken : Item → Bool) : Items → Mapping.Change × Items
  | .punct 43 :: op :: tail => if matchesToken op then (.add,tail) else (.keep,[])
  | .punct 45 :: op :: tail => if matchesToken op then (.remove,tail) else (.keep,[])
  | op :: tail => if matchesToken op then (.add,tail) else (.keep,op::tail)
  | [] => (.keep,[])

-- A generic alias can reduce to keyof a naked type parameter. Only
-- direct syntactic parameters and closed key sources are admitted.
def closedUnder (locals : List Name) : Nat → Items → Bool
  | 0,_ => false
  | fuel+1,ts => ts.all fun item =>
    match item with
    | .word w => !locals.contains w
    | .group _ inside => closedUnder locals fuel inside
    | _ => true

-- TypeScript can remove undefined before instantiating a type parameter.
-- A later substitution may introduce undefined again. Operations that
-- demand this timing are outside a substitution-first interpreter. Track
-- declarations containing '-?' and reject calls on open arguments.
def removesOptional : Nat → Items → Bool
  | 0,_ => true
  | fuel+1,items =>
    (items.zip (items.drop 1)).any (fun (a,b) => a.atCode 45 && b.atCode 63) ||
      items.any (fun item => match item with
        | .group _ inner => removesOptional fuel inner
        | _ => false)

def supportedCall (sensitive locals : List Name) (name : Name) (args : Items) : Bool :=
  !sensitive.contains name || closedUnder locals 64 args

theorem sensitive_call_closed {sensitive locals : List Name} {name : Name} {args : Items}
    (tracked : name ∈ sensitive) (ok : supportedCall sensitive locals name args = true) :
    closedUnder locals 64 args = true := by
  simpa [supportedCall,tracked] using ok

-- Permit the direct generic definition of Required<T> (including
-- readonly changes). Its callers must provide closed arguments.
def directRemoval (params : List Parameter) (rhs : Items) : Bool :=
  match params,rhs with
  | [p],[.group 123 members] =>
    let (_,core) := change (Item.named "readonly") members
    match core with
    | .group 91 [.word k,.word op,.word keys,.word src] ::
        .punct 45 :: .punct 63 :: .punct 58 :: body =>
      let value := if body.getLast?.any (Item.atCode 59) then body.dropLast else body
      match value with
      | [.word obj,.group 91 [.word key]] =>
        op == letters "in" && keys == letters "keyof" &&
          p.name == src && obj == src && key == k && k != src
      | _ => false
    | _ => false
  | _,_ => false

def supportedRemoval (params : List Parameter) (rhs : Items) :=
  !removesOptional 64 rhs || closedUnder (params.map Parameter.name) 64 rhs ||
    directRemoval params rhs

theorem open_removal_direct {params : List Parameter} {rhs : Items}
    (strip : removesOptional 64 rhs = true)
    (dependent : closedUnder (params.map Parameter.name) 64 rhs = false)
    (ok : supportedRemoval params rhs = true) :
    directRemoval params rhs = true := by
  simpa [supportedRemoval,strip,dependent] using ok

def literalKey : Items → Option Text
  | [.quoted raw] => decode raw
  | _ => none

def mapDomain (locals : List Name) (sub : Items → Option Code) (binder : Name)
    (ts : Items) : Option Mapping.Domain := do
  if let .word op :: input := ts then
    if op == letters "keyof" then
      let source ← sub input
      if let some name := source.naked then
        _root_.guard (binder != name)
        return .parameter name
      _root_.guard (closedUnder (binder :: locals) 64 input)
      return .closed source
  if let [.word name] := ts then
    if name == letters "never" then return .literals []
  return .literals (← (← parts 124 ts).mapM literalKey)

def mapped (locals : List Name) (parse : List Name → Items → Option Code) (ts : Items) :
    Option Code := do
  let (readonly,rest) := change (Item.named "readonly") ts
  let .group 91 (.word binder :: .word op :: keys) :: tail := rest | none
  _root_.guard (identifier binder && op == letters "in" && !locals.contains binder)
  let (optional,after) := change (Item.atCode 63) tail
  if optional == .remove then
    -- A surrounding infer or mapped key is a local binding even when
    -- the enclosing alias has no explicit type parameters.
    _root_.guard (closedUnder locals 64 ts ||
      directRemoval (locals.map fun x => ⟨x,none⟩) [.group 123 ts])
  let .punct 58 :: body := after | none
  let value := if body.getLast?.any (Item.atCode 59) then body.dropLast else body
  let (fromKeys,rename) := match cut (Item.named "as") 0 0 [] keys with
    | some (items,name) => (items,some name)
    | none => (keys,none)
  let domain ← mapDomain locals (parse locals) binder fromKeys
  let nested := parse (binder :: locals)
  let m := Mapping.Mapper.mk ⟨readonly,optional⟩ binder (← nested value)
  match rename with
  | none =>
    -- Only a direct copy on a bare parameter preserves the sequence
    -- shape here. Even an identity "as P" uses object remapping.
    if let .parameter source := domain then
      if let [.word obj,.group 91 [.word key]] := value then
        if obj == source && key == binder then return Utility.direct m source
    return m.code domain
  | some name => return (Mapping.Remapper.mk m (← nested name)).builder.code domain

def ordinary (table : Table) (sensitive locals : List Name) (sub : Items → Option Code)
    (ts : Items) : Option Code := do
  if let .word op :: tail := ts then
    if op == letters "keyof" then return .keys (← sub tail)
  let (readonly,core) := match ts with
    | .word k :: rest => if k == letters "readonly" then (true,rest) else (false,ts)
    | _ => (false,ts)
  if let .group 91 inner :: rev := core.reverse then
    if !rev.isEmpty then
      if inner.isEmpty then return .array readonly (← sub rev.reverse)
      _root_.guard (!readonly)
      return .property (← sub rev.reverse) (← sub inner)
  if let [.group 91 fields] := core then
    if fields.isEmpty then return .tuple readonly []
    return .tuple readonly (← (← parts 44 fields).mapM sub)
  _root_.guard (!readonly)
  match ts with
  | [.group 123 fields] => objectType sub fields
  | [.group 40 (.quoted initial :: .punct 0x110000 :: rest)] =>
    return .template (← decode initial) (← substitutions sub (.punct marker :: rest))
  | [.group 40 inner] => sub inner
  | [.quoted raw] => return .constant [.scalar (.str (← decode raw))]
  | [.punct 45,.word w] => numeric true w
  | [.word k,.punct 38,.word primitiveName] => do
    _root_.guard (locals.contains k && primitiveName == letters "string")
    return .intersectString (.param k)
  | [.word w] =>
    if numberHead w then return ← numeric false w
    if let some t := primitive w then return .constant t
    reference table locals w []
  | .word w :: args =>
    let inner ← angles args
    if w == letters "Array" || w == letters "ReadonlyArray" then
      return .array (w == letters "ReadonlyArray") (← sub inner)
    _root_.guard (supportedCall sensitive locals w inner)
    reference table locals w (← (← parts 44 inner).mapM sub)
  | _ => none

def expressionWith (values : Query.Context) (table : Table) (sensitive : List Name) :
    Nat → List Name → Items → Option Code
  | 0,_,_ => none
  | fuel+1,locals,ts => do
    if let [.word op, .word key] := ts then
      if op == letters "typeof" then return ← Query.resolve values key
    let sub := expressionWith values table sensitive fuel locals
    if let some (input,rest) := cut (Item.named "extends") 0 0 [] ts then
      let (pat,branches) ← cut (Item.atCode 63) 0 0 [] rest
      let (left,right) ← cut (Item.atCode 58) 0 0 [] branches
      let (blocked,subject,target) := match unwrap input,unwrap pat with
        | some a,some b => (true,a,b)
        | _,_ => (false,input,pat)
      let x ← sub subject
      -- The type checker can reduce a generic alias or union to a naked
      -- type variable before deciding distribution. General compounds in
      -- that position are outside the grammar. Tuples suppress distribution.
      _root_.guard (blocked || locals.isEmpty || x.naked.isSome)
      let test ← match inference target with
        | some p => some p
        | none => Pattern.ordinary <$> sub target
      let yes ← expressionWith values table sensitive fuel (test.binders ++ locals) left
      let no ← sub right
      return .conditional blocked x test yes no
    let ps ← parts 124 ts
    if ps.length > 1 then return .union (← ps.mapM sub)
    if let [.group 123 fields] := ts then
      if let some code := mapped locals (expressionWith values table sensitive fuel) fields then return code
    ordinary table sensitive locals sub ts

abbrev expression := expressionWith []

theorem query_origin {values : Query.Context} {table : Table} {sensitive locals : List Name}
    {fuel : Nat} {key : Name} {code : Code}
    (parsed : expressionWith values table sensitive (fuel+1) locals
      [.word (letters "typeof"), .word key] = some code) :
    ∃ value, (key,value) ∈ values ∧ ∀ env, code.eval env = some value.typeOf := by
  rw [expressionWith] at parsed
  apply Query.resolves
  simpa using parsed

end Reader

end Source.TypeLevel


namespace Source.TypeLevel

/- Only type aliases and closed literal const assertions are accepted.
   Type and value references resolve to preceding declarations in their
   own spaces. Every check_ alias and every _ensures declaration contributes
   an obligation in source order. -/
namespace Reader

def comparison (actual expected : Definition) (xs : List Ty) : Option (Ty × Ty) := do
  let a ← actual.apply xs
  let b ← expected.apply xs
  _root_.guard (comparablePair a b)
  return (a,b)

theorem comparison_iff {d e : Definition} {xs : List Ty} {a b : Ty} :
    comparison d e xs = some (a,b) ↔
      d.apply xs = some a ∧ e.apply xs = some b ∧ comparablePair a b = true := by
  constructor
  · intro ok
    obtain ⟨_,first,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,second,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,gate,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact ⟨first,second,by simpa [_root_.guard,failure] using gate⟩
  · rintro ⟨first,second,gate⟩
    simp [comparison,first,second,gate,_root_.guard]

def obligation (actual expected : Definition) : Option Job := do
  _root_.guard (actual.params.length == expected.params.length)
  let ps := List.zipWith (fun (e a : Parameter) => {e with bound := e.bound <|> a.bound})
    expected.params actual.params
  return ⟨actual.name,← domains ps,comparison actual expected⟩

def parameterWith (values : Query.Context) (table : Table) (sensitive : List Name) (limit : Nat) :
    Items → Option Parameter
  | [.word x] => do
    _root_.guard (identifier x)
    return ⟨x,none⟩
  | .word x :: .word word :: rhs => do
    _root_.guard (identifier x && word == letters "extends")
    let constraint ← expressionWith values table sensitive limit [] rhs
    return ⟨x,some (← constraint.eval [])⟩
  | _ => none

-- Type parameters can shadow a previous alias inside a sibling's bound.
-- Every parameter bound admitted by this reader is closed. Remove all
-- those aliases before resolving it so a dependent bound cannot silently
-- turn into an unrelated finite domain.
def visible (table : Table) (locals : List Name) : Table :=
  table.filter fun d => !locals.contains d.name

theorem visible_iff {table : Table} {locals : List Name} {d : Definition} :
    d ∈ visible table locals ↔ d ∈ table ∧ d.name ∉ locals := by
  simp [visible]

def parameterName : Items → Option Name
  | .word x :: _ => some x
  | _ => none

abbrev parameter := parameterWith []

def parameters (table : Table) (sensitive : List Name) (limit : Nat) (header : Items)
    (values : Query.Context := []) : Option (List Parameter) := do
  if header.isEmpty then return []
  let ts ← angles header
  let params ← parts 44 ts
  let names ← params.mapM parameterName
  _root_.guard (decide names.Nodup)
  params.mapM (parameterWith values (visible table names) sensitive limit)

-- Alias declarations shadow the library throughout the module, including
-- uses before the declaration. A forward reference stays unsupported.
def aliasName (ts : Items) : Option Name := do
  let first :: tail := ts | none
  let .word keyword :: .word name :: _ := if first.named "export" then tail else ts | none
  _root_.guard (keyword == letters "type" && identifier name)
  return name

/- Only closed arrow type aliases are stored here. The type alias itself
   is not a Part and cannot be used as an ordinary scalar. Parameters and
   ReturnType select the single call signature of a preceding declaration
   under the unaugmented ES library. No function body or JS is involved. -/
namespace FunctionAlias

structure Signature where
  params : List (Name × Slot)
  result : Ty

abbrev Context := List (Name × Signature)

def unshadowed (names : List Name) : Bool :=
  !names.contains (letters "Parameters") && !names.contains (letters "ReturnType")

theorem unshadowed_iff (names : List Name) :
    unshadowed names = true ↔ letters "Parameters" ∉ names ∧ letters "ReturnType" ∉ names := by
  simp [unshadowed]

-- The common reader erases gaps before grouping. A separated = and >
-- must never be accepted as a function type arrow by this extension.
def adjacent : List Token → Bool
  | [] => true
  | .punct 61 :: .gap :: .punct 62 :: _ => false
  | _ :: rest => adjacent rest

-- A parameter of type never can make the conditional in ReturnType
-- select its any fallback under strict function types. Check the actual
-- slots after expansion. A return type of never is still permitted.
def Signature.Valid (f : Signature) : Prop :=
  (f.params.map Prod.fst).Nodup ∧
  ∀ p ∈ f.params, p.1 ≠ letters "this" ∧ p.2 ≠ []

instance (f : Signature) : Decidable f.Valid := by unfold Signature.Valid; infer_instance

abbrev Parse := Items → Option Code

def parameter (parse : Parse) : Items → Option (Name × Slot)
  | .word name :: .punct 58 :: ty => do
    _root_.guard (identifier name)
    let value ← (← parse ty).eval []
    return (name, ← slot value)
  | _ => none

def signature (parse : Parse) (fields : List Items) (rhs : Items) : Option Signature := do
  let params ← fields.mapM (parameter parse)
  let result ← (parse rhs).bind (fun c => c.eval [])
  let f : Signature := ⟨params,result⟩
  if f.Valid then some f else none

theorem signature_iff {parse : Parse} {fields : List Items} {rhs : Items} {f : Signature} :
    signature parse fields rhs = some f ↔
      fields.mapM (parameter parse) = some f.params ∧
      (parse rhs).bind (fun c => c.eval []) = some f.result ∧ f.Valid := by
  constructor
  · intro ok
    obtain ⟨params,ps,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨result,ret,ok⟩ := Option.bind_eq_some_iff.mp ok
    change (if (Signature.mk params result).Valid then some ⟨params,result⟩ else none) = some f at ok
    split at ok
    · cases ok
      exact ⟨ps,ret,by assumption⟩
    · contradiction
  · rintro ⟨ps,ret,ok⟩
    simp [signature,ps,ret,ok]

theorem parameter_exact {parse : Parse} {fields : List Items} {rhs : Items} {f : Signature}
    {i : Nat} {name : Name} {values : Slot} (ok : signature parse fields rhs = some f)
    (hit : f.params[i]? = some (name,values)) :
    name ≠ letters "this" ∧ values ≠ [] ∧
      ∃ raw, fields[i]? = some raw ∧ parameter parse raw = some (name,values) := by
  obtain ⟨done,_,_,safe⟩ := signature_iff.mp ok
  obtain ⟨label,ordinary⟩ := safe _ (List.mem_of_getElem? hit)
  exact ⟨label,ordinary,(Source.mapM_at _ done i _).mp hit⟩

def Signature.slots (f : Signature) : List Slot := f.params.map Prod.snd

inductive Op where
  | parameters | returnType

def Op.name : Op → Name
  | .parameters => letters "Parameters"
  | .returnType => letters "ReturnType"

def opName (n : Name) : Option Op :=
  if n == Op.parameters.name then some .parameters
  else if n == Op.returnType.name then some .returnType
  else none

theorem op_roundtrip (op : Op) : opName op.name = some op := by cases op <;> rfl

def Op.output : Op → Signature → Ty
  | .parameters, f => [.tuple false f.slots]
  | .returnType, f => f.result

def resolve (prior : Context) (name : Name) (op : Op) : Option Code :=
  (prior.lookup name).map fun f => .constant (op.output f)

theorem resolve_exact (prior : Context) (name : Name) (op : Op) (env : Env) :
    (resolve prior name op).bind (fun c => c.eval env) =
      (prior.lookup name).map op.output := by
  unfold resolve
  cases prior.lookup name <;> rfl

theorem parameter_at (f : Signature) (i : Nat) :
    SequenceIndex.read (.tuple false f.slots) (.scalar (.num i)) =
      f.params[i]?.map Prod.snd := by
  rw [SequenceIndex.tuple_at, Signature.slots, List.getElem?_map]

theorem arity (f : Signature) :
    SequenceIndex.read (.tuple false f.slots) (.scalar (.str SequenceIndex.lengthKey)) =
      some [.num f.params.length] := by
  simp [SequenceIndex.tuple_length, Signature.slots]

-- TypeScript ignores the labels of tuple slots. Assignment still checks
-- equal lengths and each corresponding pair of argument unions, in order.
def Fits (xs ys : List Slot) : Prop :=
  xs.length = ys.length ∧ ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y →
    ∀ a ∈ x, ∃ b ∈ y, a.fits b = true

theorem fits_iff {xs ys : List Slot} : slotsFit xs ys = true ↔ Fits xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [slotsFit,Fits]
  | cons x xs ih =>
    cases ys with
    | nil => simp [slotsFit,Fits]
    | cons y ys =>
      rw [slotsFit,Bool.and_eq_true,covered_iff,ih]
      simp only [Fits,List.length_cons,Nat.succ.injEq]
      constructor
      · rintro ⟨head,len,rest⟩
        refine ⟨len,?_⟩
        intro i a b ha hb
        cases i with
        | zero => simp at ha hb; subst a b; exact head
        | succ j => exact rest j a b ha hb
      · rintro ⟨len,all⟩
        exact ⟨all 0 x y rfl rfl,len,fun i a b => all (i+1) a b⟩

theorem tuple_assigns (xs ys : List Slot) :
    Direct.Assigns [.tuple false xs] [.tuple false ys] ↔ Fits xs ys := by
  rw [← Direct.assignable_iff, Direct.assignable_outside (by rfl)]
  simp [assignable, covered, Part.fits, compatible, fits_iff]

theorem parameters_exact (f : Signature) (expected : List Slot) :
    Direct.Mutual (Op.parameters.output f) [.tuple false expected] ↔
      Fits f.slots expected ∧ Fits expected f.slots :=
  and_congr (tuple_assigns _ _) (tuple_assigns _ _)

-- The utility must be the entire closed expression, optionally followed
-- by one indexed access. A derived alias can be reused by the normal reader.
def expression (prior : Context) (parse : Parse) (ts : Items) : Option Code := do
  if !prior.isEmpty then
    if let .word key :: .punct 60 :: .word name :: .punct 62 :: suffix := ts then
      if let some op := opName key then
        let code ← resolve prior name op
        match suffix with
        | [] => return code
        | [.group 91 index] => return .property code (← parse index)
        | _ => return ← none
  parse ts

theorem application {prior : Context} {name : Name} {f : Signature}
    (hit : prior.lookup name = some f) (op : Op) (parse : Parse) (env : Env) :
    (expression prior parse [.word op.name,.punct 60,.word name,.punct 62]).bind
      (fun c => c.eval env) = some (op.output f) := by
  cases prior with
  | nil => contradiction
  | cons decl tail => simp [expression,op_roundtrip,resolve,hit,Code.constant]

theorem return_exact {parse : Parse} {fields : List Items} {rhs : Items} {f : Signature}
    {prior : Context} {name : Name} (ok : signature parse fields rhs = some f)
    (hit : prior.lookup name = some f) (current : Parse) (env : Env) :
    (expression prior current [.word (letters "ReturnType"),.punct 60,.word name,.punct 62]).bind
      (fun c => c.eval env) = (parse rhs).bind (fun c => c.eval []) := by
  rw [(signature_iff.mp ok).2.1]
  exact application hit .returnType current env

end FunctionAlias

structure State where
  seen : List Name := []
  helpers : Table := []
  pending : List Job := []
  sensitive : List Name := []
  functions : FunctionAlias.Context := []
  allowFunctions : Bool := false

def statement (limit : Nat) (s : State) (ts : Items) (values : Query.Context := []) : Option State := do
  let first :: tail := ts | none
  let .word keyword :: .word name :: rest := if first.named "export" then tail else ts | none
  _root_.guard (keyword == letters "type" && identifier name && !s.seen.contains name)
  let (header,rhs) ← cut (Item.atCode 61) 0 0 [] rest
  let params ← parameters s.helpers s.sensitive limit header values
  _root_.guard (supportedRemoval params rhs)
  let sec := letters "_ensures"
  let seen := name :: s.seen
  let spec := name.drop (name.length - sec.length) == sec
  if let .group 40 args :: .arrow :: result := rhs then
    _root_.guard (s.allowFunctions && header.isEmpty && !spec && name.take 6 != letters "check_")
    let fields ← if args.isEmpty then some [] else parts 44 args
    -- Value parameters shadow outer constants even in the return type.
    let visibleValues := Query.hide (← fields.mapM parameterName) values
    let parse := expressionWith visibleValues s.helpers s.sensitive limit []
    let f ← FunctionAlias.signature parse fields result
    return {s with seen,functions := (name,f) :: s.functions}
  let parse := expressionWith values s.helpers s.sensitive limit (params.map Parameter.name)
  let parse := if params.isEmpty then FunctionAlias.expression s.functions parse else parse
  if name.take 6 == letters "check_" then
    _root_.guard (!spec && name.length > 6)
    let [.group 91 pair] := rhs | none
    let [actual,expected] ← parts 44 pair | none
    let job ← obligation ⟨name,params,← parse actual⟩ ⟨name,params,← parse expected⟩
    return {s with seen,pending := job :: s.pending}
  let d : Definition := ⟨name,params,← parse rhs⟩
  if spec then
    let base := name.take (name.length - sec.length)
    _root_.guard (s.seen.contains base)
    let original ← s.helpers.find? fun helper => helper.name == base
    let job ← obligation original d
    return {s with seen,pending := job :: s.pending}
  let sensitive := if removesOptional 64 rhs then name :: s.sensitive else s.sensitive
  return {s with seen,helpers := d :: s.helpers,sensitive}

def step (limit : Nat) (prior : State × Query.Context) (items : Items) :
    Option (State × Query.Context) := do
  if Query.starts items then
    return (prior.1, ← Query.extend (fun x => identifier x && Template.strictBinding x) prior.2 items)
  return (← statement limit prior.1 items prior.2, prior.2)

-- All resolved values originate in the prefix and are unique by name.
-- Type aliases and type parameters cannot displace a value binding.
def queryBinding (items : Items) : Option (Name × Query.Value) :=
  if Query.starts items then
    Query.declaration (fun x => identifier x && Template.strictBinding x) items
  else none

private theorem step_values {limit : Nat} {before after : State × Query.Context} {items : Items}
    (distinct : (before.2.map Prod.fst).Nodup) (ok : step limit before items = some after) :
    after.2.reverse = before.2.reverse ++ [items].filterMap queryBinding ∧
    (after.2.map Prod.fst).Nodup := by
  by_cases starts : Query.starts items = true
  · cases h : Query.extend (fun x => identifier x && Template.strictBinding x) before.2 items with
    | none => simp [step, starts, h] at ok
    | some values =>
      simp [step, starts, h] at ok
      subst after
      have nodup := Query.extend_nodup distinct h
      obtain ⟨entry,found,_,rfl⟩ := Query.extend_iff.mp h
      exact ⟨by simp [queryBinding, starts, found],nodup⟩
  · cases h : statement limit before.1 items before.2 with
    | none => simp [step, starts, h] at ok
    | some state =>
      simp [step, starts, h] at ok
      subst after
      exact ⟨by simp [queryBinding, starts],distinct⟩

theorem values_from_prefix {limit : Nat} {before after : State × Query.Context} {rows : List Items}
    (distinct : (before.2.map Prod.fst).Nodup) (ok : rows.foldlM (step limit) before = some after) :
    after.2.reverse = before.2.reverse ++ rows.filterMap queryBinding ∧
    (after.2.map Prod.fst).Nodup := by
  induction rows generalizing before with
  | nil => simp at ok; simp [← ok,distinct]
  | cons row rows ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨next,moved,done⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨head,fresh⟩ := step_values distinct moved
    obtain ⟨tail,safe⟩ := ih fresh done
    have names : [row].filterMap queryBinding ++ rows.filterMap queryBinding =
        (row :: rows).filterMap queryBinding :=
      (List.filterMap_append (f := queryBinding) (l := [row]) (l' := rows)).symm
    exact ⟨by rw [tail,head,List.append_assoc,names],safe⟩

theorem query_from_prefix {limit fuel : Nat} {initial : State} {after : State × Query.Context}
    {rows : List Items} {locals : List Name} {key : Name} {code : Code}
    (ok : rows.foldlM (step limit) (initial,[]) = some after)
    (parsed : expressionWith after.2 after.1.helpers after.1.sensitive (fuel+1) locals
      [.word (letters "typeof"), .word key] = some code) :
    ∃ row ∈ rows, ∃ value, queryBinding row = some (key,value) ∧
      ∀ env, code.eval env = some value.typeOf := by
  obtain ⟨value,present,eval⟩ := query_origin parsed
  have origin := List.mem_reverse.mpr present
  rw [(values_from_prefix (by simp) ok).1] at origin
  simp only [List.reverse_nil,List.nil_append,List.mem_filterMap] at origin
  obtain ⟨row,member,found⟩ := origin
  exact ⟨row,member,value,found,eval⟩

def declarations (tokens : List Token) : Option (List Job) := do
  -- Adjacent or separated closing angle brackets close type arguments.
  let ts ← group [] [] (tokens.filter fun token => token != .gap)
  let statements ← parts 59 ts
  let [] :: prior := statements.reverse | none
  let names ← (prior.reverse.filter fun ts => !Query.starts ts).mapM aliasName
  let required := Utility.Op.requiredObject.name
  let sensitive := if names.contains required then [] else [required]
  let (state,_) ← prior.reverse.foldlM (step (min 64 (tokens.length+1)))
    ({helpers := Utility.available names,sensitive,allowFunctions := FunctionAlias.unshadowed names}, [])
  _root_.guard (state.functions.isEmpty || FunctionAlias.adjacent tokens)
  let jobs := state.pending.reverse
  _root_.guard (!jobs.isEmpty && decide (jobs.map Job.name).Nodup)
  return jobs

end Reader

def jobs (text : List Nat) : Option (List Job) := do
  Reader.declarations (← Reader.tokenize text)

end Source.TypeLevel


namespace Source.TypeLevel

/- ProgramCorrect quantifies over all legal substitutions of each
   specification. Its definition does not use materialized result rows,
   verdicts or printed witnesses. The decision procedure is equivalent
   to this statement on every successfully elaborated input. -/

structure File where
  tasks : List Task
  deriving DecidableEq, Repr

def read (text : List Nat) : Option File := do
  let js ← jobs text
  return ⟨← js.mapM Job.prepare⟩

def Corresponds (text : List Nat) (f : File) : Prop :=
  ∃ js, jobs text = some js ∧ js.mapM Job.prepare = some f.tasks

def ProgramCorrect (text : List Nat) : Prop :=
  ∃ js, jobs text = some js ∧ ∀ j ∈ js, j.Holds

def File.names (f : File) : List Name := f.tasks.map Task.name
def File.counts (f : File) : List Nat := f.tasks.map fun t => t.rows.length
def File.verdicts (f : File) := f.tasks.map Task.failure
def File.findExact (f : File) := f.tasks.findSome? Task.failure
def File.decideAll (f : File) := f.findExact.isNone
def File.Correct (f : File) := ∀ t ∈ f.tasks, t.Holds

def CorrectAt (text : List Nat) (f : File) (i : Nat) : Prop :=
  Corresponds text f ∧ ∃ js j, jobs text = some js ∧ js[i]? = some j ∧
    f.names[i]? = some j.name ∧ j.Holds

def CounterexampleAt (text : List Nat) (f : File) (i : Nat) (w : Witness) : Prop :=
  Corresponds text f ∧ ∃ js j, jobs text = some js ∧ js[i]? = some j ∧
    f.names[i]? = some w.name ∧ j.Refutes w

def Failure (text : List Nat) (f : File) (w : Witness) : Prop :=
  Corresponds text f ∧ ∃ js, jobs text = some js ∧ ∃ j ∈ js, j.Refutes w

variable {text : List Nat} {f : File} {i : Nat} {w : Witness}

theorem read_iff : read text = some f ↔ Corresponds text f := by
  cases f with
  | mk ts =>
    constructor
    · intro ok
      obtain ⟨js,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨_,done,eq⟩ := Option.bind_eq_some_iff.mp ok
      cases eq
      exact ⟨js,parsed,done⟩
    · rintro ⟨js,parsed,done⟩
      simp [read,parsed,done]

theorem File.decide_iff : f.decideAll = true ↔ f.Correct := by
  simp [decideAll,findExact,Correct,List.findSome?_eq_none_iff,Task.failure_none]

theorem Corresponds.correct (h : Corresponds text f) :
    f.Correct ↔ ProgramCorrect text := by
  obtain ⟨js,parsed,done⟩ := h
  constructor
  · intro valid
    refine ⟨js,parsed,?_⟩
    intro j mem
    obtain ⟨t,listed,prepared⟩ := mapM_inputs done mem
    exact (Job.prepared_iff prepared).mp (valid t listed)
  · rintro ⟨other,otherParsed,valid⟩ t listed
    obtain rfl := Option.some.inj (parsed.symm.trans otherParsed)
    obtain ⟨j,mem,prepared⟩ := (mapM_values done t).mp listed
    exact (Job.prepared_iff prepared).mpr (valid j mem)

theorem program_iff (parsed : read text = some f) :
    f.decideAll = true ↔ ProgramCorrect text :=
  File.decide_iff.trans (read_iff.mp parsed).correct

theorem Corresponds.satisfies (h : Corresponds text f) (ok : f.decideAll = true) :
    ProgramCorrect text := (program_iff (read_iff.mpr h)).mp ok

theorem Corresponds.allProved (h : Corresponds text f)
    (ok : f.verdicts.all Option.isNone = true) : ProgramCorrect text := by
  apply h.correct.mp
  intro t mem
  exact Task.failure_none.mp (Option.isNone_iff_eq_none.mp
    (List.all_eq_true.mp ok _ (List.mem_map_of_mem mem)))

theorem exact_failure (parsed : read text = some f) (found : f.findExact = some w) :
    Failure text f w := by
  have h := read_iff.mp parsed
  refine ⟨h,?_⟩
  obtain ⟨js,src,done⟩ := h
  obtain ⟨before,t,after,eq,hit,_⟩ := List.findSome?_eq_some_iff.mp found
  obtain ⟨j,mem,ok⟩ := (mapM_values done t).mp (by simp [eq])
  exact ⟨js,src,j,mem,Task.failure_some ok hit⟩

theorem Failure.refutes (bad : Failure text f w) : ¬ProgramCorrect text := by
  obtain ⟨_,js,parsed,j,mem,wrong⟩ := bad
  rintro ⟨other,src,valid⟩
  obtain rfl := Option.some.inj (parsed.symm.trans src)
  exact wrong.invalid (valid j mem)

theorem mapM_total {α β : Type} {apply : α → Option β} {xs : List α}
    (ok : ∀ x ∈ xs, ∃ y, apply x = some y) : ∃ ys, xs.mapM apply = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,done⟩ := ok x (by simp)
    obtain ⟨ys,rest⟩ := ih fun a mem => ok a (List.mem_cons_of_mem _ mem)
    exact ⟨y :: ys,by simp [done,rest]⟩

theorem Job.Holds.prepares {j : Job} (ok : j.Holds) : ∃ t, j.prepare = some t := by
  have total : ∀ xs ∈ instantiations j.domains, ∃ row, j.run xs = some row := by
    intro xs mem
    obtain ⟨a,b,done,_⟩ := ok _ (instantiations_iff.mp mem)
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨_,done,rfl⟩⟩
  obtain ⟨rs,prepared⟩ := mapM_total total
  exact ⟨⟨j.name,rs⟩,by simp [prepare,prepared]⟩

theorem decide_iff :
    (read text).map File.decideAll = some true ↔ ProgramCorrect text := by
  constructor
  · intro ok
    obtain ⟨g,parsed,accepted⟩ := Option.map_eq_some_iff.mp ok
    exact (program_iff parsed).mp accepted
  · intro valid
    obtain ⟨js,parsed,ok⟩ := valid
    obtain ⟨ts,done⟩ := mapM_total fun j mem => (ok j mem).prepares
    have readBack : read text = some ⟨ts⟩ := read_iff.mpr ⟨js,parsed,done⟩
    exact Option.map_eq_some_iff.mpr
      ⟨_,readBack,(program_iff readBack).mpr ⟨js,parsed,ok⟩⟩

def Verdict (j : Job) : Option Witness → Prop
  | none => j.Holds
  | some witness => j.Refutes witness ∧ ¬j.Holds

theorem Corresponds.verdictAt (h : Corresponds text f) {obs : Option Witness}
    (observed : f.verdicts[i]? = some obs) :
    ∃ js j, jobs text = some js ∧ js[i]? = some j ∧ f.names[i]? = some j.name ∧ Verdict j obs := by
  obtain ⟨js,parsed,done⟩ := h
  rw [File.verdicts,List.getElem?_map] at observed
  obtain ⟨t,at_i,rfl⟩ := Option.map_eq_some_iff.mp observed
  obtain ⟨j,entry,prepared⟩ := (Source.mapM_at Job.prepare done i t).mp at_i
  refine ⟨js,j,parsed,entry,by simp [File.names,at_i,(Job.prepared prepared).1],?_⟩
  cases out : t.failure with
  | none => exact (Job.prepared_iff prepared).mp (Task.failure_none.mp out)
  | some w =>
    have bad := Task.failure_some prepared out
    exact ⟨bad,bad.invalid⟩

theorem Corresponds.correctAt (h : Corresponds text f) (ok : f.verdicts[i]? = some none) :
    CorrectAt text f i := ⟨h,h.verdictAt ok⟩

theorem Corresponds.exposesAt (h : Corresponds text f)
    (bad : f.verdicts[i]? = some (some w)) : CounterexampleAt text f i w := by
  obtain ⟨js,j,src,entry,name,wrong,_⟩ := h.verdictAt bad
  have same : j.name = w.name := by
    obtain ⟨_,_,_,_,_,rfl⟩ := wrong
    rfl
  exact ⟨h,js,j,src,entry,name.trans (congrArg some same),wrong⟩

theorem Corresponds.refutedAt (h : Corresponds text f)
    (bad : f.verdicts[i]? = some (some w)) : ¬CorrectAt text f i := by
  obtain ⟨js,j,src,entry,_,_,wrong⟩ := h.verdictAt bad
  rintro ⟨_,other,k,parsed,found,_,ok⟩
  obtain rfl := Option.some.inj (src.symm.trans parsed)
  obtain rfl := Option.some.inj (entry.symm.trans found)
  exact wrong ok

theorem Corresponds.refutedProgram (h : Corresponds text f)
    (bad : f.verdicts[i]? = some (some w)) : ¬ProgramCorrect text := by
  obtain ⟨_,js,j,src,entry,_,wrong⟩ := h.exposesAt bad
  exact Failure.refutes (f := f) (w := w) ⟨h,js,src,j,List.mem_of_getElem? entry,wrong⟩


theorem Corresponds.coverage (h : Corresponds text f) :
    ∃ js, jobs text = some js ∧ f.names = js.map Job.name ∧
      f.counts = js.map (fun j => 2 ^ j.domains.flatten.length) ∧
      f.verdicts.length = js.length := by
  obtain ⟨js,parsed,done⟩ := h
  have names : f.names = js.map Job.name :=
    mapped_eq done _ _ (fun _ _ ok => (Job.prepared ok).1)
  exact ⟨js,parsed,names,mapped_eq done _ _ (fun _ _ ok => Job.count ok),
    by simpa [File.verdicts,File.names] using congrArg List.length names⟩

end Source.TypeLevel
