import TypeLevelSemantics

/- Indexed access to a sequence type. A tuple has one statically
   known length. An array has a number index signature. The rules
   here concern type expressions and do not predict runtime bounds
   or the result of reading a property from an object. -/
namespace Source.TypeLevel.SequenceIndex

def lengthKey : Text := textUnits "length"

-- Re-render the proposed index before accepting it. Nondecimal digits,
-- leading zeros and signs cannot be silently ignored by the fold.
def decimal (key : Text) : Option Nat := do
  _root_.guard (key.length ≤ 16)
  let n := key.foldl (fun n u => 10 * n + (u.toNat - 48)) 0
  if n ≤ 9007199254740991 ∧ key = textUnits (toString n) then some n else none

theorem decimal_exact {key : Text} {i : Nat} (ok : decimal key = some i) :
    i ≤ 9007199254740991 ∧ key = textUnits (toString i) := by
  unfold decimal at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok
  · cases ok
    assumption
  · contradiction

def namedSlot (slots : List Slot) (key : Text) : Option Slot :=
  (decimal key).bind fun i => slots[i]?

def numericSignature : Part → Bool
  | .array .. | .tuple .. | .scalar .string | .scalar (.str _) => true
  | _ => false

-- On a type with a numeric index signature, never is assignable to
-- number. Lookup selects the signature, including for a nonempty tuple.
-- A record with only named members has no such signature.
def resolved (keys : Ty) : Ty :=
  if keys.isEmpty then [.scalar .number] else keys

theorem resolve_never : resolved [] = [.scalar .number] := rfl

theorem resolve_key (k : Part) (ks : Ty) : resolved (k :: ks) = k :: ks := rfl

def arrayRead (values : Slot) : Part → Option Slot
  | .scalar .number => some values
  | .scalar (.num n) => if 0 ≤ n then some values else none
  | .scalar (.str key) =>
    if key == lengthKey then some [.number] else (decimal key).map fun _ => values
  | _ => none

def read : Part → Part → Option Slot
  | .array _ values, k => arrayRead values k
  | .scalar .string, k | .scalar (.str _), k => arrayRead [.string] k
  | .tuple _ slots, .scalar .number => some slots.flatten
  | .tuple _ slots, .scalar (.num n) => if 0 ≤ n then slots[n.toNat]? else none
  | .tuple _ slots, .scalar (.str key) =>
    if key == lengthKey then some [.num slots.length] else namedSlot slots key
  | _,_ => none

theorem array_number (r : Bool) (values : Slot) :
    read (.array r values) (.scalar .number) = some values := rfl

theorem array_at (r : Bool) (values : Slot) (i : Nat) :
    read (.array r values) (.scalar (.num i)) = some values := by simp [read,arrayRead]

theorem tuple_number (r : Bool) (slots : List Slot) :
    read (.tuple r slots) (.scalar .number) = some slots.flatten := rfl

theorem tuple_at (r : Bool) (slots : List Slot) (i : Nat) :
    read (.tuple r slots) (.scalar (.num i)) = slots[i]? := by simp [read]

theorem named_position {slots : List Slot} {key : Text} {s : Slot}
    (ok : namedSlot slots key = some s) :
    ∃ i < slots.length, key = textUnits (toString i) ∧ slots[i]? = some s := by
  obtain ⟨i,selected,found⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨i,(List.getElem?_eq_some_iff.mp found).choose,(decimal_exact selected).2,found⟩

theorem array_named {key : Text} {i : Nat} (r : Bool) (s : Slot)
    (hit : decimal key = some i) (distinct : key ≠ lengthKey) :
    read (.array r s) (.scalar (.str key)) = some s := by simp [read,arrayRead,distinct,hit]

theorem array_length (r : Bool) (s : Slot) :
    read (.array r s) (.scalar (.str lengthKey)) = some [.number] := by simp [read,arrayRead]

theorem text_number (s : Text) :
    read (.scalar (.str s)) (.scalar .number) = some [.string] := rfl

theorem text_length (s : Text) :
    read (.scalar (.str s)) (.scalar (.str lengthKey)) = some [.number] := by
  simp [read,arrayRead]

theorem tuple_length (r : Bool) (slots : List Slot) :
    read (.tuple r slots) (.scalar (.str lengthKey)) = some [.num slots.length] := by simp [read]

-- Every alternative must admit every key. In particular, a successful
-- lookup on the first branch cannot mask a missing slot in the next.
def pairs (src keys : Ty) : List (Part × Part) :=
  src.flatMap fun p => keys.map (p,·)

theorem pair_iff {src keys : Ty} {p k : Part} :
    (p,k) ∈ pairs src keys ↔ p ∈ src ∧ k ∈ keys := by simp [pairs]

def project (src keys : Ty) : Option Ty := do
  let slots ← (pairs src keys).mapM (fun pair => read pair.1 pair.2)
  return normalize (slots.flatten.map Part.scalar)

theorem empty_source (keys : Ty) : project [] keys = some [] := by simp [project,pairs,normalize]

theorem covered {src keys out : Ty} {p key : Part}
    (ok : project src keys = some out) (branch : p ∈ src) (asked : key ∈ keys) :
    ∃ s, read p key = some s := by
  obtain ⟨slots,done,_⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s,_,hit⟩ := mapM_inputs done (pair_iff.mpr ⟨branch,asked⟩)
  exact ⟨s,hit⟩

theorem tuple_bound {src keys out : Ty} {r : Bool} {slots : List Slot} {i : Nat}
    (ok : project src keys = some out) (branch : .tuple r slots ∈ src)
    (asked : .scalar (.num i) ∈ keys) : i < slots.length := by
  obtain ⟨s,hit⟩ := covered ok branch asked
  rw [tuple_at] at hit
  exact (List.getElem?_eq_some_iff.mp hit).choose

theorem project_exact {src keys out : Ty} (ok : project src keys = some out) (q : Part) :
    Admits out q ↔ ∃ p ∈ src, ∃ k ∈ keys, ∃ s, read p k = some s ∧
        ∃ a ∈ s, q.fits (.scalar a) = true := by
  obtain ⟨slots,done,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  rw [normalize_exact _ q]
  constructor
  · rintro ⟨_,member,fit⟩
    obtain ⟨a,inside,rfl⟩ := List.mem_map.mp member
    obtain ⟨s,found,here⟩ := List.mem_flatten.mp inside
    obtain ⟨⟨p,k⟩,pair,hit⟩ := (mapM_values done _).mp found
    obtain ⟨branch,key⟩ := pair_iff.mp pair
    exact ⟨p,branch,k,key,s,hit,a,here,fit⟩
  · rintro ⟨p,branch,k,key,s,hit,a,here,fit⟩
    have found := (mapM_values done s).mpr ⟨(p,k),pair_iff.mpr ⟨branch,key⟩,hit⟩
    exact ⟨_,List.mem_map_of_mem (List.mem_flatten.mpr ⟨s,found,here⟩),fit⟩

theorem tuple_union {r : Bool} {slots : List Slot} {out : Ty}
    (ok : project [.tuple r slots] [.scalar .number] = some out) (q : Part) :
    Admits out q ↔ ∃ s ∈ slots, ∃ a ∈ s, q.fits (.scalar a) = true := by
  rw [project_exact ok]
  simp only [List.mem_singleton, exists_eq_left, tuple_number, Option.some.injEq, exists_eq_left',
    List.mem_flatten]
  constructor
  · rintro ⟨a,⟨s,mem,found⟩,fit⟩
    exact ⟨s,mem,a,found,fit⟩
  · rintro ⟨s,mem,a,found,fit⟩
    exact ⟨a,⟨s,mem,found⟩,fit⟩

end Source.TypeLevel.SequenceIndex

namespace Source.TypeLevel

def propertyAccess (src ks : Ty) : Option Ty :=
  if src.any SequenceIndex.numericSignature then
    SequenceIndex.project src (SequenceIndex.resolved ks)
  else indexed src ks

theorem propertyAccess_index_never {src : Ty} (select : src.any SequenceIndex.numericSignature = true) :
    propertyAccess src [] = propertyAccess src [.scalar .number] := by
  simp [propertyAccess,select,SequenceIndex.resolved]

theorem propertyAccess_index_exact {src ks out : Ty}
    (select : src.any SequenceIndex.numericSignature = true)
    (ok : propertyAccess src ks = some out) (q : Part) :
    Admits out q ↔ ∃ p ∈ src, ∃ k ∈ SequenceIndex.resolved ks,
      ∃ s, SequenceIndex.read p k = some s ∧ ∃ a ∈ s, q.fits (.scalar a) = true := by
  simp only [propertyAccess,select,ite_true] at ok
  exact SequenceIndex.project_exact ok q

theorem propertyAccess_records {src : Ty} (rows : ∀ p ∈ src, p.isRecord = true) (ks : Ty) :
    propertyAccess src ks = indexed src ks := by
  have absent : src.any SequenceIndex.numericSignature = false := by
    rw [List.any_eq_false]
    intro p listed
    have record := rows p listed
    cases p <;> simp [SequenceIndex.numericSignature,Part.isRecord] at record ⊢
  simp [propertyAccess,absent]

def Code.property (x keys : Code) : Code where
  eval env := do propertyAccess (← x.eval env) (← keys.eval env)

end Source.TypeLevel
