import Structural
import Nullish

namespace Structural

def InUnion (rows : List Shape) (o : Object) : Prop := ∃ r ∈ rows, Models r o

end Structural

/- A source record with a broad boolean property can be covered jointly
   by several target variants. Test every boolean specialization and
   construct a counterexample if no target accepts one of them. -/
namespace Structural.Union
open Primitive

def choices : Field → List Field
  | .boolean => [.flag false, .flag true]
  | f => [f]

theorem choices_iff (f : Field) (v : Value) :
    Accepts f v ↔ ∃ t ∈ choices f, Accepts t v := by
  cases f <;> cases v <;> simp [Accepts, choices]

def expand : Shape → List Shape
  | [] => [[]]
  | (k, f) :: s =>
    (choices f).flatMap fun t => (expand s).map (fun r => (k, t) :: r)

theorem expand_cons {r s : Shape} {k : Key} {f : Field} :
    r ∈ expand ((k, f) :: s) ↔ ∃ t ∈ choices f, ∃ tail ∈ expand s, (k, t) :: tail = r := by
  simp only [expand, List.mem_flatMap, List.mem_map]

theorem expanded {s r : Shape} (mem : r ∈ expand s) :
    r.map Prod.fst = s.map Prod.fst ∧ ∀ p ∈ r, p.2 ≠ .boolean := by
  induction s generalizing r with
  | nil => simp [expand] at mem; simp [mem]
  | cons p s ih =>
    obtain ⟨k, f⟩ := p
    obtain ⟨t, ht, tail, hr, rfl⟩ := expand_cons.mp mem
    obtain ⟨keys, literals⟩ := ih hr
    refine ⟨by simp [keys], ?_⟩
    intro field member
    rcases List.mem_cons.mp member with rfl | hm
    · change t ≠ .boolean
      intro eq
      subst t
      cases f <;> simp [choices] at ht
    · exact literals field hm

theorem cons_models {s : Shape} {o : Object} {k : Key} {f : Field} :
    Models ((k,f) :: s) o ↔ (∃ x, o k = some x ∧ Accepts f x) ∧ Models s o := by
  constructor
  · intro h
    exact ⟨h k f List.mem_cons_self, fun _ _ hm => h _ _ (List.mem_cons_of_mem _ hm)⟩
  · rintro ⟨first, rest⟩ key t member
    rcases List.mem_cons.mp member with eq | hm
    · cases eq; exact first
    · exact rest _ _ hm

theorem expands_exactly (s : Shape) (o : Object) : Models s o ↔ InUnion (expand s) o := by
  induction s with
  | nil => simp [InUnion, expand]
  | cons p s ih =>
    obtain ⟨k, f⟩ := p
    rw [cons_models, ih]
    constructor
    · rintro ⟨⟨x, found, valid⟩, r, hr, model⟩
      obtain ⟨t, ht, accepts⟩ := (choices_iff f x).mp valid
      exact ⟨_, expand_cons.mpr ⟨t, ht, r, hr, rfl⟩, cons_models.mpr ⟨⟨x, found, accepts⟩, model⟩⟩
    · rintro ⟨r, hr, model⟩
      obtain ⟨t, ht, rest, mem, rfl⟩ := expand_cons.mp hr
      obtain ⟨⟨x, found, accepts⟩, tail⟩ := cons_models.mp model
      exact ⟨⟨x, found, (choices_iff f x).mpr ⟨t, ht, accepts⟩⟩, rest, mem, tail⟩

-- A string longer than every target label avoids all singleton strings
-- at once. All other remaining fields already admit a single test value.
def width : Field → Nat
  | .label s => s.val.length
  | _ => 0

def bound : Shape → Nat
  | [] => 1
  | (_, f) :: s => max (width f + 1) (bound s)

theorem bound_valid (s : Shape) : bound s < JSText.limit := by
  induction s with
  | nil => decide
  | cons p rest ih =>
    obtain ⟨k, f⟩ := p
    rw [bound, Nat.max_lt]
    refine ⟨?_, ih⟩
    cases f with
    | label l => exact l.property
    | _ => simp [width]

theorem width_lt {s : Shape} {p : Key × Field} (h : p ∈ s) : width p.2 < bound s := by
  induction s with
  | nil => contradiction
  | cons head s ih =>
    obtain ⟨key, f⟩ := head
    rw [bound]
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left ..)
    · exact Nat.lt_of_lt_of_le (ih hm) (Nat.le_max_right ..)

def probe (n : Nat) : Field → Value
  | .text => .str (List.replicate n 0)
  | f => exampleFor f .boolean

theorem probe_accepts (n : Nat) (f : Field) : Accepts f (probe n f) := by
  cases f <;> simp [probe, exampleFor, Accepts]

theorem probe_complete {n : Nat} {src dst : Field} (fixed : src ≠ .boolean)
    (long : width dst < n) (accepted : Accepts dst (probe n src)) : covers src dst = true := by
  cases src <;> cases dst <;> simp_all [covers, Accepts, probe, exampleFor, width, Subtype.ext_iff]

def witness (r : Shape) (ts : List Shape) : Object :=
  fun key => (r.lookup key).map (probe (bound ts.flatten))

theorem witness_models {r : Shape} (nd : (r.map Prod.fst).Nodup) (ts : List Shape) :
    Models r (witness r ts) := by
  intro key f mem
  exact ⟨probe (bound ts.flatten) f, by simp [witness, lookup_of_mem nd mem], probe_accepts ..⟩

theorem witness_complete {s r : Shape} {ts : List Shape} (expandedRow : r ∈ expand s)
    (accepted : InUnion ts (witness r ts)) : ∃ t ∈ ts, compatible r t = true := by
  obtain ⟨t, ht, model⟩ := accepted
  refine ⟨t, ht, ?_⟩
  rw [compatible, List.all_eq_true]
  rintro ⟨key, target⟩ mem
  obtain ⟨x, found, valid⟩ := model _ _ mem
  obtain ⟨f, lookup, rfl⟩ := Option.map_eq_some_iff.mp found
  have long := width_lt (List.mem_flatten.mpr ⟨t, ht, mem⟩)
  exact (Option.any_eq_true ..).mpr ⟨f, lookup,
    probe_complete ((expanded expandedRow).2 _ (lookup_mem lookup)) long valid⟩

def covered (s : Shape) (ts : List Shape) : Bool :=
  (expand s).all fun r => ts.any (compatible r)

theorem covered_iff (s : Shape) (ts : List Shape) (nd : (s.map Prod.fst).Nodup) :
    covered s ts = true ↔ ∀ o, Models s o → InUnion ts o := by
  simp only [covered, List.all_eq_true, List.any_eq_true]
  constructor
  · intro compatibleRows o model
    obtain ⟨r, hr, matched⟩ := (expands_exactly s o).mp model
    obtain ⟨t, ht, ok⟩ := compatibleRows _ hr
    have keys : (r.map Prod.fst).Nodup := by rwa [(expanded hr).1]
    exact ⟨t, ht, (compatible_iff _ _ keys).mp ok o matched⟩
  · intro inclusion r hr
    have keys : (r.map Prod.fst).Nodup := by rwa [(expanded hr).1]
    exact witness_complete hr (inclusion _ ((expands_exactly _ _).mpr ⟨r, hr, witness_models keys ts⟩))

theorem uncovered_iff (s : Shape) (ts : List Shape) (nd : (s.map Prod.fst).Nodup) :
    covered s ts = false ↔ ∃ o, Models s o ∧ ¬ InUnion ts o := by
  rw [← Bool.not_eq_true, covered_iff _ _ nd]
  simp

theorem witness_valid (r : Shape) (ts : List Shape) (k : Key) (x : Value)
    (found : witness r ts k = some x) : x.Valid := by
  obtain ⟨f, _, rfl⟩ := Option.map_eq_some_iff.mp found
  cases f <;> simp [probe, exampleFor, JSText.literal_valid, bound_valid]

theorem countermodel (s : Shape) (ts : List Shape) (nd : (s.map Prod.fst).Nodup)
    (failed : covered s ts = false) :
    ∃ o, Models s o ∧ (∀ k x, o k = some x → x.Valid) ∧ ¬ InUnion ts o := by
  rw [← Bool.not_eq_true, covered, List.all_eq_true] at failed
  obtain ⟨r, bad⟩ := Classical.not_forall.mp failed
  have hr := Classical.byContradiction fun h => bad (fun member => (h member).elim)
  have keys : (r.map Prod.fst).Nodup := by rwa [(expanded hr).1]
  refine ⟨witness r ts, (expands_exactly _ _).mpr ⟨r, hr, witness_models keys ts⟩,
    witness_valid r ts, ?_⟩
  exact fun accepted => bad fun _ => List.any_eq_true.mpr (witness_complete hr accepted)

-- At execution time inspect the actual flag once for the selected row.
def pick : Field → Option Value → Field
  | .boolean, some (.bool b) => .flag b
  | .boolean, _ => .flag false
  | f, _ => f

def specialize (s : Shape) (o : Object) : Shape :=
  s.map fun p => (p.1, pick p.2 (o p.1))

theorem pick_mem (f : Field) (v : Option Value) : pick f v ∈ choices f := by
  cases f <;> try rfl
  all_goals cases v with
    | none => simp [pick, choices]
    | some x => cases x <;> simp [pick, choices]

theorem specialized (s : Shape) (o : Object) : specialize s o ∈ expand s := by
  induction s with
  | nil => exact List.mem_cons_self
  | cons p s ih =>
    obtain ⟨k, f⟩ := p
    exact expand_cons.mpr ⟨_, pick_mem f (o k), _, ih, rfl⟩

theorem specializes {s : Shape} {o : Object} (model : Models s o) :
    Models (specialize s o) o := by
  induction s with
  | nil => exact model
  | cons p s ih =>
    obtain ⟨k, f⟩ := p
    obtain ⟨⟨x, found, h⟩, tail⟩ := cons_models.mp model
    refine cons_models.mpr ⟨⟨x, found, ?_⟩, ih tail⟩
    change Accepts (pick f (o k)) x
    rw [found]
    cases f <;> cases x <;> simp_all [Accepts, pick]

-- Prefer a single compatible target when it exists. Its proof needs no
-- case split on any unrelated boolean fields.
def fits (s : Shape) (ts : List Shape) : Bool := ts.any (compatible s) || covered s ts

theorem fits_iff (s : Shape) (ts : List Shape) (nd : (s.map Prod.fst).Nodup) :
    fits s ts = true ↔ ∀ o, Models s o → InUnion ts o := by
  rw [fits, Bool.or_eq_true, List.any_eq_true, covered_iff _ _ nd]
  constructor
  · rintro (⟨t, ht, ok⟩ | h)
    · exact fun o model => ⟨t, ht, (compatible_iff s t nd).mp ok o model⟩
    · exact h
  · exact Or.inr

def matched (s : Shape) (o : Object) (ts : List Shape) : Shape :=
  if ts.any (compatible s) then s else specialize s o

theorem matched_ok (s : Shape) (ts : List Shape) (o : Object)
    (nd : (s.map Prod.fst).Nodup) (model : Models s o) (ok : fits s ts = true) :
    ((matched s o ts).map Prod.fst).Nodup ∧ Models (matched s o ts) o ∧
      ts.any (compatible (matched s o ts)) = true := by
  rw [matched]
  split
  · exact ⟨nd, model, by assumption⟩
  · rename_i no
    have h : covered s ts = true := (Bool.or_eq_true .. |>.mp ok).resolve_left no
    have mem := specialized s o
    refine ⟨by rwa [(expanded mem).1], specializes model, ?_⟩
    exact List.all_eq_true.mp h _ mem

end Structural.Union
