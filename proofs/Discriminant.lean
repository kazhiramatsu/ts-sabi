import RecordSchema
import Truth

/- Refinement of a union of records by literal-valued discriminants. A
   branch may mention a property that exists only after an earlier test.
   Evaluation short-circuits before attempting to inspect that property. -/
namespace Structural

inductive Literal where
  | text (value : List UInt16)
  | flag (value : Bool)
  deriving DecidableEq

def fieldLiteral : Field → Option Literal
  | .label v => some (.text v)
  | .flag b => some (.flag b)
  | _ => none

def valueLiteral : Primitive.Value → Option Literal
  | .str v => some (.text v)
  | .bool b => some (.flag b)
  | _ => none

def known (row : Shape) (key : Key) := (row.lookup key).bind fieldLiteral
def actual (o : Object) (key : Key) := (o key).bind valueLiteral

theorem literal_matches {row : Shape} {o : Object} (h : Models row o)
    (key : Key) (v : Literal) (read : known row key = some v) : actual o key = some v := by
  obtain ⟨field, member, lit⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨value, found, ok⟩ := h key field (lookup_mem member)
  rw [actual, found, Option.bind_some]
  cases field <;> cases value <;> simp_all [Accepts, fieldLiteral, valueLiteral]

def Literal.truth : Literal → Bool
  | .flag b => b
  | .text s => !s.isEmpty

theorem literal_truth (v : Primitive.Value) (l : Literal) (known : valueLiteral v = some l) :
    v.truthy = l.truth := by
  cases v <;> simp [valueLiteral] at known <;> subst l <;> rfl

inductive Test where
  | truth (key : Key)
  | equals (key : Key) (v : Literal)
  | negate (x : Test)
  | both (x y : Test)
  | either (x y : Test)
  deriving DecidableEq

namespace Test

def eval (read : Key → Option Literal) : Test → Option Bool
  | .truth k => (read k).map Literal.truth
  | .equals k v => (read k).map fun x => decide (x = v)
  | .negate x => (eval read x).map Bool.not
  | .both x y => do if ← eval read x then eval read y else some false
  | .either x y => do if ← eval read x then some true else eval read y

theorem agrees {row : Shape} {o : Object} (h : Models row o)
    (t : Test) (b : Bool) (predicted : eval (known row) t = some b) :
    eval (actual o) t = some b := by
  induction t generalizing b with
  | truth key =>
    obtain ⟨lit, found, rfl⟩ := Option.map_eq_some_iff.mp predicted
    rw [eval, literal_matches h _ _ found]
    rfl
  | equals key v =>
    obtain ⟨lit, found, rfl⟩ := Option.map_eq_some_iff.mp predicted
    rw [eval, literal_matches h _ _ found]
    rfl
  | negate x ih =>
    obtain ⟨v, found, rfl⟩ := Option.map_eq_some_iff.mp predicted
    rw [eval, ih _ found]
    rfl
  | both x y ix iy | either x y ix iy =>
    rw [eval] at predicted ⊢
    obtain ⟨v, found, result⟩ := Option.bind_eq_some_iff.mp predicted
    rw [ix v found]
    cases v <;> first | exact result | exact iy b result

-- The whole union must be decidable on the executed paths. An unknown
-- test cannot silently discard an alternative from the result.
def select (t : Test) (answer : Bool) : List Shape → Option (List Shape)
  | [] => some []
  | row :: rows => do
    let b ← eval (known row) t
    let rest ← select t answer rows
    some (if b = answer then row :: rest else rest)

variable {t : Test} {b : Bool} {rows selected : List Shape} {row : Shape} {o : Object}

theorem select_mem (ok : select t b rows = some selected) (h : Models row o) :
    row ∈ selected ↔ row ∈ rows ∧ eval (actual o) t = some b := by
  induction rows generalizing selected with
  | nil => simp [select] at ok; simp [ok]
  | cons r rs ih =>
    rw [select] at ok
    obtain ⟨v, predicted, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, ht, ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    by_cases same : row = r
    · subst r
      have value := agrees h t v predicted
      by_cases matchValue : v = b
      · simp [matchValue, value]
      · simp [matchValue, ih ht, value]
    · split <;> simp [same, ih ht]

theorem exact_branch (ok : select t b rows = some selected) (o : Object) :
    InUnion selected o ↔ InUnion rows o ∧ eval (actual o) t = some b := by
  constructor
  · rintro ⟨r, hr, model⟩
    obtain ⟨mem, test⟩ := (select_mem ok model).mp hr
    exact ⟨⟨r, mem, model⟩, test⟩
  · rintro ⟨⟨r, mem, model⟩, test⟩
    exact ⟨r, (select_mem ok model).mpr ⟨mem, test⟩, model⟩

theorem select_sublist (ok : select t b rows = some selected) : selected.Sublist rows := by
  induction rows generalizing selected with
  | nil => simp [select] at ok; simp [ok]
  | cons r rs ih =>
    rw [select] at ok
    obtain ⟨v, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, ht, ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    split
    · exact (ih ht).cons_cons _
    · exact (ih ht).cons _

-- On a true conjunction the right-hand side is evaluated only on the
-- true branch of the left-hand side. An analogous identity holds for
-- the false branch of a disjunction, including failed inspections.
theorem select_both (x y : Test) (rs : List Shape) :
    select (.both x y) true rs = (select x true rs).bind (select y true) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases hx : eval (known r) x with
    | none => simp [select, eval, hx]
    | some b =>
      cases b <;> cases hr : select x true rs <;> cases hy : eval (known r) y <;>
        simp [select, eval, hx, ih, hr, hy]

theorem select_either (x y : Test) (rs : List Shape) :
    select (.either x y) false rs = (select x false rs).bind (select y false) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases hx : eval (known r) x with
    | none => simp [select, eval, hx]
    | some b =>
      cases b <;> cases hr : select x false rs <;> cases hy : eval (known r) y <;>
        simp [select, eval, hx, ih, hr, hy]

theorem defined (ok : select t b rows = some selected) (input : InUnion rows o) :
    ∃ answer, eval (actual o) t = some answer := by
  induction rows generalizing selected with
  | nil => simp [InUnion] at input
  | cons r rs ih =>
    rw [select] at ok
    obtain ⟨v, predicted, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, ht, _⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨row, mem, model⟩ := input
    rcases List.mem_cons.mp mem with rfl | hm
    · exact ⟨v, agrees model _ _ predicted⟩
    · exact ih ht ⟨row, hm, model⟩

theorem partition {yes no : List Shape} (left : select t true rows = some yes)
    (right : select t false rows = some no) (o : Object) :
    (InUnion rows o ↔ InUnion yes o ∨ InUnion no o) ∧ ¬ (InUnion yes o ∧ InUnion no o) := by
  rw [exact_branch left, exact_branch right]
  constructor
  · constructor
    · intro input
      obtain ⟨b, eq⟩ := defined left input
      cases b
      · exact .inr ⟨input, eq⟩
      · exact .inl ⟨input, eq⟩
    · exact fun h => h.elim And.left And.left
  · rintro ⟨⟨_, one⟩, ⟨_, two⟩⟩
    rw [one] at two
    cases two

theorem empty_iff (ok : select t b rows = some selected)
    (distinct : ∀ r ∈ rows, (r.map Prod.fst).Nodup) :
    selected = [] ↔ ∀ o, InUnion rows o → eval (actual o) t ≠ some b := by
  constructor
  · rintro rfl o input hit
    obtain ⟨_, h, _⟩ := (exact_branch ok o).mpr ⟨input, hit⟩
    contradiction
  · intro none
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    have nd := distinct r ((select_sublist ok).subset hr)
    have model := test_models r nd .boolean
    obtain ⟨input, hit⟩ := (exact_branch ok _).mp ⟨r, hr, model⟩
    exact none _ input hit

end Test
end Structural

namespace Source.Scalar.Schema
open Structural

theorem active_models (s : Schema) (v : s.Payload) (nd : s.distinct = true) :
    s.active v ∈ s.rows ∧ Models (s.active v) (s.object v) := by
  obtain ⟨r, hr, x, eq⟩ := s.inspect_row v
  simp only [distinct, List.all_eq_true, decide_eq_true_eq] at nd
  unfold active object view
  rw [eq]
  exact ⟨hr, Row.models _ _ (nd r hr)⟩

theorem active_narrowed (s : Schema) (v : s.Payload) (nd : s.distinct = true)
    {t : Test} {b : Bool} {filtered : List Shape} (ok : t.select b s.rows = some filtered) :
    s.active v ∈ filtered ↔ Test.eval (actual (s.object v)) t = some b := by
  obtain ⟨member, model⟩ := s.active_models v nd
  rw [Test.select_mem ok model, and_iff_right member]

end Source.Scalar.Schema
