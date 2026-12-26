import GuardSource
import Flow

/- Primitive unions have a canonical order and a nonempty domain. Their
   parameters retain arbitrary payloads, including every valid number. -/
namespace Source.Scalar
open Primitive

structure Domain where
  first : Atom
  rest : List Atom
  deriving DecidableEq

def Domain.tags (d : Domain) := d.first :: d.rest

def Domain.ofList : List Atom → Option Domain
  | [] => none
  | a :: rest => some ⟨a, rest⟩

def Domain.all : List Atom := [.str, .num, .big, .bool, .sym, .null, .undef]

def Domain.select (f : Atom → Bool) := ofList (all.filter f)

def Domain.ofType (ty : Ty) := select (members ty).contains

theorem Domain.list_iff {xs : List Atom} {d : Domain} :
    ofList xs = some d ↔ xs = d.tags := by
  cases d
  cases xs <;> simp [ofList, tags]

theorem Domain.select_iff {f : Atom → Bool} {d : Domain} (h : select f = some d) (a : Atom) :
    a ∈ d.tags ↔ f a = true := by
  have member : a ∈ all := by cases a <;> decide
  rw [← list_iff.mp h, List.mem_filter, and_iff_right member]

theorem Domain.accepts_iff {t : Ty} {d : Domain} (h : ofType t = some d) (a : Atom) :
    a ∈ d.tags ↔ accepts t a := by
  rw [select_iff h a, List.contains_iff_mem, members_spec]

theorem Domain.example (d : Domain) :
    (representative d.first).Valid ∧ (representative d.first).tag ∈ d.tags := by
  exact ⟨representative_valid _, by rw [tag_onto]; exact List.mem_cons_self⟩

def Domain.refine (d : Domain) (c : Flow.Condition) (b : Bool) : Domain :=
  (ofList (d.tags.filter fun a => Flow.may a b c)).getD d

theorem Domain.covers (d : Domain) (c : Flow.Condition) (b : Bool) :
    Flow.covers d.tags (d.refine c b).tags c b = true := by
  rw [Flow.covers_iff]
  intro a input possible
  unfold refine
  cases h : ofList (d.tags.filter fun a => Flow.may a b c) with
  | none => exact input
  | some next =>
    change a ∈ next.tags
    rw [← list_iff.mp h, List.mem_filter]
    exact ⟨input, possible⟩

theorem Domain.retains (d : Domain) (c : Flow.Condition) (b : Bool)
    {v : Value} {x : Term Value} (value : x.eval = some v)
    (valid : v.tag ∈ d.tags) (possible : Flow.may v.tag b c = true) :
    (Term.restrictValue (d.refine c b).tags x).eval = some v :=
  Flow.retains (d.covers c b) _ _ value valid possible

def tagCode : Atom → Nat
  | .str => 0
  | .num => 1
  | .big => 2
  | .bool => 3
  | .sym => 4
  | .null => 5
  | .undef => 6

def Domain.encode (d : Domain) := d.tags.map tagCode

def Domain.decode (cs : List Nat) : Option Domain := do
  ofList (← cs.mapM fun i => all[i]?)

theorem Domain.decode_encode (d : Domain) : decode d.encode = some d := by
  have undo (as : List Atom) : (as.map tagCode).mapM (fun i => all[i]?) = some as := by
    induction as with
    | nil => rfl
    | cons a _ ih =>
      rw [List.map_cons, List.mapM_cons, ih]
      cases a <;> rfl
  simp only [decode, encode, undo]
  cases d; rfl

end Source.Scalar
