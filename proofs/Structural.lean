import Value
import NativeText

/- Width subtyping for stable, required fields. An object is a partial
   map, so a declared view may leave arbitrary other properties unobserved. -/
namespace Structural
open Primitive

abbrev Key := List UInt16

inductive Field where
  | text | number | big | boolean
  | label (s : JSText.Literal)
  | flag (b : Bool)
  deriving DecidableEq

def Accepts : Field → Value → Prop
  | .text, .str _ | .number, .num _ | .big, .big _ | .boolean, .bool _ => True
  | .label s, .str v => s.val = v
  | .flag b, .bool v => b = v
  | _, _ => False

def covers (s t : Field) : Bool :=
  match s, t with
  | .label _, .text | .flag _, .boolean => true
  | _, _ => decide (s = t)

-- When a field relation fails, choose a genuine source payload which
-- fails the target constraint, even when that constraint is a literal.
def exampleFor : Field → Field → Value
  | .text, .label s => .str (if s.val = [] then [0] else [])
  | .boolean, .flag b => .bool (!b)
  | .text, _ => .str []
  | .boolean, _ => .bool false
  | .number, _ => .num (.ord 0)
  | .big, _ => .big 0
  | .label s, _ => .str s
  | .flag b, _ => .bool b

theorem example_accepts (s t : Field) : Accepts s (exampleFor s t) := by
  cases s <;> cases t <;> simp [Accepts, exampleFor]

theorem example_complete (s t : Field) (hw : Accepts t (exampleFor s t)) :
    covers s t = true := by
  cases s <;> cases t <;> simp [covers, Accepts, exampleFor, Subtype.ext_iff] at hw ⊢ <;> grind

theorem covers_iff (s t : Field) :
    covers s t = true ↔ ∀ v, Accepts s v → Accepts t v := by
  constructor
  · intro h v hv
    cases s <;> cases t <;> cases v <;> simp_all [covers, Accepts, Subtype.ext_iff]
  · intro h
    exact example_complete _ _ (h _ (example_accepts s t))

abbrev Shape := List (Key × Field)
abbrev Object := Key → Option Value

def Models (s : Shape) (o : Object) : Prop :=
  ∀ k t, (k,t) ∈ s → ∃ v, o k = some v ∧ Accepts t v

def compatible (s t : Shape) : Bool :=
  t.all fun (k, target) => (s.lookup k).any (fun source => covers source target)

theorem lookup_mem {s : Shape} {k : Key} {f : Field} (h : s.lookup k = some f) :
    (k,f) ∈ s := by
  obtain ⟨l, r, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  simp

theorem lookup_of_mem {α : Type} {s : List (Key × α)} (hs : (s.map Prod.fst).Nodup)
    {k : Key} {f : α} (h : (k,f) ∈ s) : s.lookup k = some f := by
  induction s with
  | nil => simp at h
  | cons p ps ih =>
    rcases p with ⟨name, ty⟩
    simp only [List.map_cons, List.nodup_cons] at hs
    rcases List.mem_cons.mp h with eq | hm
    · cases eq; simp
    · have ne : k ≠ name := by
        intro he
        subst name
        exact hs.1 (List.mem_map.mpr ⟨(k,f), hm, rfl⟩)
      have hn : (k == name) = false := by simp [ne]
      simp [List.lookup_cons, hn, ih hs.2 hm]

def testObject (s : Shape) (target : Field) : Object :=
  fun k => (s.lookup k).map (fun f => exampleFor f target)

theorem test_models (s : Shape) (hs : (s.map Prod.fst).Nodup) (target : Field) :
    Models s (testObject s target) := by
  intro k f h
  exact ⟨_, by simp [testObject, lookup_of_mem hs h], example_accepts f target⟩

theorem compatible_iff (s t : Shape) (hs : (s.map Prod.fst).Nodup) :
    compatible s t = true ↔ ∀ o, Models s o → Models t o := by
  rw [compatible, List.all_eq_true]
  constructor
  · intro h o ho k target hm
    obtain ⟨f, hf, coversTarget⟩ := (Option.any_eq_true _ _).mp (h (k,target) hm)
    obtain ⟨v, hv, accepts⟩ := ho _ _ (lookup_mem hf)
    exact ⟨v, hv, (covers_iff _ _).mp coversTarget _ accepts⟩
  · rintro h ⟨k, target⟩ hm
    obtain ⟨v, hv, ht⟩ := h _ (test_models _ hs target) _ _ hm
    unfold testObject at hv
    cases he : s.lookup k with
    | none => simp [he] at hv
    | some f =>
      simp [he] at hv
      subst v
      exact (Option.any_eq_true _ _).mpr ⟨f, he, example_complete _ _ ht⟩

theorem compatible_trans (s t u : Shape) (hs : (s.map Prod.fst).Nodup)
    (ht : (t.map Prod.fst).Nodup)
    (st : compatible s t = true) (tu : compatible t u = true) : compatible s u = true :=
  (compatible_iff s u hs).mpr fun o h =>
    (compatible_iff t u ht).mp tu o ((compatible_iff s t hs).mp st o h)

theorem incompatible_iff (s t : Shape) (hs : (s.map Prod.fst).Nodup) :
    compatible s t = false ↔ ∃ o, Models s o ∧ ¬ Models t o := by
  rw [← Bool.not_eq_true, compatible_iff _ _ hs]
  simp

-- The generated converter has two obligations. The declared target must
-- hold and each projected property must retain the original payload.
abbrev View := List (Key × Value)
def Projection (s t : Shape) (src dst : View) : Prop :=
  (∀ o, Models s o → Models t o) ∧ dst.Sublist src

theorem project {s t : Shape} {src dst : View}
    (hs : (s.map Prod.fst).Nodup) (h : compatible s t = true)
    (values : dst.Sublist src) : Projection s t src dst :=
  ⟨(compatible_iff s t hs).mp h, values⟩

theorem preserves_field {s t : Shape} {src dst : View} (h : Projection s t src dst)
    {k : Key} {v : Value} (hv : (k,v) ∈ dst) : (k,v) ∈ src := h.2.subset hv

end Structural
