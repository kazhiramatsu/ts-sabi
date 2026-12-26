import ProjectGraph
import SourceCalls
import TotalSpecification

/- A project is a closed collection of side-effect-free modules. Resolve
   names once, after proving every inter-module reference is an explicit
   import. Each body is parsed with just the type aliases in its own file. -/
namespace Source.Project
open Primitive Coverage Scalar

def assemble (ms : List Module) : List Nat := ms.flatMap fun m => m.body ++ [10]

def origins (ms : List Module) : List (Module × Header) :=
  ms.flatMap fun m => m.headers.map fun h => (m, h)

def declarations (ms : List Module) : List Decl :=
  (origins ms).zipIdx.map fun ((_, h), i) => h.decl i

def library (ms : List Module) : Option Library :=
  (ms.mapM fun m => Scalar.library m.body m.declarations).map List.flatten

def reserved := ["undefined", "BigInt", "Number", "Boolean", "Object", "Math",
  "Infinity", "NaN", "Array", "String"].map letters

def names (ms : List Module) : List (List Nat) :=
  ms.flatMap fun m => m.headers.map Header.name ++ m.aliasNames

def Accessible (ms : List Module) (edge : Nat × Nat) : Prop :=
  match (origins ms)[edge.1]?, (origins ms)[edge.2]? with
  | some (m, _), some (d, g) => m = d ∨ Imported m d g.name
  | _, _ => False

instance (ms : List Module) (edge : Nat × Nat) : Decidable (Accessible ms edge) := by
  unfold Accessible
  split <;> infer_instance

def predicateAt (ms : List Module) (id : Nat) : Option Predicate := do
  let fs ← library ms
  let slot ← fs[id]?
  slot.2

def signatureOf (ms : List Module) (id : Nat) : Option (List Kind × Kind) := do
  let fs ← library ms
  let f ← functionAt fs (declarations ms) id
  some (f.params.map Prod.snd, f.result)

def invoke (ms : List Module) (id : Nat) (args : List Datum) : Option (Except Fault Datum) := do
  let fs ← library ms
  let ds := declarations ms
  let f ← functionAt fs ds id
  let d ← ds.find? (fun d => d.id == id)
  let body ← f.build fs ds d.name args
  some (body.observe ())

def guards (ds : List Decl) : List Nat :=
  (tasks ds).filterMap fun t => match t with | .guard i => some i | _ => none

-- Joining is an implementation technique. Both reads must produce
-- exactly the same executable functions and the same local signatures.
structure Checked (ms : List Module) (entry text : List Nat) (ds : List Decl) : Prop where
  linked : Linked ms entry
  formed : assemble ms = text
  tokens : programLex text = some (ms.flatMap fun m => (programLex m.body).getD [])
  canonical : declarationsOf text = some ds
  locations : declarations ms = ds
  fresh : (names ms ++ reserved).Nodup
  code : ∃ fs, library ms = some fs ∧ Scalar.library text ds = some fs ∧
    ∀ slot ∈ fs, slot.1.isSome ∨ slot.2.isSome
  predicates : ∀ i ∈ guards ds, predicateAt ms i = predicate text ds i
  calls : ∃ edges, declaredCalls text ds = some edges ∧ ∀ e ∈ edges, Accessible ms e

variable {ms : List Module} {entry text : List Nat} {ds : List Decl} {i j : Nat}

theorem accessible_calls {g : Calls.Graph} (actual : callsMatch text ds g = true)
    (access : ∀ e ∈ graphEdges g, Accessible ms e) :
    ∃ edges, declaredCalls text ds = some edges ∧ ∀ e ∈ edges, Accessible ms e := by
  cases h : declaredCalls text ds with
  | none => simp [callsMatch, h] at actual
  | some seen =>
    simp only [callsMatch, h, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at actual
    exact ⟨seen, rfl, fun e member => access e (actual.2.1 _ member)⟩

theorem origin_member {m : Module} {h : Header}
    (found : (origins ms)[i]? = some (m, h)) :
    m ∈ ms ∧ h ∈ m.headers := by
  obtain ⟨f, hf, here⟩ := List.mem_flatMap.mp (List.mem_of_getElem? found)
  obtain ⟨_, mem, eq⟩ := List.mem_map.mp here
  cases eq
  exact ⟨hf, mem⟩

theorem Checked.visible (ok : Checked ms entry text ds) {inner outer : Calls.Frame}
    (call : SourceCall text ds inner outer) :
    ∃ m ∈ ms, ∃ d ∈ ms, ∃ f ∈ m.headers, ∃ g ∈ d.headers,
      (origins ms)[outer.id]? = some (m, f) ∧ (origins ms)[inner.id]? = some (d, g) ∧
      (m = d ∨ Imported m d g.name ∧ g.name ∈ d.exports ∧ rank ms d < rank ms m) := by
  obtain ⟨edges, read, access⟩ := ok.calls
  have edge : (outer.id, inner.id) ∈ (declaredCalls text ds).getD [] := by
    cases call with
    | direct _ _ mem _ => exact mem
    | previous _ _ _ _ mem _ _ _ => exact mem
  rw [read] at edge
  have allowed := access _ edge
  unfold Accessible at allowed
  split at allowed
  · rename_i m f d g left right
    obtain ⟨hm, hf⟩ := origin_member left
    obtain ⟨hd, hg⟩ := origin_member right
    exact ⟨m, hm, d, hd, f, hf, g, hg, left, right, allowed.imp_right fun h =>
      ⟨h, ok.linked.visible hm hd h⟩⟩
  · contradiction

theorem Checked.library_eq (ok : Checked ms entry text ds) :
    library ms = Scalar.library text ds := by
  obtain ⟨_, h, eq, _⟩ := ok.code
  exact h.trans eq.symm

theorem Checked.invoke_eq (ok : Checked ms entry text ds) (id : Nat) (args : List Datum) :
    invoke ms id args = Scalar.invoke text ds id args := by
  unfold invoke Scalar.invoke
  rw [ok.library_eq, ok.locations]

theorem Checked.signature_eq (ok : Checked ms entry text ds) (id : Nat) :
    signatureOf ms id = Scalar.signatureOf text ds id := by
  unfold signatureOf Scalar.signatureOf Scalar.read
  rw [ok.library_eq, ok.locations]
  cases Scalar.library text ds with
  | none => rfl
  | some fs =>
    change (functionAt fs ds id).bind _ = (functionAt fs ds id).map _
    cases functionAt fs ds id <;> rfl

theorem Checked.predicate_eq (ok : Checked ms entry text ds) (guard : Task.guard i ∈ tasks ds) :
    predicateAt ms i = predicate text ds i :=
  ok.predicates i (List.mem_filterMap.mpr ⟨_, guard, rfl⟩)


def Returns (ms : List Module) (i j : Nat) (args : List Datum) (v : Datum) : Prop :=
  invoke ms i args = some (.ok v) ∧ invoke ms j (args ++ [v]) = some (.ok (.bool true))

def Law (ms : List Module) : Task → Prop
  | .guard id => ∃ p, predicateAt ms id = some p ∧ ValidGuard p
  | .pair body post => ∃ ps k,
      signatureOf ms body = some (ps, k) ∧
      signatureOf ms post = some (ps ++ [k], .bool) ∧
      ∀ args, Inputs ps args → ∃ v, Returns ms body post args v

-- The public propositions take just the raw modules (including their
-- import prefixes) and the entry stem. No list of selected obligations
-- or Rust-provided function bodies occurs in their arguments.
def ProgramCorrect (ms : List Module) (entry : List Nat) : Prop :=
  Checked ms entry (assemble ms) (declarations ms) ∧
    Covered (declarations ms) (tasks (declarations ms)) ∧
    ∀ t ∈ tasks (declarations ms), Law ms t

theorem Checked.returns_iff (ok : Checked ms entry text ds) (args : List Datum) (v : Datum) :
    Returns ms i j args v ↔ Scalar.Returns text ds i j args v := by
  simp only [Returns, Scalar.Returns, ok.invoke_eq]

theorem Checked.law_iff (ok : Checked ms entry text ds) {t : Task} (mem : t ∈ tasks ds) :
    Law ms t ↔ Source.Law text ds t := by
  cases t with
  | guard id => simp only [Law, Source.Law, GuardCorrect, ok.predicate_eq mem]
  | pair i j =>
    simp only [Law, Source.Law, CorrectPair, ok.signature_eq, ok.returns_iff, Scalar.accepted_iff]

theorem Checked.correct_iff (ok : Checked ms entry text ds) :
    ProgramCorrect ms entry ↔ Source.ProgramCorrect text := by
  unfold ProgramCorrect
  rw [ok.formed, ok.locations]
  constructor
  · rintro ⟨_, covered, law⟩
    exact ⟨ds, ok.canonical, covered, fun t h => (ok.law_iff h).mp (law t h)⟩
  · rintro ⟨_, read, covered, law⟩
    rw [ok.canonical] at read
    cases read
    exact ⟨ok, covered, fun t h => (ok.law_iff h).mpr (law t h)⟩

def TypedProgram (ms : List Module) (entry : List Nat) : Prop :=
  ProgramCorrect ms entry ∧ ∀ i j, Task.pair i j ∈ tasks (declarations ms) →
    ∃ ps k, signatureOf ms i = some (ps, k) ∧ (∃ args, Inputs ps args) ∧
      ∀ args, Inputs ps args → ∃ v, Inputs [k] [v] ∧ Returns ms i j args v ∧
        ∀ w, invoke ms i args = some (.ok w) → v = w

theorem Checked.typed (ok : Checked ms entry text ds) (correct : Source.TypedProgram text) :
    TypedProgram ms entry := by
  refine ⟨ok.correct_iff.mpr correct.1, ?_⟩
  intro i j mem
  rw [ok.locations] at mem
  obtain ⟨ps, k, sig, _, inhabited, run⟩ := correct.results ok.canonical mem
  refine ⟨ps, k, (ok.signature_eq _).trans sig, inhabited, ?_⟩
  intro args inputs
  obtain ⟨v, returned, valid, _, unique⟩ := run args inputs
  exact ⟨v, valid, (ok.returns_iff args v).mpr returned, fun w h =>
    unique w ((ok.invoke_eq _ _).symm.trans h)⟩

theorem Checked.exact_decision (ok : Checked ms entry text ds)
    (unique : UniquelySpecified text) (total : TotalSpecifications text)
    (mem : Task.pair i j ∈ tasks (declarations ms))
    {ps : List Kind} {k : Kind} {args : List Datum}
    (sig : signatureOf ms i = some (ps, k)) (valid : Inputs ps args) :
    ∃ v, Inputs [k] [v] ∧ Returns ms i j args v ∧
      ∀ w, Inputs [k] [w] → ∀ b,
        (invoke ms j (args ++ [w]) = some (.ok (.bool b)) ↔ (b = true ↔ v = w)) := by
  rw [ok.locations] at mem
  rw [ok.signature_eq] at sig
  simpa only [ok.invoke_eq, ok.returns_iff] using
    Source.exact_decision unique total ok.canonical mem sig valid

end Source.Project
