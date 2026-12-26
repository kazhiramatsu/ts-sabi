import SourceTyping

/- A client may feed the actual return value of a call into any argument
   position of the next one. The evaluator only calls implementations.
   The separate postcondition relation only calls specifications. -/
namespace Source
open Coverage Scalar

structure Stage where
  body : Nat
  post : Nat
  before : List Datum
  after : List Datum

def Stage.arguments (s : Stage) (x : Datum) : List Datum := s.before ++ [x] ++ s.after

inductive Pipeline (text : List Nat) (ds : List Decl) : Kind → List Stage → Kind → Prop where
  | done (k : Kind) : Pipeline text ds k [] k
  | step {first next last : Kind} {s : Stage} {tail : List Stage}
      {left right : List Kind}
      (member : Task.pair s.body s.post ∈ tasks ds)
      (signature : signatureOf text ds s.body = some (left ++ [first] ++ right, next))
      (before : Inputs left s.before) (after : Inputs right s.after)
      (rest : Pipeline text ds next tail last) :
      Pipeline text ds first (s :: tail) last

namespace Pipeline

variable {text : List Nat} {ds : List Decl} {input middle output : Kind}
    {xs ys : List Stage} {x y : Datum}

def run (text : List Nat) (ds : List Decl) : List Stage → Datum → Option (Except Fault Datum)
  | [], v => some (.ok v)
  | s :: tail, v => do
    match ← invoke text ds s.body (s.arguments v) with
    | .error f => some (.error f)
    | .ok w => run text ds tail w

-- The intermediate outputs witness logical composition of the contracts.
-- No call to the implementation appears in this relation.
def Post (text : List Nat) (ds : List Decl) : List Stage → Datum → Datum → Prop
  | [], x, y => x = y
  | s :: tail, x, y => ∃ ps k w,
      signatureOf text ds s.post = some (ps ++ [k], .bool) ∧
      Inputs ps (s.arguments x) ∧ Inputs [k] [w] ∧
      invoke text ds s.post (s.arguments x ++ [w]) = some (.ok (.bool true)) ∧
      Post text ds tail w y

theorem append (first : Pipeline text ds input xs middle)
    (second : Pipeline text ds middle ys output) : Pipeline text ds input (xs ++ ys) output := by
  induction first with
  | done => exact second
  | step mem sig left right _ ih => exact .step mem sig left right (ih second)

theorem repeated (loop : Pipeline text ds input xs input) (n : Nat) :
    Pipeline text ds input ((List.replicate n xs).flatten) input := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact loop.append ih

theorem run_append (text : List Nat) (ds : List Decl) (xs ys : List Stage) (x : Datum) :
    run text ds (xs ++ ys) x =
      (run text ds xs x).bind fun result => match result with
      | .error f => some (.error f)
      | .ok w => run text ds ys w := by
  induction xs generalizing x with
  | nil => rfl
  | cons s xs ih =>
    simp only [List.cons_append, run]
    cases h : invoke text ds s.body (s.arguments x) with
    | none => rfl
    | some result =>
      cases result with
      | error => rfl
      | ok w => exact ih w

theorem post_append (text : List Nat) (ds : List Decl) (xs ys : List Stage) (x y : Datum) :
    Post text ds (xs ++ ys) x y ↔ ∃ z, Post text ds xs x z ∧ Post text ds ys z y := by
  induction xs generalizing x with
  | nil => simp [Post]
  | cons s xs ih =>
    simp only [List.cons_append, Post, ih]
    constructor
    · rintro ⟨ps, k, w, sig, hi, ho, spec, z, initial, rest⟩
      exact ⟨z, ⟨ps, k, w, sig, hi, ho, spec, initial⟩, rest⟩
    · rintro ⟨z, ⟨ps, k, w, sig, hi, ho, spec, initial⟩, rest⟩
      exact ⟨ps, k, w, sig, hi, ho, spec, z, initial, rest⟩

theorem correct (verified : TypedProgram text) (read : declarationsOf text = some ds)
    (pipeline : Pipeline text ds input xs output) (valid : Inputs [input] [x]) :
    ∃ y, run text ds xs x = some (.ok y) ∧ Inputs [output] [y] ∧ Post text ds xs x y := by
  induction pipeline generalizing x with
  | done => exact ⟨x, rfl, valid, rfl⟩
  | @step first next last s tail left right member sig before after _ ih =>
    obtain ⟨ps, k, found, spec, _, law⟩ := verified.results read member
    rw [sig] at found
    cases found
    have args : Inputs (left ++ [first] ++ right) (s.arguments x) :=
      (before.append valid).append after
    obtain ⟨w, ⟨body, post⟩, result, _⟩ := law _ args
    obtain ⟨y, ran, out, rest⟩ := ih result
    exact ⟨y, by rw [run, body]; exact ran, out,
      _, _, w, spec, args, result, post, rest⟩

end Pipeline
end Source
