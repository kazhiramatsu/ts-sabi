import Specification
import Pipeline

/- A trace is a proposed list of intermediate results. The logical
   relation checks only postconditions. The executable function calls only
   implementations. On a typed pipeline the two agree at every boundary. -/
namespace Source.Pipeline
open Coverage Scalar

variable {text : List Nat} {ds : List Decl} {input output : Kind}
    {xs : List Stage} {x y : Datum} {values : List Datum}

def StepPost (text : List Nat) (ds : List Decl) (s : Stage) (x w : Datum) : Prop :=
  ∃ ps k, signatureOf text ds s.post = some (ps ++ [k], .bool) ∧
    Inputs ps (s.arguments x) ∧ Inputs [k] [w] ∧ Allows text ds s.post (s.arguments x) w

def Trace (text : List Nat) (ds : List Decl) : List Stage → Datum → List Datum → Datum → Prop
  | [], x, vs, y => vs = [] ∧ x = y
  | s :: tail, x, vs, y => ∃ w, StepPost text ds s x w ∧
      ∃ ws, vs = w :: ws ∧ Trace text ds tail w ws y

def collect (text : List Nat) (ds : List Decl) :
    List Stage → Datum → Option (List Datum × Datum)
  | [], v => some ([], v)
  | s :: tail, v => do
    let .ok w ← invoke text ds s.body (s.arguments v) | none
    let (ws, result) ← collect text ds tail w
    some (w :: ws, result)

theorem Trace.length (h : Trace text ds xs x values y) : values.length = xs.length := by
  induction xs generalizing x values with
  | nil =>
    obtain ⟨rfl, _⟩ := h
    rfl
  | cons s xs ih =>
    obtain ⟨w, _, ws, rfl, tail⟩ := h
    exact congrArg Nat.succ (ih tail)

theorem post_iff_trace : Post text ds xs x y ↔ ∃ vs, Trace text ds xs x vs y := by
  induction xs generalizing x with
  | nil => simp [Post, Trace]
  | cons s xs ih =>
    constructor
    · rintro ⟨ps, k, w, sig, args, val, post, rest⟩
      obtain ⟨ws, h⟩ := ih.mp rest
      exact ⟨w :: ws, w, ⟨ps, k, sig, args, val, post⟩, ws, rfl, h⟩
    · rintro ⟨vs, w, ⟨ps, k, sig, args, val, post⟩, ws, _, rest⟩
      exact ⟨ps, k, w, sig, args, val, post, ih.mpr ⟨_, rest⟩⟩

theorem run_iff_collect :
    run text ds xs x = some (.ok y) ↔ ∃ vs, collect text ds xs x = some (vs, y) := by
  induction xs generalizing x with
  | nil => simp [run, collect]
  | cons s xs ih =>
    rw [run, collect]
    cases h : invoke text ds s.body (s.arguments x) with
    | none => simp
    | some r =>
      cases r with
      | error f => simp
      | ok w =>
        have rest := ih (x := w)
        cases hc : collect text ds xs w with
        | none => simpa [hc] using rest
        | some pair =>
          obtain ⟨vs,z⟩ := pair
          simpa [hc] using rest

private theorem step_exact {s : Stage} {ps : List Kind} {k : Kind}
    (verified : UniquelySpecified text) (read : declarationsOf text = some ds)
    (member : Task.pair s.body s.post ∈ tasks ds)
    (sig : signatureOf text ds s.body = some (ps, k)) (args : Inputs ps (s.arguments x)) :
    ∃ w, invoke text ds s.body (s.arguments x) = some (.ok w) ∧ Inputs [k] [w] ∧
      ∀ v, StepPost text ds s x v ↔ w = v := by
  obtain ⟨_, _, body, post, _⟩ := verified.1.results read member
  rw [sig] at body
  cases body
  obtain ⟨w, typed, result, iff⟩ := verified.exact_result read member _ _ sig _ args
  refine ⟨w, result.1, typed, fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨params, output, same, _, ok, allowed⟩
    rw [post] at same
    have eq := (Prod.mk.inj (Option.some.inj same)).1
    have tail := List.append_inj_right' eq rfl
    cases tail
    exact (iff v ok).mp allowed
  · rintro rfl
    exact ⟨_, _, post, args, typed, result.2⟩

theorem trace_iff_collect (verified : UniquelySpecified text)
    (read : declarationsOf text = some ds) (pipeline : Pipeline text ds input xs output)
    (valid : Inputs [input] [x]) :
    Trace text ds xs x values y ↔ collect text ds xs x = some (values, y) := by
  induction pipeline generalizing x values with
  | done => simp [Trace, collect, eq_comm]
  | @step first next last s tail left right member sig before after _ ih =>
    have args : Inputs (left ++ [first] ++ right) (s.arguments x) :=
      (before.append valid).append after
    obtain ⟨w, body, typed, law⟩ := step_exact verified read member sig args
    rw [Trace, collect, body]
    simp only [law, exists_eq_left', Option.bind_some, Option.bind_eq_bind]
    cases rest : collect text ds tail w with
    | none => simp [ih typed, rest]
    | some result =>
      obtain ⟨vs,z⟩ := result
      simp [ih typed, rest, eq_comm]
      constructor
      · rintro ⟨_, h, rfl, eq⟩
        exact ⟨h, eq⟩
      · rintro ⟨h, eq⟩
        exact ⟨_, h, rfl, eq⟩

theorem post_iff_run (verified : UniquelySpecified text)
    (read : declarationsOf text = some ds) (pipeline : Pipeline text ds input xs output)
    (valid : Inputs [input] [x]) :
    Post text ds xs x y ↔ run text ds xs x = some (.ok y) := by
  rw [post_iff_trace, run_iff_collect]
  exact exists_congr fun _ => trace_iff_collect verified read pipeline valid

theorem exact_trace (verified : UniquelySpecified text)
    (read : declarationsOf text = some ds) (pipeline : Pipeline text ds input xs output)
    (valid : Inputs [input] [x]) :
    ∃ vs y, vs.length = xs.length ∧ Inputs [output] [y] ∧
      run text ds xs x = some (.ok y) ∧ collect text ds xs x = some (vs, y) ∧
      ∀ ws z, Trace text ds xs x ws z ↔ vs = ws ∧ y = z := by
  obtain ⟨y, ran, typed, post⟩ := correct verified.1 read pipeline valid
  obtain ⟨vs, h⟩ := post_iff_trace.mp post
  have actual := (trace_iff_collect verified read pipeline valid).mp h
  refine ⟨_, _, h.length, typed, ran, actual, ?_⟩
  intro ws z
  rw [trace_iff_collect verified read pipeline valid, actual, Option.some.injEq, Prod.mk.injEq]

theorem trace_append (text : List Nat) (ds : List Decl) (xs ys : List Stage)
    (x : Datum) (values : List Datum) (y : Datum) :
    Trace text ds (xs ++ ys) x values y ↔
      ∃ vs z ws, values = vs ++ ws ∧ Trace text ds xs x vs z ∧ Trace text ds ys z ws y := by
  induction xs generalizing x values with
  | nil =>
    constructor
    · intro h
      exact ⟨[], x, values, rfl, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨_, _, _, rfl, ⟨rfl, rfl⟩, h⟩
      exact h
  | cons s xs ih =>
    constructor
    · rintro ⟨w, step, rest, rfl, h⟩
      obtain ⟨vs, z, ws, rfl, a, b⟩ := (ih w rest).mp h
      exact ⟨w :: vs, z, ws, rfl, ⟨w, step, vs, rfl, a⟩, b⟩
    · rintro ⟨_, z, ws, rfl, ⟨w, step, vs, rfl, a⟩, b⟩
      exact ⟨w, step, vs ++ ws, rfl, (ih w _).mpr ⟨_, _, _, rfl, a, b⟩⟩

-- A client may replace a prefix of a logical proof by evaluation.
-- There are no conditions on the remaining specifications.
theorem post_after_prefix (verified : UniquelySpecified text)
    (read : declarationsOf text = some ds) (prefixChain : Pipeline text ds input xs output)
    (valid : Inputs [input] [x]) (ys : List Stage) :
    Post text ds (xs ++ ys) x y ↔
      ∃ z, run text ds xs x = some (.ok z) ∧ Post text ds ys z y := by
  rw [post_append]
  exact exists_congr fun _ => and_congr_left' (post_iff_run verified read prefixChain valid)

-- The second file can use a different number of stages, including none.
theorem replacement {other : List Nat} {decls : List Decl} {ys : List Stage}
    (verified : UniquelySpecified text) (read : declarationsOf text = some ds)
    (original : Pipeline text ds input xs output)
    (checked : TypedProgram other) (loaded : declarationsOf other = some decls)
    (updated : Pipeline other decls input ys output)
    (refines : ∀ a, Inputs [input] [a] → ∀ b, Inputs [output] [b] →
      Post other decls ys a b → Post text ds xs a b)
    (valid : Inputs [input] [x]) :
    run text ds xs x = run other decls ys x := by
  obtain ⟨z, ran, typed, post⟩ := correct checked loaded updated valid
  rw [ran]
  exact (post_iff_run verified read original valid).mp (refines _ valid _ typed post)

end Source.Pipeline
