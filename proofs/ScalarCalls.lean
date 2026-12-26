import ScalarBuiltins

/- A slot corresponds to a source declaration in the order checked against
   the manifest. Unsupported declarations keep their slot. The depth bound
   in the resolver counts declarations, never values of input arguments. -/
namespace Source.Scalar
open Primitive

abbrev Library := List (Option Function × Option Predicate)

def library (text : List Nat) (ds : List Coverage.Decl) : Option Library := do
  let (es, types) ← moduleParts text
  guard (es.map Entry.head = ds.map header)
  let globalUndefined := !(ds.any fun d => d.name == letters "undefined")
  let allowPostfix := postfixSafe false false text
  some (es.map fun e => (readFunction types text.length e true allowPostfix,
    readPredicate text.length globalUndefined e))

def functionAt (fs : Library) (ds : List Coverage.Decl) (id : Nat) : Option Function :=
  (fs[ds.findIdx (fun d => d.id == id)]?).bind Prod.fst

def guardAt (fs : Library) (ds : List Coverage.Decl) (name : List Nat) : Option Predicate :=
  (fs[ds.findIdx (fun d => d.name == name)]?).bind Prod.snd

theorem library_length {text : List Nat} {ds : List Coverage.Decl} {fs : Library}
    (h : library text ds = some fs) : fs.length = ds.length := by
  obtain ⟨⟨es, types⟩, _, eq⟩ := Option.bind_eq_some_iff.mp h
  by_cases matched : es.map Entry.head = ds.map header
  · simp [matched, guard] at eq
    have := congrArg List.length matched
    simp only [List.length_map] at this
    cases eq
    rw [List.length_map, this]
  · simp [matched, guard] at eq
    cases eq

def prepareArguments {ρ : Type} :
    List (List Nat × Kind) → List (Typed ρ) → Option (List (Typed ρ))
  | [], [] => some []
  | (_, k) :: ps, x :: xs => do
    some ((← x.returned k) :: (← prepareArguments ps xs))
  | _, _ => none

theorem prepared_length {ρ : Type} {ps : List (List Nat × Kind)} {xs args : List (Typed ρ)}
    (h : prepareArguments ps xs = some args) :
    ps.length = xs.length ∧ xs.length = args.length := by
  induction ps generalizing xs args with
  | nil => cases xs <;> simp_all [prepareArguments]
  | cons p ps ih =>
    cases xs with
    | nil => simp [prepareArguments] at h
    | cons x xs =>
      rw [prepareArguments] at h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, sub, eq⟩ := Option.bind_eq_some_iff.mp h
      cases eq
      simpa using ih sub

def parameterKinds (fs : Library) (ds : List Coverage.Decl) (name : List Nat) : List Kind :=
  match (fs[ds.findIdx (fun d => d.name == name)]?).bind Prod.fst with
  | some f => f.params.map Prod.snd
  | none => []

structure Resolver where
  parameters : List Nat → List Kind
  predicate : List Nat → Option Predicate
  apply : {ρ : Type} → List Nat → List (Typed ρ) → Option (Typed ρ)

structure Body where
  build : {ρ : Type} → Env ρ → Option (Typed ρ)

-- The remaining arguments were built in the caller's environment. They
-- ignore the value just bound, even if its name also occurs in the caller.
-- The callee is always started with an empty local environment.
def bindArguments (body : Body) {ρ : Type} (env : Env ρ) :
    List (List Nat × Kind) → List (Typed ρ) → Option (Typed ρ)
  | [], [] => body.build env
  | (n, .big) :: ps, .big t :: args =>
    (bindArguments body (push env n (.big fun p => Term.ret p.2)) ps
      (args.map (Typed.reindex Prod.fst))).map (Typed.close t)
  | (n, .num) :: ps, .num t :: args =>
    (bindArguments body (push env n (.num fun p => Term.ret p.2)) ps
      (args.map (Typed.reindex Prod.fst))).map (Typed.close t)
  | (n, .str) :: ps, .str t :: args =>
    (bindArguments body (push env n (.str fun p => Term.ret p.2)) ps
      (args.map (Typed.reindex Prod.fst))).map (Typed.close t)
  | (n, .bool) :: ps, .bool t :: args =>
    (bindArguments body (push env n (.bool fun p => Term.ret p.2)) ps
      (args.map (Typed.reindex Prod.fst))).map (Typed.close t)
  | (n, .union d) :: ps, .union given t :: args =>
    if d = given then
      (bindArguments body (push env n (.union d fun p => Term.ret p.2)) ps
        (args.map (Typed.reindex Prod.fst))).map (Typed.close t)
    else none
  | (n, .array e) :: ps, .array given t :: args =>
    if e = given then
      (bindArguments body (push env n (.array given fun p => Term.ret p.2)) ps
        (args.map (Typed.reindex Prod.fst))).map (Typed.close t)
    else none
  | (n, .record s) :: ps, .record given t :: args =>
    if s = given then
      (bindArguments body (push env n (.record given fun p => Term.ret p.2)) ps
        (args.map (Typed.reindex Prod.fst))).map (Typed.close t)
    else none
  | _, _ => none

def dispatch (ds : List Coverage.Decl) (resolver : Resolver) {ρ : Type}
    (env : Env ρ) (name : List Nat) (args : List (Typed ρ)) : Option (Typed ρ) := do
  guard (env name).isNone
  if let some p := resolver.predicate name then
    let [x] := args | none
    let t ← x.boxed
    return .bool fun s => Term.unary (t s) (fun x => Primitive.eval x.tag p.body)
  if ds.any (fun d => d.name == name) then resolver.apply name args
  else native name [] args

variable {ρ σ : Type}

theorem reindex_kind (f : σ → ρ) (t : Typed ρ) : (t.reindex f).kind = t.kind := by
  cases t <;> rfl

theorem binding_kinds (body : Body) (ps : List (List Nat × Kind)) (env : Env ρ)
    (args : List (Typed ρ)) (t : Typed ρ) (h : bindArguments body env ps args = some t) :
    ps.map Prod.snd = args.map Typed.kind := by
  induction ps generalizing ρ with
  | nil =>
    cases args <;> simp_all [bindArguments]
  | cons p ps ih =>
    obtain ⟨n, k⟩ := p
    cases args with
    | nil => cases k <;> simp [bindArguments] at h
    | cons x xs =>
      cases k <;> cases x <;> rw [bindArguments] at h <;> try contradiction
      all_goals try split at h <;> first | contradiction | subst_vars
      all_goals
        obtain ⟨_, sub, _⟩ := Option.map_eq_some_iff.mp h
        have := ih _ _ _ sub
        simp only [List.map_map, Function.comp_def, reindex_kind] at this
        simp [Typed.kind, this]

inductive FirstError {ρ : Type} (s : ρ) (fault : Fault) : List (Typed ρ) → Prop where
  | here {x xs} (fails : Typed.observe s x = .error fault) : FirstError s fault (x :: xs)
  | later {x xs v} (ok : Typed.observe s x = .ok v)
      (next : FirstError s fault xs) : FirstError s fault (x :: xs)

theorem FirstError.reindex {x : σ} {xs : List (Typed ρ)} {fault : Fault} (f : σ → ρ)
    (h : FirstError (f x) fault xs) :
    FirstError x fault (xs.map (Typed.reindex f)) := by
  induction h with
  | here fails => exact .here (by rw [reindex_observe]; exact fails)
  | later ok _ ih => exact .later (by rw [reindex_observe]; exact ok) ih

private theorem close_error {α : Type} {box : α → Datum} {s : ρ}
    {fault : Fault} {x : Typed ρ} {args : List (Typed ρ)} {t : Typed (ρ × α)}
    {init : ρ → Term α} (observes : x.observe s = (init s).execute.map box)
    (failed : FirstError s fault (x :: args))
    (rest : ∀ v : α, FirstError (s, v) fault (args.map (Typed.reindex Prod.fst)) →
      t.observe (s, v) = .error fault) :
    (Typed.close init t).observe s = .error fault := by
  rw [close_observe]
  cases failed with
  | here err =>
    rw [observes] at err
    cases h : (init s).execute <;> simp_all [Except.map, Except.bind]
  | later ok fails =>
    rw [observes] at ok
    cases h : (init s).execute with
    | error => simp [h, Except.map] at ok
    | ok v => exact rest v (FirstError.reindex Prod.fst fails)

theorem binding_error (body : Body) (ps : List (List Nat × Kind)) (env : Env ρ)
    (args : List (Typed ρ)) (t : Typed ρ) (h : bindArguments body env ps args = some t)
    (s : ρ) (fault : Fault) (failed : FirstError s fault args) :
    t.observe s = .error fault := by
  induction ps generalizing ρ with
  | nil =>
    cases args with
    | nil => cases failed
    | cons => simp [bindArguments] at h
  | cons p ps ih =>
    obtain ⟨n, k⟩ := p
    cases args with
    | nil => cases failed
    | cons x xs =>
      cases k <;> cases x <;> rw [bindArguments] at h <;> try contradiction
      all_goals try split at h <;> first | contradiction | subst_vars
      all_goals
        obtain ⟨_, sub, rfl⟩ := Option.map_eq_some_iff.mp h
        refine close_error (by rfl) failed (fun _ next => ih _ _ _ sub _ next)

end Source.Scalar
