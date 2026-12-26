import ScalarInterpret
import RecursiveSyntax

/- The base has only the original parameter. The step also has the
   previous call as a term, which can occur inside a short-circuit branch
   or at several sites. Neither environment accepts free module calls. -/
namespace Source.Scalar
variable {ρ : Type}

structure Recursor where
  param : List Nat
  base : Int → Term Int
  step : Int → Term Int → Term Int

def Recursor.run (r : Recursor) (n : Int) := Term.descend r.base r.step n

theorem Recursor.initial (r : Recursor) (n : Int) (hn : n ≤ 0) :
    r.run n = r.base n := by
  rw [run, Term.descend, dite_eq_left hn]

theorem Recursor.next (r : Recursor) (n : Int) (hn : 0 < n) :
    r.run n = r.step n (r.run (n-1)) := by
  rw [run, Term.descend, dite_eq_right (Int.not_le.mpr hn)]
  rfl

-- A solution to the equations on the whole of Int is unique. No
-- evaluation bound or sample size enters the statement.
theorem Recursor.unique (r : Recursor) (g : Int → Term Int)
    (base : ∀ n, n ≤ 0 → g n = r.base n)
    (step : ∀ n, 0 < n → g n = r.step n (g (n-1))) : g = r.run := by
  funext n
  induction n using (measure (fun n : Int => n.toNat)).wf.induction with
  | h n ih =>
    by_cases hn : n ≤ 0
    · rw [base n hn, r.initial n hn]
    · have pos := Int.lt_of_not_ge hn
      rw [step n pos, r.next n pos, ih (n-1) (Outcome.decreases n pos)]

def noCalls : Resolver := ⟨fun _ => [], fun _ => none, fun _ _ => none⟩

def recursive (ds : List Coverage.Decl) (self : List Nat) (f : Function) :
    Option Recursor := do
  let [(param, .big)] := f.params | none
  let .branch (.binary .le (.var subject) (.big 0)) initial step := f.body | none
  guard (f.result = .big ∧ subject = param ∧ self ≠ param)
  let body ← stepOf self param step
  let startEnv : Env Int := Env.plain fun x =>
    if x = param then some (.big fun n => Term.ret n) else none
  let stepEnv : Env (Int × Term Int) := Env.plain fun x =>
    if x = param then some (.big fun p => Term.ret p.1)
    else if x = self then some (.big Prod.snd)
    else none
  let .big start ← interpret ds noCalls startEnv initial | none
  let .big next ← interpret ds noCalls stepEnv body | none
  some ⟨param, start, fun n previous => next (n, previous)⟩

def Function.bodyIn (f : Function) (ds : List Coverage.Decl) (name : List Nat)
    (resolver : Resolver) : Body where
  build := fun env => do
    if let some recursor := recursive ds name f then
      let .big n ← env recursor.param | none
      return .big fun s => Term.bind (n s) recursor.run
    let term ← interpret ds resolver env f.body
    guard (term.kind = f.result.runtime)
    if let .labels _ := f.result then return ← term.returned f.result
    some term

def Function.runtimeParams (f : Function) := f.params.map fun p => (p.1, p.2.runtime)

def resolve (fs : Library) (ds : List Coverage.Decl) : Nat → Resolver
  | 0 => noCalls
  | depth + 1 =>
    ⟨parameterKinds fs ds, guardAt fs ds, fun name raw => do
      let d ← ds.find? (fun d => d.name == name)
      guard (!d.predicate && !Coverage.suffix.isSuffixOf d.name)
      let f ← functionAt fs ds d.id
      let args ← prepareArguments f.params raw
      bindArguments (f.bodyIn ds d.name (resolve fs ds depth)) (Env.plain fun _ => none) f.runtimeParams args⟩

theorem resolve_call {fs : Library} {ds : List Coverage.Decl} {depth : Nat}
    {name : List Nat} {args : List (Typed ρ)} {t : Typed ρ}
    (h : (resolve fs ds depth).apply name args = some t) :
    ∃ d ∈ ds, d.name = name ∧ d.predicate = false ∧ Coverage.suffix.isSuffixOf d.name = false ∧
      ∃ f, functionAt fs ds d.id = some f ∧ f.params.length = args.length ∧
        ∃ prepared, prepareArguments f.params args = some prepared ∧
          f.runtimeParams.map Prod.snd = prepared.map Typed.kind ∧
          ∀ s fault, FirstError s fault prepared → t.observe s = .error fault := by
  cases depth with
  | zero => contradiction
  | succ n =>
    rw [resolve] at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f, hf, bind⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨prepared, prep, bind⟩ := Option.bind_eq_some_iff.mp bind
    have names := List.find?_some hd
    have eq : d.name = name := beq_iff_eq.mp names
    have ok : d.predicate = false ∧ Coverage.suffix.isSuffixOf d.name = false := by
      by_cases condition : (!d.predicate && !Coverage.suffix.isSuffixOf d.name) = true
      · simpa using condition
      · simp only [guard, condition] at hg
        cases hg
    exact ⟨d, List.mem_of_find?_eq_some hd, eq, ok.1, ok.2, f, hf,
      (prepared_length prep).1, prepared, prep, binding_kinds _ _ _ _ _ bind, binding_error _ _ _ _ _ bind⟩

end Source.Scalar
