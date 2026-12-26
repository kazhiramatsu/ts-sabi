import AsyncContractAssertion

/- All bigint assignments of the declared arity must settle. The source
   and emitted JavaScript have the same job count, final machine, and
   returned promise, with an untyped proof of the selected predicate.
   A counterexample includes those same operational observations. -/
namespace ECMA.AsyncFunctions.Contracts
open Objects

structure Execution (ts js : List Nat) (f : File) (xs : List Int) (host : Promises.Host)
    (n : Nat) (t : AsyncFunctions.State) (result : Exit) : Prop where
  arguments : Effect.snapshot f.params (f.locals xs) = xs
  source : runFile (readTS ts) f.name xs host n = some (1,t)
  emitted : runFile (readJS js) f.name xs host n = some (1,t)
  exact : Complete host (f.code.lower (f.locals xs)) n t result

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧ ∀ xs, f.params.length = xs.length → ∀ host, ∃ n t result,
    Execution ts js f xs host n t result ∧ f.Meets xs result

variable {ts js : List Nat} {f : File} {xs : List Int} {host : Promises.Host}
    {n m : Nat} {t u : AsyncFunctions.State} {e d : Exit}

theorem Execution.unique (first : Execution ts js f xs host n t e)
    (last : Execution ts js f xs host m u d) : n = m ∧ t = u ∧ e = d := by
  obtain ⟨rfl,rfl⟩ := first.exact.unique last.exact.ran last.exact.quiet
  have same := Option.some.inj (first.exact.status.symm.trans last.exact.status)
  exact ⟨rfl,rfl,settlement_injective same⟩

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (xs : List Int)
    (host : Promises.Host) (n : Nat) :
    runFile (readTS ts) name xs host n = runFile (readJS js) name xs host n := by
  rw [pair.1,pair.2]

theorem Corresponds.total (pair : Corresponds ts js f) (arity : f.params.length = xs.length)
    (host : Promises.Host) : ∃ n t, Execution ts js f xs host n t (f.output xs) := by
  obtain ⟨n,t,done⟩ := complete host f.code (f.locals xs)
  refine ⟨n,t,(Reader.closed pair.1).locals arity,?_,?_,done⟩
  · simp [runFile,pair.1,arity,_root_.guard,done.ran]
  · simp [runFile,pair.2,arity,_root_.guard,done.ran]

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ ∀ xs, f.params.length = xs.length → f.judge xs = true := by
  have valid := Reader.closed pair.1
  constructor
  · rintro ⟨other,matched,verified⟩ xs arity
    have same := Option.some.inj (matched.1.symm.trans pair.1)
    subst other
    obtain ⟨_,_,_,ran,proof⟩ := verified xs arity {}
    obtain ⟨_,_,actual⟩ := pair.total arity {}
    rw [(ran.unique actual).2.2] at proof
    exact (valid.meets arity).mp proof
  · intro verified
    refine ⟨f,pair,?_⟩
    intro xs arity host
    obtain ⟨_,_,actual⟩ := pair.total arity host
    exact ⟨_,_,_,actual,(valid.meets arity).mpr (verified xs arity)⟩

theorem verify (parsed : readPair ts js = some f)
    (verified : Inputs f.params.length fun xs => f.judge xs = true) :
    ProgramCorrect ts js := (readPair_iff.mp parsed).correct.mpr (inputs_iff.mp verified)

theorem checked_iff {b : Bool} : check ts js xs = some b ↔
    ∃ f, Corresponds ts js f ∧ f.params.length = xs.length ∧ f.judge xs = b := by
  constructor
  · intro checked
    obtain ⟨file,parsed,rest⟩ := Option.bind_eq_some_iff.mp checked
    by_cases arity : file.params.length = xs.length
    · exact ⟨file,readPair_iff.mp parsed,arity,by simpa [_root_.guard,arity] using rest⟩
    · simp [_root_.guard,arity,failure] at rest
  · rintro ⟨file,pair,arity,result⟩
    simp [check,readPair_iff.mpr pair,arity,_root_.guard,result]

theorem program_iff : ProgramCorrect ts js ↔
    ∃ f, Corresponds ts js f ∧ ∀ xs, f.params.length = xs.length → check ts js xs = some true := by
  constructor
  · rintro ⟨file,pair,proof⟩
    refine ⟨file,pair,?_⟩
    intro xs arity
    exact checked_iff.mpr ⟨file,pair,arity,pair.correct.mp ⟨file,pair,proof⟩ xs arity⟩
  · rintro ⟨file,pair,verified⟩
    apply pair.correct.mpr
    intro xs arity
    simpa [check,readPair_iff.mpr pair,arity,_root_.guard] using verified xs arity

theorem failed_at (xs : List Int) (failed : check ts js xs = some false) :
    ¬ ProgramCorrect ts js := by
  obtain ⟨file,pair,arity,bad⟩ := checked_iff.mp failed
  intro valid
  rw [pair.correct.mp valid xs arity] at bad
  contradiction

theorem counterexample (failed : check ts js xs = some false) (host : Promises.Host) :
    ∃ f n t result, Corresponds ts js f ∧ Execution ts js f xs host n t result ∧
      terminal ts js xs = some result ∧ f.Violated xs result := by
  obtain ⟨file,pair,arity,bad⟩ := checked_iff.mp failed
  obtain ⟨n,t,ran⟩ := pair.total arity host
  refine ⟨file,n,t,file.output xs,pair,ran,?_,((Reader.closed pair.1).violated arity).mpr bad⟩
  simp [terminal,readPair_iff.mpr pair,arity,_root_.guard]

theorem wrong_result (failed : check ts js xs = some false)
    (shown : terminal ts js xs = some (.returned y)) (host : Promises.Host) :
    ∃ f n t, Corresponds ts js f ∧ Execution ts js f xs host n t (.returned y) ∧
      t.world.promises 1 = some (.fulfilled (.big y)) ∧ f.post.Checks xs y false := by
  obtain ⟨file,n,t,result,pair,ran,reported,bad⟩ := counterexample failed host
  cases Option.some.inj (shown.symm.trans reported)
  exact ⟨file,n,t,pair,ran,ran.exact.status,bad⟩

theorem wrong_rejection (failed : check ts js xs = some false)
    (shown : terminal ts js xs = some (.raised y)) (host : Promises.Host) :
    ∃ f n t, Corresponds ts js f ∧ Execution ts js f xs host n t (.raised y) ∧
      t.world.promises 1 = some (.rejected (.thrown (.big y))) ∧
      (f.onReject = none ∨ ∃ a, f.onReject = some a ∧ a.Checks xs y false) := by
  obtain ⟨file,n,t,result,pair,ran,reported,bad⟩ := counterexample failed host
  cases Option.some.inj (shown.symm.trans reported)
  exact ⟨file,n,t,pair,ran,ran.exact.status,bad⟩

end ECMA.AsyncFunctions.Contracts
