import EcmaArrayForEachView

namespace ECMA.Arrays.Sparse.ForEach

structure File where
  name : Ident
  params : Parameters
  outputName : Ident
  before : List Edit
  item : Ident
  position : Ident
  events : List Event
  ordered : sorted 0 events = true
  post : Parameters
  result : Ident
  spec : Contract
  deriving DecidableEq

def File.execute (f : File) (xs : List Int) (v : Int) :=
  (Sparse.execute v (copy xs) f.before).bind fun t => actual v t f.events

-- Use the proven equivalent traversal for counterexample checks, so a
-- large length literal need not allocate a range of that size.
def File.quick (f : File) (xs : List Int) (v : Int) :=
  (Sparse.execute v (copy xs) f.before).bind fun t => compact t.length v t f.events

def File.typed (f : File) (xs : List Int) (v : Int) (x : JSNumber) :=
  projected v (original xs) f.before f.events (.numeric x)

def File.output (f : File) (xs : List Int) (v : Int) (x : JSNumber) :=
  let out := f.quick xs v
  if out.error.isSome then none else out.state.inspect (.numeric x)

def File.judge (f : File) (xs : List Int) (v : Int) (x : JSNumber) :=
  let out := f.quick xs v
  out.error.isNone && f.spec.run (copy xs) v x out.state

def File.Meets (f : File) (xs : List Int) (v : Int) (x : JSNumber) : Prop :=
  ∃ t, f.execute xs v = done t ∧ f.spec.run (copy xs) v x t = true

def File.symbolic (f : File) (length : Nat) (k : Key) (old v : Int) : Bool :=
  let view := fun j => initial length j old
  f.spec.eval (view k) v k (projected v view f.before f.events k)

variable {xs : List Int}

theorem File.agrees (f : File) (valid : xs.length < NativeArray.limit) (v : Int) :
    f.execute xs v = f.quick xs v := by
  obtain ⟨t, initial, ok⟩ := (original_models valid).update_all v f.before
  simp only [execute, quick, initial, Completion.bind, done]
  exact compact_iff v t f.events ok.ordinary.toValid f.ordered

theorem File.projects (f : File) (valid : xs.length < NativeArray.limit) (v : Int) :
    ∃ t, f.quick xs v = done t ∧ Models t (projected v (original xs) f.before f.events) := by
  obtain ⟨a, first, ok⟩ := (original_models valid).update_all v f.before
  have len := (ok.all (.nat 0)).1
  rw [quick, first, projected]
  simp only [Completion.bind, done, ← len]
  exact ok.compact _ _ _

theorem File.judge_iff (f : File) (valid : xs.length < NativeArray.limit) (v : Int) (x : JSNumber) :
    f.judge xs v x = true ↔ f.Meets xs v x := by
  rw [Meets, f.agrees valid, judge]
  cases f.quick xs v with
  | mk t err => cases err <;> simp [done]

theorem File.exact (f : File) (valid : xs.length < NativeArray.limit) (v : Int) :
    ∃ t, f.execute xs v = done t ∧ Ordinary t ∧ ∀ x,
      Represents t (.numeric x) (f.typed xs v x) ∧
      f.output xs v x = some (f.typed xs v x) ∧
      f.judge xs v x = f.symbolic xs.length (.numeric x) (element xs (.numeric x)) v := by
  obtain ⟨t, ran, ok⟩ := f.projects valid v
  refine ⟨t, (f.agrees valid v).trans ran, ok.ordinary, ?_⟩
  intro x
  have same : Represents t (.numeric x) (f.typed xs v x) := ok.all _
  refine ⟨same, ?_, ?_⟩
  · rw [output, ran]
    exact same.inspect
  · simp only [judge, ran, done, Option.isNone_none, Bool.true_and, symbolic, initial_eq]
    rw [f.spec.agrees v x valid ok.ordinary.toValid same, typed,
      (initial_equivalent xs (.numeric x)).project]

theorem File.characterize (f : File) :
    (∀ xs : List Int, xs.length < NativeArray.limit → ∀ v x, f.judge xs v x = true) ↔
    ∀ (length : Nat) (x : JSNumber) (old v : Int), length < NativeArray.limit →
      f.symbolic length (.numeric x) old v = true := by
  constructor
  · intro property length x old v valid
    have len : (List.replicate length old).length < NativeArray.limit := by simpa using valid
    obtain ⟨t, ran, ok⟩ := f.projects len v
    have accepted := property _ len v x
    simp only [judge, ran, done, Option.isNone_none, Bool.true_and] at accepted
    let source := List.replicate length old
    let view := fun j => initial length j old
    have one : original source = view := by
      funext j
      cases j with
      | other => simp [view, source, original, initial, Key.before]
      | nat i =>
        by_cases inside : i < length <;>
          simp [view, source, original, initial, Key.before, inside]
    have checked := f.spec.agrees v x len ok.ordinary.toValid (ok.all (.numeric x))
    rw [checked] at accepted
    unfold symbolic
    change f.spec.eval (original source _) _ _ (projected _ (original source) _ _ _) = true at accepted
    rwa [one] at accepted
  · intro property xs legal v x
    obtain ⟨_, _, _, observations⟩ := f.exact legal v
    rw [(observations x).2.2]
    exact property _ _ _ _ legal

end ECMA.Arrays.Sparse.ForEach
