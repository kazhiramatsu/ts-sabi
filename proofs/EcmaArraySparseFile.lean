import EcmaArraySparseSpec

/- A numeric-key observation is enough to describe these spread copies.
   An arbitrary initial length and one arbitrary bigint stand for the
   input at that key. Updates at other keys can still affect length. -/
namespace ECMA.Arrays.Sparse
open Primitive

structure Parameters where
  array : Ident
  value : Ident
  index : Ident
  deriving DecidableEq

structure File where
  name : Ident
  params : Parameters
  outputName : Ident
  edits : List Edit
  post : Parameters
  result : Ident
  spec : Contract
  deriving DecidableEq

def File.execute (f : File) (xs : List Int) (v : Int) := Sparse.execute v (copy xs) f.edits

def File.typed (f : File) (xs : List Int) (v : Int) (x : JSNumber) :=
  observe v (.numeric x) (original xs (.numeric x)) f.edits

def File.judge (f : File) (xs : List Int) (v : Int) (x : JSNumber) :=
  let out := f.execute xs v
  out.error.isNone && f.spec.run (copy xs) v x out.state

def File.Meets (f : File) (xs : List Int) (v : Int) (x : JSNumber) : Prop :=
  ∃ t, f.execute xs v = done t ∧ f.spec.run (copy xs) v x t = true

def State.inspect (s : State) (k : Key) : Option Observation :=
  match s.has k, s.get k with
  | false, .undef => some ⟨s.length, none⟩
  | true, .undef => some ⟨s.length, some none⟩
  | true, .big v => some ⟨s.length, some (some v)⟩
  | _, _ => none

def File.output (f : File) (xs : List Int) (v : Int) (x : JSNumber) :=
  let out := f.execute xs v
  if out.error.isSome then none else out.state.inspect (.numeric x)

def initial (length : Nat) (k : Key) (x : Int) : Observation :=
  ⟨length, if k.before length then some (some x) else none⟩

def element (xs : List Int) : Key → Int
  | .nat i => xs[i]?.getD 0
  | .other _ => 0

def File.symbolic (f : File) (length : Nat) (k : Key) (old v : Int) : Bool :=
  let prior := initial length k old
  f.spec.eval prior v k (observe v k prior f.edits)

variable {xs : List Int} {s : State} {k : Key} {o : Observation}

theorem Represents.inspect (h : Represents s k o) : s.inspect k = some o := by
  rw [State.inspect, h.1, h.2.1, h.2.2]
  cases o with
  | mk len slot =>
    cases slot with
    | none => rfl
    | some v => cases v <;> rfl

theorem initial_eq (xs : List Int) (k : Key) : initial xs.length k (element xs k) = original xs k := by
  cases k with
  | other => rfl
  | nat i =>
    by_cases inside : i < xs.length
    · simp [initial, original, element, Key.before, inside]
    · simp [initial, original, Key.before, inside]

theorem File.judge_iff (f : File) (xs : List Int) (v : Int) (x : JSNumber) :
    f.judge xs v x = true ↔ f.Meets xs v x := by
  unfold Meets judge
  cases f.execute xs v with
  | mk t e =>
    cases e <;> simp [done]

theorem File.exact (f : File) (valid : xs.length < NativeArray.limit) (v : Int) :
    ∃ t, f.execute xs v = done t ∧ Ordinary t ∧ ∀ x,
      Represents t (.numeric x) (f.typed xs v x) ∧
      f.output xs v x = some (f.typed xs v x) ∧
      f.judge xs v x = f.symbolic xs.length (.numeric x) (element xs (.numeric x)) v := by
  obtain ⟨t, performed, ok, observations⟩ := all_keys f.edits xs v valid
  have ran : f.execute xs v = done t := performed
  refine ⟨t, ran, ok, ?_⟩
  intro x
  have agree : Represents t (.numeric x) (f.typed xs v x) := observations _
  refine ⟨agree, ?_, ?_⟩
  · rw [output, ran]
    exact agree.inspect
  · simp only [judge, ran, done, Option.isNone_none, Bool.true_and, symbolic, initial_eq]
    exact f.spec.agrees v x valid ok.toValid agree

theorem File.conforms (f : File)
    (step : ∀ (length : Nat) (k : Key) (old v : Int), length < NativeArray.limit →
      f.symbolic length k old v = true)
    (valid : xs.length < NativeArray.limit) (v : Int) (x : JSNumber) :
    f.judge xs v x = true := by
  obtain ⟨_, _, _, observations⟩ := f.exact valid v
  rw [(observations x).2.2]
  exact step _ _ _ _ valid

-- The converse is exact when the key is supplied as a Number. A
-- constant array realizes every candidate old value at every live key.
theorem File.characterize (f : File) :
    (∀ xs : List Int, xs.length < NativeArray.limit → ∀ v x, f.judge xs v x = true) ↔
    ∀ (length : Nat) (x : JSNumber) (old v : Int), length < NativeArray.limit →
      f.symbolic length (.numeric x) old v = true := by
  constructor
  · intro property length x old v valid
    have len : (List.replicate length old).length < NativeArray.limit := by simpa using valid
    obtain ⟨_, _, _, observations⟩ := f.exact len v
    have ok := property _ len v x
    rw [(observations x).2.2, List.length_replicate] at ok
    have prior : initial length (.numeric x) (element (List.replicate length old) (.numeric x)) =
        initial length (.numeric x) old := by
      cases Key.numeric x with
      | other => rfl
      | nat i =>
        by_cases inside : i < length
        · simp [element, initial, Key.before, inside]
        · simp [initial, Key.before, inside]
    unfold symbolic at ok ⊢
    rwa [prior] at ok
  · intro property xs legal v x
    obtain ⟨_, _, _, observations⟩ := f.exact legal v
    rw [(observations x).2.2]
    exact property _ _ _ _ legal

end ECMA.Arrays.Sparse
