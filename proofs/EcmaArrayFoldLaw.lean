import EcmaArrayFoldGain

namespace ECMA.Arrays.Methods

/- Two reducers with constant accumulator multipliers are equivalent
   exactly when they agree on the empty array, all singletons, and all
   repeated pairs. Unequal multipliers can be unobservable when every
   input preserves the initial state. -/
def Fold.gain (fold : Fold) : Option Int :=
  if fold.item = fold.acc then none else Gain.multiplier fold.acc fold.body

def Stage.unconditional : Stage → Bool
  | .map .. => true
  | .filter .. => false

def File.gains (f : File) : Option (Int × Int) := do
  let k ← f.body.gain
  let l ← f.spec.gain
  _root_.guard (k = 1 ∨ f.stages.all Stage.unconditional)
  return (k,l)

def File.first (f : File) (c x : Int) := f.step c (f.initial c) x
def File.expectedFirst (f : File) (c x : Int) := f.expectedStep c (f.expectedInitial c) x

structure Gains (f : File) (k l : Int) : Prop where
  left : ∀ c a x, f.step c a x = f.first c x + k * (a - f.initial c)
  right : ∀ c a x, f.expectedStep c a x = f.expectedFirst c x + l * (a - f.expectedInitial c)

variable {fold : Fold} {f : File} {k l : Int}

theorem Fold.step_change (ok : fold.gain = some k) (s : Effect.Store) (a b x : Int) :
    fold.step s a x = fold.step s b x + k * (a-b) := by
  rw [gain] at ok
  split at ok
  · contradiction
  next different =>
    apply Gain.multiplier_shift _ fold.body ok
    intro name
    unfold Effect.put
    split
    next eq => rw [eq,ite_eq_right different]; simp
    next =>
      split <;> simp <;> omega

theorem emit_always (stages : List Stage) (all : stages.all Stage.unconditional = true)
    (s : Effect.Store) (x : Int) : ∃ y, emit s x stages = some y := by
  induction stages generalizing x with
  | nil => exact ⟨_,rfl⟩
  | cons stage rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    cases stage with
    | filter => cases all.1
    | map name e => exact ih all.2 (e.eval (Effect.put s name x))

theorem File.gains_correct (ok : f.gains = some (k,l)) : Gains f k l := by
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨b,hb,more⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,applies,ret⟩ := Option.bind_eq_some_iff.mp more
  cases ret
  simp [_root_.guard] at applies
  constructor
  · intro c state x
    dsimp only [first,step]
    cases emitted : emit (close f.capture c) x f.stages with
    | some y => exact Fold.step_change ha _ _ _ _
    | none =>
      by_cases one : k = 1
      · simp [one]; omega
      · obtain ⟨y,h⟩ := emit_always _ (List.all_eq_true.mpr (applies one)) (close f.capture c) x
        rw [h] at emitted
        contradiction
  · intro c state x
    exact Fold.step_change hb _ _ _ _

theorem File.judge_fold (f : File) (xs : List Int) (c : Int) :
    f.judge xs c = true ↔ xs.foldl (f.step c) (f.initial c) =
      xs.foldl (f.expectedStep c) (f.expectedInitial c) := by
  rw [judge_iff, f.fuses]
  simp only [Except.ok.injEq,exists_eq_left',post_iff]

theorem Gains.pair (law : Gains f k l) (c x : Int) (seed : f.initial c = f.expectedInitial c)
    (one : f.first c x = f.expectedFirst c x) :
    f.judge [x,x] c = true ↔ k = l ∨ f.first c x = f.initial c := by
  rw [File.judge_fold]
  change f.step c (f.first c x) x = f.expectedStep c (f.expectedFirst c x) x ↔ _
  rw [law.left,law.right,← seed,← one]
  constructor
  · intro eq
    have zero : (k-l)*(f.first c x-f.initial c) = 0 := by rw [Int.sub_mul]; omega
    rcases Int.mul_eq_zero.mp zero with same | still
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rintro (rfl | still)
    · rfl
    · simp [still]

theorem fixed_fold (step : Int → Int → Int) (initial : Int) (xs : List Int)
    (fixed : ∀ x, step initial x = initial) : xs.foldl step initial = initial := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,fixed,ih]

theorem Gains.complete (law : Gains f k l)
    (seed : ∀ c, f.initial c = f.expectedInitial c)
    (one : ∀ c x, f.first c x = f.expectedFirst c x)
    (stable : k = l ∨ ∀ c x, f.first c x = f.initial c)
    (xs : List Int) (c : Int) : f.judge xs c = true := by
  rcases stable with rfl | fixed
  · apply f.conforms seed
    intro d a x
    rw [law.left,law.right,one,seed]
  · rw [File.judge_fold,fixed_fold _ _ _ (fixed c)]
    exact (seed c).trans (fixed_fold (f.expectedStep c) (f.expectedInitial c) xs
      (fun x => (one c x).symm.trans ((fixed c x).trans (seed c)))).symm

theorem Gains.small_iff (law : Gains f k l) :
    (∀ xs : List Int, xs.length < NativeArray.limit → ∀ c, f.judge xs c = true) ↔
      (∀ c, f.judge [] c = true) ∧ (∀ c x, f.judge [x] c = true) ∧
      ∀ c x, f.judge [x,x] c = true := by
  constructor
  · intro all
    exact ⟨all [] (by decide),fun c x => all [x] (show 1 < NativeArray.limit by decide) c,
      fun c x => all [x,x] (show 2 < NativeArray.limit by decide) c⟩
  · rintro ⟨empty,one,pair⟩ xs _ c
    have seed (d : Int) : f.initial d = f.expectedInitial d :=
      (f.judge_fold [] d).mp (empty d)
    have first (d x : Int) : f.first d x = f.expectedFirst d x :=
      (f.judge_fold [x] d).mp (one d x)
    apply law.complete seed first _ xs c
    by_cases same : k = l
    · exact Or.inl same
    exact Or.inr fun d x => ((law.pair d x (seed d) (first d x)).mp (pair d x)).resolve_left same

end ECMA.Arrays.Methods
