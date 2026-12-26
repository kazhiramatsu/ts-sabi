import EcmaArrayIndexedContract

/- Each map creates a fresh array, completes before the next traversal,
   and preserves length. Consequently all stages see the same index for
   an element. No filter, mutation, or nonstandard species is allowed. -/
namespace ECMA.Arrays.Indexed
open Methods

structure Stage where
  item : Ident
  position : Option Ident
  body : Formula
  deriving DecidableEq

def applyStages (c : Int) (i : Nat) (x : Int) : List Stage → Int
  | [] => x
  | stage :: rest => applyStages c i (stage.body.value c i x) rest

def executeStages (c : Int) (xs : List Int) : List Stage → Except Failure (List Int)
  | [] => .ok xs
  | stage :: rest =>
    (Methods.map (stage.body.transform c) () xs).result.bind fun ys => executeStages c ys rest

def typedStages (c : Int) (xs : List Int) : List Stage → Term (List Int)
  | [] => Term.ret xs
  | stage :: rest =>
    Term.bind (Term.mapIndexed (fun x i => stage.body.transformTerm c (call xs i x)) xs)
      (fun ys => typedStages c ys rest)

variable {xs : List Int}

private theorem identity (xs : List Int) : xs = xs.mapIdx fun _ x => x := by
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [List.getElem_mapIdx]

theorem execute_stages (c : Int) (stages : List Stage) (valid : xs.length < NativeArray.limit) :
    executeStages c xs stages = .ok (xs.mapIdx fun i x => applyStages c i x stages) := by
  induction stages generalizing xs with
  | nil => exact congrArg Except.ok (identity xs)
  | cons stage rest ih =>
    rw [executeStages, stage.body.maps c valid]
    simp only [Except.bind]
    rw [ih (by simpa using valid), List.mapIdx_mapIdx]
    rfl

theorem typed_stages (c : Int) (stages : List Stage) (valid : xs.length < NativeArray.limit) :
    (typedStages c xs stages).execute = .ok (xs.mapIdx fun i x => applyStages c i x stages) := by
  induction stages generalizing xs with
  | nil => exact congrArg Except.ok (identity xs)
  | cons stage rest ih =>
    rw [typedStages, Term.execute_bind, stage.body.maps_typed c valid]
    simp only [Except.bind]
    rw [ih (by simpa using valid), List.mapIdx_mapIdx]
    rfl

structure File where
  name : Ident
  array : Ident
  capture : Option Ident
  stages : List Stage
  postArray : Ident
  postCapture : Option Ident
  result : Ident
  item : Ident
  position : Ident
  spec : Formula
  deriving DecidableEq

def File.execute (f : File) (xs : List Int) (c : Int) := executeStages c xs f.stages

def File.typed (f : File) (xs : List Int) (c : Int) := typedStages c xs f.stages

def File.output (f : File) (xs : List Int) (c : Int) := (f.execute xs c).toOption

def File.test (f : File) (c : Int) (i : Nat) (x : Int) := applyStages c i x f.stages

def File.expected (f : File) (c : Int) (i : Nat) (x : Int) := f.spec.value c i x

def File.post (f : File) (xs : List Int) (c : Int) (ys : List Int) := f.spec.post c xs ys

def File.checked (f : File) (xs : List Int) (c : Int) (ys : List Int) := f.spec.check c xs ys

def File.judge (f : File) (xs : List Int) (c : Int) :=
  (f.output xs c).any fun ys => (f.checked xs c ys).toOption == some true

theorem File.executes (f : File) (c : Int) (valid : xs.length < NativeArray.limit) :
    f.execute xs c = .ok (xs.mapIdx (f.test c)) := execute_stages c f.stages valid

theorem File.typed_executes (f : File) (c : Int) (valid : xs.length < NativeArray.limit) :
    (f.typed xs c).execute = .ok (xs.mapIdx (f.test c)) := typed_stages c f.stages valid

theorem File.positions (f : File) (c : Int) (valid : xs.length < NativeArray.limit) :
    ∃ ys, f.output xs c = some ys ∧ ys.length = xs.length ∧
      ∀ i, ys[i]? = xs[i]?.map (f.test c i) := by
  refine ⟨xs.mapIdx (f.test c), ?_, List.length_mapIdx, fun _ => List.getElem?_mapIdx⟩
  rw [output, f.executes c valid]
  rfl

private theorem judge_generic (out : Except Failure (List Int)) (post : List Int → Except Failure Bool) :
    (out.toOption.any fun ys => (post ys).toOption == some true) = true ↔
      ∃ ys, out = .ok ys ∧ post ys = .ok true := by
  cases out with
  | error => simp [Except.toOption]
  | ok ys =>
    simp only [Except.toOption, Option.any_some, Except.ok.injEq, exists_eq_left']
    cases post ys <;> simp

theorem File.judge_iff (f : File) (xs : List Int) (c : Int) :
    f.judge xs c = true ↔ ∃ ys, f.execute xs c = .ok ys ∧ f.checked xs c ys = .ok true :=
  judge_generic (f.execute xs c) (f.checked xs c)

private theorem ok_iff {result : List Int} {post : List Int → Except Failure Bool} :
    (∃ ys, Except.ok (ε := Failure) result = .ok ys ∧ post ys = .ok true) ↔
      post result = .ok true := by
  simp

theorem File.pointwise (f : File) (c : Int) (valid : xs.length < NativeArray.limit) :
    f.judge xs c = true ↔ ∀ i (h : i < xs.length), f.test c i xs[i] = f.expected c i xs[i] := by
  rw [f.judge_iff, f.executes c valid]
  rw [ok_iff (post := f.checked xs c)]
  rw [checked, (f.spec.correct c valid (by simpa using valid)).1]
  constructor
  · intro eq i h
    have same := congrArg (fun ys => ys[i]?) eq
    simpa [List.getElem?_mapIdx, List.getElem?_eq_getElem h, expected] using same
  · intro all
    apply List.ext_getElem (by simp)
    intro i here _
    rw [List.getElem_mapIdx, List.getElem_mapIdx]
    exact all i (by simpa using here)

theorem File.conforms (f : File)
    (step : ∀ c i x, f.test c i x = f.expected c i x)
    (c : Int) (valid : xs.length < NativeArray.limit) :
    f.judge xs c = true :=
  (f.pointwise c valid).mpr fun i _ => step c i _

-- Every legal index may hold every bigint. For necessity choose one
-- constant array with that index. No such array is allocated by the
-- verifier's positive proof procedure.
theorem File.characterize (f : File) :
    (∀ xs : List Int, xs.length < NativeArray.limit → ∀ c : Int, f.judge xs c = true) ↔
     ∀ (c : Int) (i : Nat) (x : Int), i + 1 < NativeArray.limit →
       f.test c i x = f.expected c i x := by
  constructor
  · intro all c i x legal
    have len : (List.replicate (i + 1) x).length < NativeArray.limit := by simpa using legal
    have yes := (f.pointwise c len).mp (all _ len c) i (by simp)
    simpa using yes
  · intro step xs valid c
    exact (f.pointwise c valid).mpr fun i h => step c i _ (by omega)

theorem File.agrees (f : File) (c : Int) (valid : xs.length < NativeArray.limit) :
    ∃ ys, (f.typed xs c).execute = .ok ys ∧ f.execute xs c = .ok ys ∧
      ys.length = xs.length ∧ ∀ b, (f.post xs c ys).execute = .ok b ↔ f.checked xs c ys = .ok b := by
  refine ⟨_, f.typed_executes c valid, f.executes c valid, List.length_mapIdx, ?_⟩
  intro b
  rw [post, checked, f.spec.post_executes c valid,
    f.spec.checks c valid (by simpa using valid), Except.ok.injEq, Except.ok.injEq]

end ECMA.Arrays.Indexed
