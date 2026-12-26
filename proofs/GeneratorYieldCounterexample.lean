import GeneratorYieldRead

/- Diagnostics run the same assertion as the checker. A concrete failure
   means that a completed call sequence returns that value with done=false
   and that the source assertion evaluates to false. An empty diagnosis
   rules out any yield on this input, even with an adversarial caller. -/
namespace ECMA.Generators.Yields
open Objects

inductive Defect where
  | empty
  | invalid (value : Int)
  deriving DecidableEq

def defect (xs : List Int) (test : Int → Bool) : Option Defect :=
  if xs.isEmpty then some .empty else (xs.find? (fun x => !(test x))).map .invalid

theorem defect_iff (xs : List Int) (test : Int → Bool) :
    (!xs.isEmpty && xs.all test) = false ↔ ∃ d, defect xs test = some d := by
  rw [← Option.isSome_iff_exists]
  by_cases h : xs.isEmpty = true
  · simp [defect,h]
  · simp [defect,h,Option.isSome_iff_ne_none,List.find?_eq_none,List.all_eq_false]

theorem defect_cases {xs : List Int} {test : Int → Bool} {d : Defect}
    (found : defect xs test = some d) :
    match d with
    | .empty => xs = []
    | .invalid n => n ∈ xs ∧ test n = false := by
  rw [defect] at found
  split at found
  · cases found
    exact List.isEmpty_iff.mp (by assumption)
  · obtain ⟨n,hit,rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨List.mem_of_find?_eq_some hit,by simpa using List.find?_some hit⟩

theorem observed_iff {rs : List Reply} {v : Val} :
    v ∈ observed rs ↔ Except.ok ⟨v,false⟩ ∈ rs := by
  rw [observed,List.mem_filterMap]
  constructor
  · rintro ⟨r,mem,ok⟩
    match r with
    | .ok ⟨_,false⟩ => cases ok; exact mem
    | .ok ⟨_,true⟩ | .error _ => contradiction
  · exact fun mem => ⟨_,mem,rfl⟩

def File.Violated (f : File) (x y : Int) : Prop :=
  Effect.Evaluates [f.postInput,f.postResult] [] (f.args x y) f.post.expr (.ok (.bool false))

def diagnose (ts js : List Nat) (x : Int) : Option Defect := do
  let f ← readPair ts js
  defect (f.output x) fun y => f.post.eval (f.args x y)

structure Counterexample (ts js : List Nat) (x : Int) (d : Defect) (h : Heap)
    (f : File) (rs : List Reply) : Prop where
  pair : Corresponds ts js f
  source : runFile (readTS ts) f.name x h (canonical (f.output x)) = some ⟨.completed,h,rs,[]⟩
  emitted : runFile (readJS js) f.name x h (canonical (f.output x)) = some ⟨.completed,h,rs,[]⟩
  reason : match d with
    | .empty => ∀ heap qs t, runFile (readTS ts) f.name x heap qs = some t →
        runFile (readJS js) f.name x heap qs = some t ∧ observed t.replies = []
    | .invalid y => reply y ∈ rs ∧ f.Violated x y

variable {ts js : List Nat} {x : Int} {d : Defect}

theorem failed_iff_diagnosed :
    check ts js x = some false ↔ ∃ d, diagnose ts js x = some d := by
  unfold check diagnose
  cases readPair ts js with
  | none => simp
  | some f =>
    simp only [Option.map_some,Option.some.injEq,Option.bind_eq_bind,Option.bind_some]
    exact defect_iff (f.output x) fun y => f.post.eval (f.args x y)

theorem refute (found : diagnose ts js x = some d) (h : Heap) :
    ¬ ProgramCorrect ts js ∧ ∃ f rs, Counterexample ts js x d h f rs := by
  refine ⟨failed_at x (failed_iff_diagnosed.mpr ⟨d,found⟩),?_⟩
  obtain ⟨f,parsed,hit⟩ := Option.bind_eq_some_iff.mp found
  have pair := readPair_iff.mp parsed
  obtain ⟨rs,left,right,full⟩ := pair.realized x h
  refine ⟨f,rs,pair,left,right,?_⟩
  have why := defect_cases hit
  cases d with
  | empty =>
    have empty : f.output x = [] := why
    intro heap qs t ran
    obtain ⟨_,_,also,same,_,_,_,sub⟩ := pair.total x heap qs
    cases Option.some.inj (ran.symm.trans also)
    rw [empty,List.map_nil] at sub
    exact ⟨same,List.sublist_nil.mp sub⟩
  | invalid y =>
    have wrong : y ∈ f.output x ∧ f.post.eval (f.args x y) = false := why
    have actual := Effect.evaluate_sound (f.post.agrees (f.args x y) (Reader.closed pair.1).2)
    rw [wrong.2] at actual
    refine ⟨observed_iff.mp ?_,actual⟩
    rw [full]
    exact List.mem_map.mpr ⟨y,wrong.1,rfl⟩

end ECMA.Generators.Yields
