import GenericFunction

/- Two independently instantiated generic parameters. An expression reads
   its arguments, tests tags, truthiness and nullishness, and selects an
   input. Either argument may be an opaque object or callable reference.
   The result can mention both type variables under unions/intersections.

   Each type variable occurs positively. Its smallest admissible meaning
   for a fixed argument is either empty or the singleton of that argument.
   Use distinct representatives of the two observations whenever possible
   to ensure that the checker never relies on accidental input equality. -/
namespace ECMA.GenericPairs
open ECMA.Assertions (Input Sample Domain samples)
open ECMA.GenericFunctions (Refinement Within Trial representative alternate)

inductive Side where
  | left | right
  deriving DecidableEq, Repr

def Side.pick {α : Type} (x y : α) : Side → α
  | .left => x
  | .right => y

inductive Test where
  | input (side : Side)
  | guard (side : Side) (test : Primitive.Expr)
  | neg (t : Test)
  | both (l r : Test)
  | either (l r : Test)
  deriving DecidableEq

def Test.run (x y : Input) : Test → Bool
  | .input side => (side.pick x y).truth
  | .guard side e => Assertions.evaluate (side.pick x y) e
  | .neg t => !t.run x y
  | .both l r => l.run x y && r.run x y
  | .either l r => l.run x y || r.run x y

theorem Test.stable (t : Test) (x y : Input) :
    t.run x.sample.value y.sample.value = t.run x y := by
  induction t with
  | input k => cases k <;> exact Input.sample_truth _
  | guard k e => cases k <;> exact Assertions.evaluate_stable e _
  | neg _ h => simp [run, h]
  | both _ _ a b | either _ _ a b => simp [run, a, b]

inductive Body where
  | output (side : Side)
  | branch (test : Test) (yes no : Body)
  deriving DecidableEq

def Body.run (x y : Input) : Body → Side
  | .output k => k
  | .branch c l r => if c.run x y then l.run x y else r.run x y

theorem Body.stable (b : Body) (x y : Input) :
    b.run x.sample.value y.sample.value = b.run x y := by
  induction b <;> simp_all [run, Test.stable]

structure Script where
  name : List Nat
  first : List Nat
  second : List Nat
  body : Body
  deriving DecidableEq

def Script.execute (s : Script) (x y : Input) := (s.body.run x y).pick x y

theorem Script.selects (s : Script) (x y : Input) :
    s.execute x y = x ∨ s.execute x y = y := by
  unfold execute
  cases s.body.run x y <;> simp [Side.pick]

inductive Ty where
  | parameter (side : Side)
  | concrete (domain : Domain)
  | union (l r : Ty)
  | inter (l r : Ty)
  deriving DecidableEq

def Ty.Accepts (p q : Refinement) (v : Input) : Ty → Prop
  | .parameter k => k.pick p q v
  | .concrete domain => domain.Accepts v
  | .union l r => l.Accepts p q v ∨ r.Accepts p q v
  | .inter l r => l.Accepts p q v ∧ r.Accepts p q v

def Ty.holds (v : Input) (first second : Bool) : Ty → Bool
  | .parameter k => k.pick first second
  | .concrete d => d.holds v
  | .union l r => l.holds v first second || r.holds v first second
  | .inter l r => l.holds v first second && r.holds v first second

theorem Ty.holds_iff (t : Ty) {p q : Refinement} {v : Input} {a b : Bool}
    (first : a = true ↔ p v) (second : b = true ↔ q v) :
    t.holds v a b = true ↔ t.Accepts p q v := by
  induction t with
  | parameter k => cases k <;> assumption
  | concrete d => exact d.holds_iff v
  | union _ _ l r | inter _ _ l r => simp [holds, Accepts, l, r]

theorem Ty.transfer (t : Ty) {p q a b : Refinement} {v w : Input} (same : v.tag = w.tag)
    (first : p v → a w) (second : q v → b w) :
    t.Accepts p q v → t.Accepts a b w := by
  induction t with
  | parameter k => cases k <;> assumption
  | concrete d => exact (GenericFunctions.Ty.concrete d).transfer same first
  | union _ _ l r => exact Or.imp l r
  | inter _ _ l r => exact And.imp l r

structure Parameter where
  name : List Nat
  upper : Domain
  argument : GenericFunctions.Ty
  deriving DecidableEq

def Parameter.Accepts (k : Parameter) (p : Refinement) (v : Input) :=
  Within k.upper p ∧ k.argument.Accepts p v

def Parameter.minimum (k : Parameter) (s : Sample) (second : Bool) : Trial :=
  ⟨s, second, !k.argument.holds (representative s second) false⟩

def Parameter.admits (k : Parameter) (t : Trial) :=
  t.allowed k.upper && k.argument.holds t.value t.singleton

theorem Parameter.admits_iff (k : Parameter) (t : Trial) :
    k.admits t = true ↔ k.Accepts t.inst t.value := by
  have member : t.singleton = true ↔ t.inst t.value := by simp [GenericFunctions.Trial.inst]
  simp only [admits, Accepts, Bool.and_eq_true, GenericFunctions.Trial.allowed_iff,
    k.argument.holds_iff member]

private theorem sample_tag (x : Input) (other : Bool) :
    (representative x.sample other).tag = x.tag := by
  have h := (representative x.sample other).sample_tag
  rw [GenericFunctions.sample_representative] at h
  exact h.symm.trans x.sample_tag

theorem Parameter.minimal {k : Parameter} {p : Refinement} {x : Input}
    (typed : k.Accepts p x) (second : Bool) :
    let t := k.minimum x.sample second
    k.Accepts t.inst t.value ∧ (t.singleton = true → p x) := by
  let t := k.minimum x.sample second
  have same : t.value.tag = x.tag := sample_tag x second
  let empty : Refinement := fun _ => False
  have used : t.singleton = true ↔ ¬ k.argument.Accepts empty t.value := by
    have zero : false = true ↔ empty t.value := by simp [empty]
    rw [← k.argument.holds_iff zero]
    change (!k.argument.holds t.value false) = true ↔ _
    rw [Bool.not_eq_true', Bool.eq_false_iff]
  have needs : t.singleton = true → p x := by
    intro necessary
    exact Classical.byContradiction fun notIn => used.mp necessary
      (k.argument.transfer same.symm (fun inside => notIn inside) typed.2)
  have bound : Within k.upper t.inst := by
    rintro z ⟨alive, rfl⟩
    exact (GenericFunctions.Ty.concrete k.upper).transfer (p := p) (q := t.inst)
      same.symm (fun _ => ⟨alive, rfl⟩) (typed.1 _ (needs alive))
  refine ⟨⟨bound, ?_⟩, needs⟩
  by_cases required : t.singleton = true
  · exact k.argument.transfer same.symm (fun _ => ⟨required, rfl⟩) typed.2
  · have works : k.argument.Accepts empty t.value :=
      Classical.byContradiction fun bad => required (used.mpr bad)
    exact k.argument.transfer rfl (fun bad => False.elim bad) works

-- Equal representatives of opposite sides certify that the observation
-- class has just one value. In particular, empty text and zero BigInt are
-- singletons, whereas the falsy-number class contains NaN and two zeros.
private theorem singleton_class (v : Input) (eq : v.sample.value = alternate v.sample) :
    v = v.sample.value := by
  cases v with
  | fn | obj => simp [Assertions.Input.sample, Assertions.Sample.value, alternate] at eq
  | prim a =>
    cases a with
    | null | undef => rfl
    | sym => simp [Assertions.Input.sample, Assertions.Sample.value, alternate] at eq
    | bool b => cases b <;> rfl
    | str s => cases s <;> first | rfl | simp [Assertions.Input.sample, Assertions.Sample.value, alternate] at eq
    | big n =>
      by_cases zero : n = 0
      · subst n; rfl
      · simp [Assertions.Input.sample, zero, Assertions.Sample.value, alternate] at eq
    | num n =>
      cases truth : truthy (.num n) <;>
        simp [Assertions.Input.sample, truth, Assertions.Sample.value, alternate] at eq

theorem separated {x y : Input} (eq : x.sample.value = alternate y.sample) : x = y := by
  have same : x.sample = y.sample := by
    have last : (alternate y.sample).sample = y.sample :=
      GenericFunctions.sample_representative y.sample true
    exact x.sample.value_sample.symm.trans ((congrArg Input.sample eq).trans last)
  have a := singleton_class x (by rw [same] at eq ⊢; exact eq)
  have b := singleton_class y (by rwa [same] at eq)
  exact a.trans ((congrArg Sample.value same).trans b.symm)

structure Function where
  body : Script
  first : Parameter
  second : Parameter
  result : Ty
  deriving DecidableEq

def Function.Valid (f : Function) :=
  ∀ p q : Refinement, ∀ x y, f.first.Accepts p x → f.second.Accepts q y →
    f.result.Accepts p q (f.body.execute x y)

abbrev Observation := Sample × Sample

def observations : List Observation := samples.flatMap fun l => samples.map (l, ·)

theorem observed (o : Observation) : o ∈ observations :=
  List.mem_flatMap.mpr ⟨o.1, o.1.mem, List.mem_map.mpr ⟨o.2, o.2.mem, rfl⟩⟩

def Function.firstTrial (f : Function) (o : Observation) := f.first.minimum o.1 false
def Function.secondTrial (f : Function) (o : Observation) := f.second.minimum o.2 true

def Function.Passes (f : Function) (o : Observation) :=
  let l := f.firstTrial o
  let r := f.secondTrial o
  f.first.Accepts l.inst l.value → f.second.Accepts r.inst r.value →
    f.result.Accepts l.inst r.inst (f.body.execute l.value r.value)

theorem Function.complete (f : Function) : (∀ o, f.Passes o) ↔ f.Valid := by
  constructor
  · intro all p q x y a b
    let o := (x.sample, y.sample)
    let l := f.firstTrial o
    let r := f.secondTrial o
    obtain ⟨ltyped, hasLeft⟩ := Parameter.minimal a false
    obtain ⟨rtyped, hasRight⟩ := Parameter.minimal b true
    have pass : f.result.Accepts l.inst r.inst (f.body.execute l.value r.value) :=
      all o ltyped rtyped
    have sameL : l.value.tag = x.tag := sample_tag x false
    have sameR : r.value.tag = y.tag := sample_tag y true
    have eq : l.value = r.value → x = y := separated
    have run : f.body.body.run l.value r.value = f.body.body.run x y := by
      have left : l.value.sample = x.sample := GenericFunctions.sample_representative _ false
      have right : r.value.sample = y.sample := GenericFunctions.sample_representative _ true
      rw [← f.body.body.stable l.value r.value, left, right, Body.stable]
    unfold Script.execute at pass ⊢
    rw [run] at pass
    generalize f.body.body.run x y = result at pass ⊢
    cases result with
    | left =>
      apply f.result.transfer (p := l.inst) (q := r.inst) sameL _ _ pass
      · exact fun h => hasLeft h.1
      · exact fun h => (eq h.2).symm ▸ hasRight h.1
    | right =>
      apply f.result.transfer (p := l.inst) (q := r.inst) sameR _ _ pass
      · exact fun h => eq h.2.symm ▸ hasLeft h.1
      · exact fun h => hasRight h.1
  · exact fun valid o => valid _ _ _ _

structure Witness where
  left : Sample
  right : Sample
  leftSingleton : Bool
  rightSingleton : Bool
  returned : Side
  deriving DecidableEq, Repr

def Witness.first (w : Witness) : Trial := ⟨w.left, false, w.leftSingleton⟩
def Witness.second (w : Witness) : Trial := ⟨w.right, true, w.rightSingleton⟩
def Witness.output (w : Witness) := w.returned.pick w.first.value w.second.value

def Function.observe (f : Function) (o : Observation) : Witness :=
  let l := f.firstTrial o
  let r := f.secondTrial o
  ⟨o.1, o.2, l.singleton, r.singleton, f.body.body.run l.value r.value⟩

def Function.issue (f : Function) (o : Observation) : Bool :=
  let l := f.firstTrial o
  let r := f.secondTrial o
  let out := f.body.execute l.value r.value
  f.first.admits l && f.second.admits r &&
    !f.result.holds out (l.contains out) (r.contains out)

theorem Function.issue_iff (f : Function) (o : Observation) :
    f.issue o = true ↔
      f.first.Accepts (f.firstTrial o).inst (f.firstTrial o).value ∧
      f.second.Accepts (f.secondTrial o).inst (f.secondTrial o).value ∧
      ¬ f.result.Accepts (f.firstTrial o).inst (f.secondTrial o).inst
        (f.body.execute (f.firstTrial o).value (f.secondTrial o).value) := by
  let v := f.body.execute (f.firstTrial o).value (f.secondTrial o).value
  simp only [issue, Bool.and_eq_true, Parameter.admits_iff, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, and_assoc]
  rw [f.result.holds_iff ((f.firstTrial o).contains_iff v) ((f.secondTrial o).contains_iff v)]

def Function.verdict (f : Function) := (observations.find? f.issue).map f.observe

def Function.Reproduces (f : Function) (w : Witness) :=
  f.first.Accepts w.first.inst w.first.value ∧ f.second.Accepts w.second.inst w.second.value ∧
  f.body.body.run w.first.value w.second.value = w.returned ∧
  f.body.execute w.first.value w.second.value = w.output ∧
  ¬ f.result.Accepts w.first.inst w.second.inst w.output

theorem Function.verdict_iff (f : Function) : f.verdict = none ↔ f.Valid := by
  rw [← f.complete]
  simp only [verdict, Option.map_eq_none_iff, List.find?_eq_none, issue_iff]
  constructor
  · intro safe o a b
    exact Classical.byContradiction fun bad => safe o (observed o) ⟨a, b, bad⟩
  · exact fun proved o _ bad => bad.2.2 (proved o bad.1 bad.2.1)

theorem Function.reproduces {f : Function} {w : Witness} (hit : f.verdict = some w) :
    f.Reproduces w := by
  obtain ⟨o, found, rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨a, b, failed⟩ := (f.issue_iff o).mp (List.find?_some found)
  exact ⟨a, b, rfl, rfl, failed⟩

theorem Function.Reproduces.refutes {f : Function} {w : Witness} (bad : f.Reproduces w) :
    ¬ f.Valid := by
  rintro valid
  obtain ⟨a, b, _, result, wrong⟩ := bad
  exact wrong (result ▸ valid _ _ _ _ a b)

structure File where
  functions : List Function
  deriving DecidableEq

def File.scripts (f : File) := f.functions.map Function.body
def File.names (f : File) := f.scripts.map Script.name
def File.count (f : File) := f.functions.length
def File.verdicts (f : File) := f.functions.map Function.verdict
def File.verify (f : File) := f.verdicts.all Option.isNone
def File.Valid (f : File) := ∀ fn ∈ f.functions, fn.Valid

theorem File.count_eq (f : File) : f.verdicts.length = f.count ∧ f.names.length = f.count := by
  simp [verdicts, count, names, scripts]

theorem File.name_at {f : File} {i : Nat} {fn : Function} (pos : f.functions[i]? = some fn) :
    f.names[i]? = some fn.body.name := by simp [names, scripts, pos]

theorem File.verdict_at {f : File} {i : Nat} {ans : Option Witness} :
    f.verdicts[i]? = some ans ↔ ∃ fn, f.functions[i]? = some fn ∧ fn.verdict = ans := by
  rw [verdicts, List.getElem?_map, Option.map_eq_some_iff]

theorem File.verify_iff (f : File) : f.verify = true ↔ f.Valid := by
  simp [verify, verdicts, List.all_eq_true, Function.verdict_iff, Valid]


def Function.HasInput (f : Function) :=
  ∃ (p q : Refinement) (x y : Input), f.first.Accepts p x ∧ f.second.Accepts q y

def Function.hasInput (f : Function) :=
  f.first.argument.hasValue f.first.upper && f.second.argument.hasValue f.second.upper

theorem Function.hasInput_iff (f : Function) : f.hasInput = true ↔ f.HasInput := by
  rw [hasInput,Bool.and_eq_true,GenericFunctions.Ty.hasValue_iff,GenericFunctions.Ty.hasValue_iff]
  constructor
  · rintro ⟨⟨p,x,l⟩,⟨q,y,r⟩⟩
    exact ⟨p,q,x,y,l,r⟩
  · rintro ⟨p,q,x,y,l,r⟩
    exact ⟨⟨p,x,l⟩,⟨q,y,r⟩⟩

theorem Function.empty_valid {f : Function} (empty : ¬f.HasInput) : f.Valid :=
  fun p q x y a b => False.elim (empty ⟨p,q,x,y,a,b⟩)

end ECMA.GenericPairs
