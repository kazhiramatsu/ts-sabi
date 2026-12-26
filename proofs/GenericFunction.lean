import Overload

/- One unary type parameter ranges over arbitrary predicates inside its
   declared bound. Its occurrences in unions and intersections are
   positive. To test a call at x one can shrink the predicate to either
   the empty set or {x}. Two representatives for each non-singleton
   branch class distinguish returning the argument from substituting a
   fixed value of the same type. No assertion is used as evidence.

   Values include opaque object identities and callable identities.
   There is no property access, ambient state, coercion hook or call to
   another function. Numeric equality of refinements distinguishes signed
   zeros and equates NaNs. A singleton is a semantic instantiation, even
   for values with no literal-type notation in TypeScript. -/
namespace ECMA.GenericFunctions
open ECMA.Assertions (Input Domain Sample samples)
open ECMA.Overloads (Script Returned)

abbrev Refinement := Input → Prop

def Within (upper : Domain) (p : Refinement) := ∀ v, p v → upper.Accepts v

inductive Ty where
  | param
  | concrete (domain : Domain)
  | union (left right : Ty)
  | inter (left right : Ty)
  deriving DecidableEq

def Ty.Accepts (p : Refinement) (v : Input) : Ty → Prop
  | .param => p v
  | .concrete d => d.Accepts v
  | .union l r => l.Accepts p v ∨ r.Accepts p v
  | .inter l r => l.Accepts p v ∧ r.Accepts p v

def Ty.holds (v : Input) (member : Bool) : Ty → Bool
  | .param => member
  | .concrete d => d.holds v
  | .union l r => l.holds v member || r.holds v member
  | .inter l r => l.holds v member && r.holds v member

theorem Ty.holds_iff (ty : Ty) {p : Refinement} {v : Input} {b : Bool}
    (member : b = true ↔ p v) : ty.holds v b = true ↔ ty.Accepts p v := by
  induction ty <;> simp_all [holds, Accepts]

private theorem domain_transfer (d : Domain) {v w : Input} (same : v.tag = w.tag) :
    d.Accepts v ↔ d.Accepts w := by
  induction d <;> simp_all [Assertions.Domain.Accepts]

theorem Ty.transfer (ty : Ty) {p q : Refinement} {v w : Input} (same : v.tag = w.tag)
    (mono : p v → q w) : ty.Accepts p v → ty.Accepts q w := by
  induction ty with
  | param => exact mono
  | concrete d => exact (domain_transfer d same).mp
  | union _ _ a b => exact Or.imp a b
  | inter _ _ a b => exact And.imp a b

theorem Ty.monotone (ty : Ty) {p q : Refinement} (larger : ∀ v, p v → q v) (v : Input) :
    ty.Accepts p v → ty.Accepts q v := ty.transfer rfl (larger v)

private def sameValue : Input → Input → Bool
  | .prim (.num a), .prim (.num b) => a.same b
  | .prim a, .prim b => strict a b
  | .obj a, .obj b | .fn a, .fn b => a == b
  | _, _ => false

private theorem sameValue_iff (x y : Input) : sameValue x y = true ↔ x = y := by
  cases x with
  | fn | obj => cases y <;> simp [sameValue]
  | prim a =>
    cases y with
    | fn | obj => simp [sameValue]
    | prim b => cases a <;> cases b <;> simp [sameValue, strict, JSNumber.same]

def alternate : Sample → Input
  | .text => .prim (.str [98])
  | .zeroNumber => .prim (.num .negZero)
  | .number => .prim (.num (.ord (-4607182418800017408)))
  | .big => .prim (.big (-1))
  | .symbol => .prim (.sym 1)
  | .object => .obj 1
  | .fn => .fn 1
  | s => s.value

def representative (sample : Sample) (second : Bool) : Input :=
  if second then alternate sample else sample.value

theorem sample_representative (s : Sample) (second : Bool) :
    (representative s second).sample = s := by
  cases second <;> cases s <;> rfl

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

private theorem representative_avoids (v fixed : Input) :
    ∃ b, fixed = representative v.sample b → fixed = v := by
  by_cases eq : fixed = v.sample.value
  · exact ⟨true, fun other => eq.trans (singleton_class v (eq.symm.trans other)).symm⟩
  · exact ⟨false, fun h => False.elim (eq h)⟩

-- The chosen representative preserves the tag of the result. Whenever
-- its result is the representative itself, the original input will also
-- be returned unchanged. This additional implication is essential for T.
theorem representative_for (p : Script) (v : Input) :
    ∃ b, let u := representative v.sample b
         u.tag = v.tag ∧ (p.execute u).tag = (p.execute v).tag ∧
           (p.execute u = u → p.execute v = v) := by
  obtain ⟨b, avoids⟩ := representative_avoids v (p.execute v)
  let u := representative v.sample b
  have same : u.sample = v.sample := sample_representative _ _
  have body : p.body.run u = p.body.run v := by
    rw [← p.body.stable u, same, p.body.stable]
  refine ⟨b, ?_, ?_, ?_⟩
  · exact u.sample_tag.symm.trans ((congrArg (fun s : Sample => s.value.tag) same).trans v.sample_tag)
  · exact (p.stable u).symm.trans
      ((congrArg (fun s : Sample => (p.execute s.value).tag) same).trans (p.stable v))
  · change p.execute u = u → p.execute v = v
    unfold Overloads.Script.execute at avoids ⊢
    rw [body]
    generalize p.body.run v = result at avoids ⊢
    cases result <;> first | exact fun _ => rfl | exact avoids

structure Trial where
  input : Sample
  second : Bool
  singleton : Bool
  deriving DecidableEq, Repr

def Trial.value (t : Trial) := representative t.input t.second
def Trial.inst (t : Trial) : Refinement := fun x => t.singleton = true ∧ x = t.value

def trials := samples.flatMap fun s =>
  [Trial.mk s false false, ⟨s, false, true⟩, ⟨s, true, false⟩, ⟨s, true, true⟩]

theorem Trial.mem (t : Trial) : t ∈ trials := by
  obtain ⟨s, b, a⟩ := t
  refine List.mem_flatMap.mpr ⟨s, s.mem, ?_⟩
  cases b <;> cases a <;> simp

structure Function where
  body : Script
  parameter : List Nat
  upper : Domain
  argument : Ty
  result : Ty
  deriving DecidableEq

def Function.Valid (f : Function) :=
  ∀ p : Refinement, Within f.upper p → ∀ v,
    f.argument.Accepts p v → f.result.Accepts p (f.body.execute v)

def Function.Passes (f : Function) (t : Trial) :=
  Within f.upper t.inst → f.argument.Accepts t.inst t.value →
    f.result.Accepts t.inst (f.body.execute t.value)

theorem Function.complete (f : Function) : (∀ t, f.Passes t) ↔ f.Valid := by
  constructor
  · classical
    intro tests p restricted v admitted
    obtain ⟨b, inputTag, outputTag, preserves⟩ := representative_for f.body v
    let t : Trial := ⟨v.sample, b, decide (p v)⟩
    have singleton : t.singleton = true ↔ p v := by simp [t]
    have allowed : Within f.upper t.inst := by
      rintro x ⟨inside, rfl⟩
      exact (domain_transfer f.upper inputTag).mpr (restricted v (singleton.mp inside))
    have accepts := f.argument.transfer (p := p) (q := t.inst) inputTag.symm
      (fun h => ⟨singleton.mpr h, rfl⟩) admitted
    refine f.result.transfer outputTag ?_ (tests t allowed accepts)
    rintro ⟨inside, equal⟩
    rw [preserves equal]
    exact singleton.mp inside
  · intro valid t allowed
    exact valid _ allowed t.value

def Trial.allowed (upper : Domain) (t : Trial) := !t.singleton || upper.holds t.value
def Trial.contains (v : Input) (t : Trial) := t.singleton && sameValue v t.value

theorem Trial.allowed_iff (t : Trial) (upper : Domain) :
    t.allowed upper = true ↔ Within upper t.inst := by
  cases h : t.singleton <;> simp [allowed, Within, inst, h]

theorem Trial.contains_iff (t : Trial) (v : Input) :
    t.contains v = true ↔ t.inst v := by
  simp [contains, inst, sameValue_iff]

def Function.issue (f : Function) (t : Trial) : Bool :=
  let out := f.body.execute t.value
  t.allowed f.upper && f.argument.holds t.value t.singleton && !f.result.holds out (t.contains out)

theorem Function.issue_iff (f : Function) (t : Trial) :
    f.issue t = true ↔ Within f.upper t.inst ∧ f.argument.Accepts t.inst t.value ∧
      ¬ f.result.Accepts t.inst (f.body.execute t.value) := by
  have input : t.singleton = true ↔ t.inst t.value := by simp [Trial.inst]
  simp only [issue, Bool.and_eq_true, Trial.allowed_iff, f.argument.holds_iff input,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, f.result.holds_iff (t.contains_iff (f.body.execute t.value)), and_assoc]

structure Witness where
  input : Sample
  second : Bool
  singleton : Bool
  returned : Returned
  deriving DecidableEq, Repr

def Witness.trial (w : Witness) : Trial := ⟨w.input, w.second, w.singleton⟩
def Witness.value (w : Witness) := w.trial.value
def Witness.inst (w : Witness) := w.trial.inst

def Function.observe (f : Function) (t : Trial) : Witness :=
  ⟨t.input, t.second, t.singleton, f.body.body.run t.value⟩

def Function.verdict (f : Function) := (trials.find? f.issue).map f.observe

def Function.Reproduces (f : Function) (w : Witness) :=
  Within f.upper w.inst ∧ f.argument.Accepts w.inst w.value ∧
    f.body.body.run w.value = w.returned ∧ f.body.execute w.value = w.returned.value w.value ∧
    ¬ f.result.Accepts w.inst (w.returned.value w.value)

theorem Function.verdict_iff (f : Function) : f.verdict = none ↔ f.Valid := by
  rw [← f.complete]
  simp only [verdict, Option.map_eq_none_iff, List.find?_eq_none, issue_iff]
  constructor
  · intro ok t allowed inside
    exact Classical.byContradiction fun bad => ok t t.mem ⟨allowed, inside, bad⟩
  · intro ok t _ bad
    exact bad.2.2 (ok t bad.1 bad.2.1)

theorem Function.reproduces {f : Function} {w : Witness} (hit : f.verdict = some w) :
    f.Reproduces w := by
  obtain ⟨t, found, rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨allowed, inside, failed⟩ := (f.issue_iff t).mp (List.find?_some found)
  exact ⟨allowed, inside, rfl, rfl, failed⟩

theorem Function.Reproduces.refutes {f : Function} {w : Witness} (failure : f.Reproduces w) :
    ¬ f.Valid := by
  obtain ⟨allowed, inside, _, exactValue, failed⟩ := failure
  intro valid
  exact failed (exactValue ▸ valid _ allowed _ inside)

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

-- Check the existence of an input independently of the return claim.
-- Positive occurrences in the argument let us enlarge an admissible
-- refinement to its entire upper bound. Any witness can then be replaced
-- by its sample because the remaining tests only inspect the value tag.
def Ty.hasValue (arg : Ty) (upper : Domain) : Bool :=
  samples.any fun s => arg.holds s.value (upper.holds s.value)

theorem Ty.hasValue_iff (arg : Ty) (upper : Domain) :
    arg.hasValue upper = true ↔
      ∃ (p : Refinement) (v : Input), Within upper p ∧ arg.Accepts p v := by
  let bound : Refinement := fun v => upper.Accepts v
  have decision (v : Input) : arg.holds v (upper.holds v) = true ↔ arg.Accepts bound v :=
    arg.holds_iff (upper.holds_iff v)
  rw [hasValue, List.any_eq_true]
  constructor
  · rintro ⟨s,_,ok⟩
    exact ⟨bound,s.value,fun _ h => h,(decision _).mp ok⟩
  · rintro ⟨p,v,within,ok⟩
    refine ⟨v.sample,v.sample.mem,(decision _).mpr ?_⟩
    exact arg.transfer v.sample_tag.symm
      (fun inside => (domain_transfer upper v.sample_tag).mpr (within v inside)) ok

def Function.HasInput (f : Function) :=
  ∃ (p : Refinement) (v : Input), Within f.upper p ∧ f.argument.Accepts p v

def Function.hasInput (f : Function) := f.argument.hasValue f.upper

theorem Function.hasInput_iff (f : Function) : f.hasInput = true ↔ f.HasInput :=
  f.argument.hasValue_iff f.upper

theorem Function.empty_valid {f : Function} (empty : ¬f.HasInput) : f.Valid :=
  fun p restricted v admitted => False.elim (empty ⟨p,v,restricted,admitted⟩)

end ECMA.GenericFunctions
