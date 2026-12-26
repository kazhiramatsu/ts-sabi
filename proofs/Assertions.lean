import GuardSource
import EcmaOperatorLaws

/- Assertion functions operate on a unary primitive or object input.
   Objects are opaque identities, distinguished only by callability.
   No property access, coercion hook, or browser HTMLDDA exotic object
   is involved. Constructor errors report their kind and message. -/
namespace ECMA.Assertions
open Primitive

inductive Input where
  | prim (v : Value)
  | obj (id : Nat)
  | fn (id : Nat)

def Input.truth : Input → Bool
  | .prim v => truthy v
  | .obj _ | .fn _ => true

def Input.typeof : Input → Primitive.Guard
  | .prim v => typeOf v.tag
  | .obj _ => .obj
  | .fn _ => .fn

theorem primitive_typeof (v : Value) :
    Source.nameTag ((typeName v).map UInt16.toNat) = some (Input.prim v).typeof :=
  typeName_spec v

def Input.missing (t : NullTest) : Input → Bool
  | .prim v => match t with
    | .null => strict v .null
    | .undef => strict v .undef
    | .either => v.nullish
  | _ => false

theorem nullish_eq (v : Value) :
    binary .looseEq v .null = some (.ok (.bool ((Input.prim v).missing .either))) :=
  (loose_nullish v).1

def Input.tag : Input → Option Atom
  | .prim v => some v.tag
  | _ => none

-- Exactly the realizable combinations of primitive tag, ToBoolean
-- and callability. Neither the input set nor the proof is sample-bound.
inductive Sample where
  | emptyText | text | zeroNumber | number | zeroBig | big
  | falsity | truth | symbol | null | undef | object | fn
  deriving DecidableEq, Repr

def Sample.label : Sample → String
  | .emptyText => "emptyText"
  | .text => "text"
  | .zeroNumber => "zeroNumber"
  | .number => "number"
  | .zeroBig => "zeroBig"
  | .big => "big"
  | .falsity => "falsity"
  | .truth => "truth"
  | .symbol => "symbol"
  | .null => "null"
  | .undef => "undef"
  | .object => "object"
  | .fn => "fn"

def samples : List Sample :=
  [.emptyText, .text, .zeroNumber, .number, .zeroBig, .big,
   .falsity, .truth, .symbol, .null, .undef, .object, .fn]

theorem Sample.mem (s : Sample) : s ∈ samples := by cases s <;> decide

def Sample.value : Sample → Input
  | .emptyText => .prim (.str [])
  | .text => .prim (.str [97])
  | .zeroNumber => .prim (.num (.ord 0))
  | .number => .prim (.num (.ord 4607182418800017408))
  | .zeroBig => .prim (.big 0)
  | .big => .prim (.big 1)
  | .falsity => .prim (.bool false)
  | .truth => .prim (.bool true)
  | .symbol => .prim (.sym 0)
  | .null => .prim .null
  | .undef => .prim .undef
  | .object => .obj 0
  | .fn => .fn 0

def Input.sample : Input → Sample
  | .prim (.str s) => if s.isEmpty then .emptyText else .text
  | .prim (.num n) => if truthy (.num n) then .number else .zeroNumber
  | .prim (.big n) => if n == 0 then .zeroBig else .big
  | .prim (.bool b) => if b then .truth else .falsity
  | .prim (.sym _) => .symbol
  | .prim .null => .null
  | .prim .undef => .undef
  | .obj _ => .object
  | .fn _ => .fn

theorem Sample.value_sample (s : Sample) : s.value.sample = s := by cases s <;> rfl

theorem Input.sample_tag (v : Input) : v.sample.value.tag = v.tag := by
  cases v with
  | prim v =>
    cases v <;> simp only [sample] <;> first | rfl | split <;> rfl
  | obj | fn => rfl

theorem Input.sample_typeof (v : Input) : v.sample.value.typeof = v.typeof := by
  cases v with
  | prim v =>
    cases v <;> simp only [sample] <;> first | rfl | split <;> rfl
  | obj | fn => rfl

theorem Input.sample_truth (v : Input) : v.sample.value.truth = v.truth := by
  cases v with
  | prim v =>
    cases v with
    | str s => cases s <;> rfl
    | num n =>
      simp only [sample, truth]
      cases h : truthy (.num n) <;> rfl
    | big n =>
      by_cases h : n = 0 <;> simp [sample, Sample.value, truth, truthy, h]
    | bool b => cases b <;> rfl
    | sym | null | undef => rfl
  | obj | fn => rfl

theorem Input.sample_missing (v : Input) (t : NullTest) :
    v.sample.value.missing t = v.missing t := by
  cases v with
  | prim v =>
    cases v <;> cases t <;> simp only [sample] <;> first | rfl | split <;> rfl
  | obj | fn => rfl

theorem all_inputs {test : Input → Bool}
    (stable : ∀ v, test v.sample.value = test v) :
    (samples.all fun s => test s.value) = true ↔ ∀ v, test v = true := by
  rw [List.all_eq_true]
  exact ⟨fun h v => (stable v).symm.trans (h v.sample v.sample.mem), fun h s _ => h s.value⟩

inductive Domain where
  | primitive (ty : Ty)
  | object
  | unknown
  | union (l r : Domain)
  | inter (l r : Domain)
  deriving DecidableEq

def Domain.holds (v : Input) : Domain → Bool
  | .primitive ty => v.tag.any fun tag => (members ty).contains tag
  | .object => v.tag.isNone
  | .unknown => true
  | .union l r => holds v l || holds v r
  | .inter l r => holds v l && holds v r

def Domain.Accepts (v : Input) : Domain → Prop
  | .primitive ty => ∃ tag, v.tag = some tag ∧ Primitive.accepts ty tag
  | .object => v.tag = none
  | .unknown => True
  | .union l r => Accepts v l ∨ Accepts v r
  | .inter l r => Accepts v l ∧ Accepts v r

@[simp] theorem Domain.holds_iff (d : Domain) (v : Input) :
    d.holds v = true ↔ d.Accepts v := by
  induction d with
  | primitive ty => simp [holds, Accepts, Option.any_eq_true, members_spec]
  | object | unknown => simp [holds, Accepts]
  | union _ _ l r | inter _ _ l r => simp [holds, Accepts, l, r]

theorem Domain.stable (d : Domain) (v : Input) : d.holds v.sample.value = d.holds v := by
  induction d <;> simp_all [holds, Input.sample_tag]

def Domain.subset (d t : Domain) : Bool :=
  samples.all fun s => !(d.holds s.value) || t.holds s.value

theorem Domain.subset_iff (d t : Domain) :
    d.subset t = true ↔ ∀ v, d.Accepts v → t.Accepts v := by
  rw [subset, all_inputs (test := fun v => !(d.holds v) || t.holds v)
    (fun v => by rw [d.stable, t.stable])]
  simp only [← holds_iff]
  apply forall_congr'
  intro v
  cases d.holds v <;> simp

inductive Claim where
  | truth
  | typed (target : Domain)
  deriving DecidableEq

def Claim.holds (v : Input) : Claim → Bool
  | .truth => v.truth
  | .typed d => d.holds v

def Claim.Accepts (v : Input) : Claim → Prop
  | .truth => v.truth = true
  | .typed d => d.Accepts v

@[simp] theorem Claim.holds_iff (c : Claim) (v : Input) :
    c.holds v = true ↔ c.Accepts v := by cases c <;> simp [holds, Accepts]

theorem Claim.stable (c : Claim) (v : Input) : c.holds v.sample.value = c.holds v := by
  cases c with
  | truth => exact v.sample_truth
  | typed d => exact d.stable v

def evaluate (v : Input) : Primitive.Expr → Bool
  | .lit b => b
  | .test g => decide (v.typeof = g)
  | .missing t => v.missing t
  | .neg e => !(evaluate v e)
  | .both l r => evaluate v l && evaluate v r
  | .either l r => evaluate v l || evaluate v r

theorem primitive_eq (e : Primitive.Expr) (v : Value) : evaluate (.prim v) e = eval v.tag e := by
  induction e with
  | lit => rfl
  | test => rfl
  | missing t => cases v <;> cases t <;> rfl
  | neg _ ih => simp [evaluate, eval, ih]
  | both _ _ l r | either _ _ l r => simp [evaluate, eval, l, r]

theorem evaluate_stable (e : Primitive.Expr) (v : Input) : evaluate v.sample.value e = evaluate v e := by
  induction e <;> simp_all [evaluate, Input.sample_typeof, Input.sample_missing]

-- A raw input occurs only in a condition. Boolean short-circuiting
-- can therefore observe its truth value without converting the payload.
inductive Condition where
  | input
  | call
  | test (e : Primitive.Expr)
  | neg (e : Condition)
  | both (l r : Condition)
  | either (l r : Condition)
  deriving DecidableEq

def Condition.run (helper : Primitive.Expr) (v : Input) : Condition → Bool
  | .input => v.truth
  | .call => evaluate v helper
  | .test e => evaluate v e
  | .neg e => !(run helper v e)
  | .both l r => run helper v l && run helper v r
  | .either l r => run helper v l || run helper v r

theorem Condition.stable (c : Condition) (helper : Primitive.Expr) (v : Input) :
    c.run helper v.sample.value = c.run helper v := by
  induction c <;> simp_all [run, Input.sample_truth, evaluate_stable]

inductive ErrorKind where
  | error | typeError | rangeError | referenceError
  deriving DecidableEq, Repr

inductive Reason where
  | argument
  | text (units : List UInt16)
  | error (kind : ErrorKind) (message : List UInt16)
  deriving DecidableEq, Repr

inductive Exit where
  | returned
  | threw (reason : Reason)
  deriving DecidableEq, Repr

inductive Completion where
  | returned (value : Value)
  | thrown (value : Input)
  | error (kind : ErrorKind) (message : List UInt16)

def Exit.finish (v : Input) : Exit → Completion
  | .returned => .returned .undef
  | .threw .argument => .thrown v
  | .threw (.text us) => .thrown (.prim (.str us))
  | .threw (.error k msg) => .error k msg

theorem Exit.normal_iff (e : Exit) (v : Input) :
    e.finish v = .returned .undef ↔ e = .returned := by
  cases e with
  | returned => simp [finish]
  | threw r => cases r <;> simp [finish]

inductive Body where
  | exit (answer : Exit)
  | branch (test : Condition) (yes no : Body)
  deriving DecidableEq

def Body.run (helper : Primitive.Expr) (v : Input) : Body → Exit
  | .exit e => e
  | .branch c yes no => if c.run helper v then yes.run helper v else no.run helper v

theorem Body.stable (b : Body) (helper : Primitive.Expr) (v : Input) :
    b.run helper v.sample.value = b.run helper v := by
  induction b <;> simp_all [run, Condition.stable]

theorem Body.first_failure (c : Condition) (r : Reason) (more : Body) (helper : Primitive.Expr)
    (v : Input) (failed : c.run helper v = true) :
    (branch c (.exit (.threw r)) more).run helper v = .threw r := by
  simp [run, failed]

structure PredicateBody where
  name : List Nat
  input : List Nat
  body : Primitive.Expr
  deriving DecidableEq

structure AssertionBody where
  name : List Nat
  input : List Nat
  body : Body
  deriving DecidableEq

structure Script where
  helper : Option PredicateBody
  main : AssertionBody
  deriving DecidableEq

inductive Role where
  | helper | assertion
  deriving DecidableEq, Repr

def Script.expression (script : Script) : Primitive.Expr :=
  (script.helper.map PredicateBody.body).getD (.lit false)

def Script.outcome (script : Script) (v : Input) := script.main.body.run script.expression v

def Script.execute (script : Script) (role : Role) (v : Input) : Completion :=
  match role with
  | .helper => .returned (.bool (evaluate v script.expression))
  | .assertion => (script.outcome v).finish v

def Script.invoke (script : Script) (name : List Nat) (v : Input) : Option Completion :=
  if name = script.main.name then some (script.execute .assertion v) else none

structure Helper where
  code : PredicateBody
  domain : Domain
  target : Domain
  deriving DecidableEq

structure File where
  helper : Option Helper
  main : AssertionBody
  domain : Domain
  claim : Claim
  deriving DecidableEq

def File.script (f : File) : Script := ⟨f.helper.map Helper.code, f.main⟩
def File.name (f : File) := f.main.name
def File.guardName (f : File) := f.helper.map (fun g => g.code.name)
def File.roles (f : File) := if f.helper.isSome then [Role.helper, .assertion] else [.assertion]
def File.nameOf (f : File) : Role → List Nat
  | .helper => f.guardName.getD []
  | .assertion => f.name

def File.names (f : File) := f.roles.map f.nameOf
def File.count (f : File) := f.names.length

theorem File.names_eq (f : File) : f.names = f.guardName.toList ++ [f.name] := by
  cases f with
  | mk helper _ _ _ => cases helper <;> rfl

def File.domainOf (f : File) : Role → Domain
  | .helper => (f.helper.map Helper.domain).getD (.primitive .never)
  | .assertion => f.domain

def File.promise (f : File) : Role → Claim
  | .helper => .typed ((f.helper.map Helper.target).getD (.primitive .never))
  | .assertion => f.claim

def File.actual (f : File) : Role → Input → Bool
  | .helper, v => evaluate v f.script.expression
  | .assertion, v => f.script.outcome v == .returned

def File.expected (f : File) (r : Role) (v : Input) := (f.promise r).holds v

def File.Satisfies (f : File) (r : Role) (v : Input) : Prop :=
  match r with
  | .helper =>
    f.script.execute .helper v = .returned (.bool true) ↔ (f.promise .helper).Accepts v
  | .assertion => f.script.execute .assertion v = .returned .undef → f.claim.Accepts v

def File.Valid (f : File) (r : Role) : Prop :=
  ∀ v, (f.domainOf r).Accepts v → f.Satisfies r v

theorem File.guard_iff {f : File} {g : Helper} (present : f.helper = some g) :
    f.Valid .helper ↔ ∀ v, g.domain.Accepts v →
      (evaluate v g.code.body = true ↔ g.target.Accepts v) := by
  simp [Valid, domainOf, Satisfies, Script.execute, Script.expression, script, promise,
    Claim.Accepts, present]

theorem File.assertion_iff (f : File) :
    f.Valid .assertion ↔ ∀ v, f.domain.Accepts v →
      f.script.outcome v = .returned → f.claim.Accepts v := by
  simp [Valid, domainOf, Satisfies, Script.execute, Exit.normal_iff]

def File.issue (f : File) (r : Role) (v : Input) : Bool :=
  (f.domainOf r).holds v && match r with
  | .helper => f.actual r v != f.expected r v
  | .assertion => f.actual r v && !f.expected r v

theorem File.issue_iff (f : File) (r : Role) (v : Input) :
    f.issue r v = false ↔ ((f.domainOf r).Accepts v → f.Satisfies r v) := by
  cases r with
  | helper =>
    simp [issue, actual, expected, Satisfies, Script.execute, ← Domain.holds_iff, ← Claim.holds_iff]
  | assertion =>
    simp [issue, actual, expected, promise, Satisfies, Script.execute, Exit.normal_iff,
      ← Domain.holds_iff, ← Claim.holds_iff]

theorem File.stable (f : File) (r : Role) (v : Input) :
    f.issue r v.sample.value = f.issue r v := by
  cases r <;> simp only [issue, Domain.stable, expected, Claim.stable, actual,
    evaluate_stable, Script.outcome, Body.stable]

structure Observation where
  inGuard : Bool
  sample : Sample
  actual : Bool
  expected : Bool
  deriving DecidableEq, Repr

def File.observe (f : File) (r : Role) (s : Sample) : Observation :=
  ⟨r == .helper, s, f.actual r s.value, f.expected r s.value⟩

def File.verdict (f : File) (r : Role) : Option Observation :=
  (samples.find? fun s => f.issue r s.value).map (f.observe r)

def File.verdicts (f : File) := f.roles.map f.verdict

def File.verify (f : File) := f.roles.all (fun r => (f.verdict r).isNone)
def File.counterexample (f : File) := f.roles.findSome? f.verdict

theorem File.count_eq (f : File) : f.verdicts.length = f.count := by
  simp [verdicts, count, names]

theorem File.verdict_iff (f : File) (r : Role) :
    f.verdict r = none ↔ f.Valid r := by
  simp only [verdict, Option.map_eq_none_iff, List.find?_eq_none, Bool.not_eq_true, Valid, ← File.issue_iff]
  constructor
  · intro good v
    exact (f.stable r v).symm.trans (good v.sample v.sample.mem)
  · exact fun good s _ => good s.value

theorem File.verify_iff (f : File) :
    f.verify = true ↔ ∀ r ∈ f.roles, f.Valid r := by
  simp [verify, List.all_eq_true, verdict_iff]

variable {f : File} {r : Role} {i : Nat} {o : Observation}

theorem File.verdict_at {answer : Option Observation} :
    f.verdicts[i]? = some answer ↔ ∃ role, f.roles[i]? = some role ∧ f.verdict role = answer := by
  rw [verdicts, List.getElem?_map, Option.map_eq_some_iff]

theorem File.name_at (index : f.roles[i]? = some r) : f.names[i]? = some (f.nameOf r) := by
  simp [names, index]

theorem File.counterexample_at (hit : f.counterexample = some o) :
    ∃ index : Nat, f.verdicts[index]? = some (some o) := by
  obtain ⟨before, role, after, roles, hit, _⟩ := List.findSome?_eq_some_iff.mp hit
  obtain ⟨index, here⟩ := List.mem_iff_getElem?.mp
    (show role ∈ f.roles from by rw [roles]; simp)
  exact ⟨index, File.verdict_at.mpr ⟨role, here, hit⟩⟩

theorem File.issue_sound (hit : f.verdict r = some o) :
    o = f.observe r o.sample ∧ (f.domainOf r).Accepts o.sample.value ∧
    ¬ f.Satisfies r o.sample.value := by
  obtain ⟨s, found, equal⟩ := Option.map_eq_some_iff.mp hit
  subst o
  have fails := List.find?_some found
  have bad : ¬ ((f.domainOf r).Accepts s.value → f.Satisfies r s.value) := by
    rw [← issue_iff, fails]
    decide
  exact ⟨rfl, Classical.byContradiction fun h => bad (fun input => (h input).elim),
    fun h => bad (fun _ => h)⟩

theorem File.not_valid (hit : f.verdict r = some o) : ¬f.Valid r := by
  simp [← verdict_iff, hit]

theorem File.assertion_failure (hit : f.verdict .assertion = some o) :
    o.inGuard = false ∧ o.actual = true ∧ o.expected = false ∧
    f.script.execute .assertion o.sample.value = .returned .undef := by
  obtain ⟨s, found, equal⟩ := Option.map_eq_some_iff.mp hit
  subst o
  have fails := List.find?_some found
  simp [issue, actual, expected, promise] at fails
  simp [observe, actual, expected, promise, Script.execute, fails.2.1, fails.2.2, Exit.finish]

theorem File.guard_failure (hit : f.verdict .helper = some o) :
    o.inGuard = true ∧ o.actual ≠ o.expected ∧
    f.script.execute .helper o.sample.value = .returned (.bool o.actual) := by
  obtain ⟨s, found, equal⟩ := Option.map_eq_some_iff.mp hit
  subst o
  have fails := List.find?_some found
  simp [issue] at fails
  exact ⟨rfl, fails.2, rfl⟩

end ECMA.Assertions
