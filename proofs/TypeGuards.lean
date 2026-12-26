import Assertions

/- Closed unary type predicates over the assertion model. Objects are
   opaque and may be callable. The unmodified Number.isNaN, Number.isFinite
   and Object.is intrinsics are pure. No coercion hooks, browser HTMLDDA
   exotic objects, object members or host effects are in this fragment. -/
namespace ECMA.TypeGuards
open ECMA.Assertions (Input Domain)
open Primitive (Value)

-- Refine only those assertion classes which the additional observations
-- can split. Both infinities have the same observations here.
inductive Sample where
  | basic (s : Assertions.Sample)
  | nan
  | negZero
  | infinity
  deriving DecidableEq, Repr

def Sample.label : Sample → String
  | .basic s => s.label
  | .nan => "nan"
  | .negZero => "negZero"
  | .infinity => "infinity"

def Sample.value : Sample → Input
  | .basic s => s.value
  | .nan => .prim (.num .nan)
  | .negZero => .prim (.num .negZero)
  | .infinity => .prim (.num (.ord (Int.ofNat Rounding.infinity)))

def samples := Assertions.samples.map Sample.basic ++ [.nan, .negZero, .infinity]

theorem Sample.mem (s : Sample) : s ∈ samples := by
  cases s with
  | basic s => exact List.mem_append_left _ (List.mem_map_of_mem s.mem)
  | nan | negZero | infinity => decide

def classify : Input → Sample
  | .prim (.num .nan) => .nan
  | .prim (.num .negZero) => .negZero
  | .prim (.num (.ord n)) =>
    if n = 0 then .basic .zeroNumber
    else if n.natAbs < Rounding.infinity then .basic .number else .infinity
  | other => .basic other.sample

def Representable : Input → Prop
  | .prim (.num n) => n.Valid
  | _ => True

theorem Sample.representable (s : Sample) : Representable s.value := by
  cases s with
  | basic s => cases s <;> simp [Representable,value,Assertions.Sample.value,Rounding.infinity]
  | nan | negZero | infinity => simp [Representable,value]

theorem Sample.classify_value (s : Sample) : classify s.value = s := by
  cases s with
  | basic s => cases s <;> rfl
  | nan | negZero | infinity => rfl

theorem sample_projection (v : Input) : (classify v).value.sample = v.sample := by
  cases v with
  | obj | fn => rfl
  | prim v =>
    cases v with
    | num n =>
      cases n with
      | nan | negZero => rfl
      | ord rank =>
        by_cases zero : rank = 0
        · subst rank; rfl
        by_cases finite : rank.natAbs < Rounding.infinity
        · rw [show classify (.prim (.num (.ord rank))) = .basic .number by
            simp [classify,zero,finite]]
          change Assertions.Sample.number = _
          simp [Assertions.Input.sample,truthy,zero]
        · rw [show classify (.prim (.num (.ord rank))) = .infinity by
            simp [classify,zero,finite]]
          change Assertions.Sample.number = _
          simp [Assertions.Input.sample,truthy,zero]
    | str | big | bool => exact Assertions.Sample.value_sample _
    | sym | null | undef => rfl

theorem lift_stable {test : Input → Bool}
    (stable : ∀ v, test v.sample.value = test v) (v : Input) :
    test (classify v).value = test v := by
  rw [← stable (classify v).value, sample_projection, stable]

theorem all_inputs {test : Input → Bool}
    (stable : ∀ v, test (classify v).value = test v) :
    (samples.all fun s => test s.value) = true ↔ ∀ v, test v = true := by
  rw [List.all_eq_true]
  exact ⟨fun h v => (stable v).symm.trans (h _ (classify v).mem),fun h s _ => h s.value⟩

-- All five Boolean observations use binary64 operations directly.
-- Invalid ranks are harmless for universal quantification. Every actual
-- counterexample below is representable.
structure Numeric where
  nan : Bool
  finite : Bool
  zero : Bool
  positiveZero : Bool
  negativeZero : Bool
  deriving DecidableEq

def numeric : Input → Numeric
  | .prim (.num n) =>
    ⟨n.isNaN,n.isFinite,n.eq (.ord 0),n.same (.ord 0),n.same .negZero⟩
  | _ => ⟨false,false,false,false,false⟩

theorem numeric_stable (v : Input) : numeric (classify v).value = numeric v := by
  cases v with
  | obj | fn => rfl
  | prim v =>
    cases v with
    | num n =>
      cases n with
      | nan | negZero => rfl
      | ord rank =>
        by_cases zero : rank = 0
        · subst rank; rfl
        by_cases finite : rank.natAbs < Rounding.infinity
        · rw [show classify (.prim (.num (.ord rank))) = .basic .number by
            simp [classify,zero,finite]]
          change Numeric.mk false true false false false = _
          simp [numeric,zero,finite]
        · rw [show classify (.prim (.num (.ord rank))) = .infinity by
            simp [classify,zero,finite]]
          change Numeric.mk false false false false false = _
          simp [numeric,zero,finite]
    | str s => cases s <;> rfl
    | bool b => cases b <;> rfl
    | big n =>
      by_cases zero : n = 0 <;>
        simp [classify,Assertions.Input.sample,Sample.value,Assertions.Sample.value,numeric,zero]
    | sym | null | undef => rfl

inductive Literal where
  | emptyText | zeroNumber | zeroBig | flag (b : Bool)
  deriving DecidableEq, Repr

def Literal.value : Literal → Value
  | .emptyText => .str []
  | .zeroNumber => .num (.ord 0)
  | .zeroBig => .big 0
  | .flag b => .bool b

def Literal.isEqual (v : Input) : Literal → Bool
  | .emptyText => v.tag == some .str && !v.truth
  | .zeroNumber => (numeric v).zero
  | .zeroBig => v.tag == some .big && !v.truth
  | .flag b => v.tag == some .bool && v.truth == b

theorem Literal.strict_eq (k : Literal) (v : Value) :
    k.isEqual (.prim v) = strict v k.value := by
  apply Bool.eq_iff_iff.mpr
  cases k <;> cases v <;>
    simp [isEqual,Assertions.Input.tag,Assertions.Input.truth,truthy,numeric,value,strict]

theorem Literal.isEqual_iff (k : Literal) (v : Input) :
    k.isEqual v = true ↔ ∃ x, v = .prim x ∧ strict x k.value = true := by
  cases v with
  | prim x => simp [strict_eq]
  | obj | fn => cases k <;> simp [isEqual,Assertions.Input.tag,numeric]

theorem Literal.stable (k : Literal) (v : Input) :
    k.isEqual (classify v).value = k.isEqual v := by
  have tag : (classify v).value.tag = v.tag := by
    rw [← Assertions.Input.sample_tag (classify v).value, sample_projection,
      Assertions.Input.sample_tag]
  have truth := lift_stable Assertions.Input.sample_truth v
  cases k <;> simp [isEqual,tag,truth,numeric_stable]

-- {} includes all non-nullish primitives as well as all objects.
-- The object keyword includes callable objects but excludes null.
inductive Ty where
  | base (d : Domain)
  | present
  | literal (k : Literal)
  | union (a b : Ty)
  | inter (a b : Ty)
  deriving DecidableEq

def Ty.holds (v : Input) : Ty → Bool
  | .base d => d.holds v
  | .present => !v.missing .either
  | .literal k => k.isEqual v
  | .union a b => a.holds v || b.holds v
  | .inter a b => a.holds v && b.holds v

def Ty.Accepts (v : Input) : Ty → Prop
  | .base d => d.Accepts v
  | .present => v ≠ .prim .null ∧ v ≠ .prim .undef
  | .literal k => ∃ x, v = .prim x ∧ strict x k.value = true
  | .union a b => a.Accepts v ∨ b.Accepts v
  | .inter a b => a.Accepts v ∧ b.Accepts v

theorem Ty.holds_iff (t : Ty) (v : Input) : t.holds v = true ↔ t.Accepts v := by
  induction t with
  | base d => exact d.holds_iff v
  | literal k => exact k.isEqual_iff v
  | present =>
    cases v with
    | prim v => cases v <;> simp [holds,Accepts,Assertions.Input.missing,Primitive.Value.nullish]
    | obj | fn => simp [holds,Accepts,Assertions.Input.missing]
  | union _ _ a b | inter _ _ a b => simp [holds,Accepts,a,b]

theorem Ty.stable (t : Ty) (v : Input) : t.holds (classify v).value = t.holds v := by
  induction t with
  | base d => exact lift_stable (test := fun u => d.holds u) d.stable v
  | literal k => exact k.stable v
  | present =>
    exact congrArg Bool.not (lift_stable (test := fun u => u.missing .either)
      (fun u => u.sample_missing .either) v)
  | union _ _ a b | inter _ _ a b => simp [holds,a,b]

def Ty.subset (d t : Ty) : Bool :=
  samples.all fun s => !(d.holds s.value) || t.holds s.value

theorem Ty.subset_iff (d t : Ty) :
    d.subset t = true ↔ ∀ v, d.Accepts v → t.Accepts v := by
  rw [subset,all_inputs (test := fun v => !d.holds v || t.holds v)
    (fun v => by rw [d.stable,t.stable])]
  simp only [← holds_iff]
  apply forall_congr'
  intro v
  cases d.holds v <;> simp

inductive Probe where
  | literal (k : Literal)
  | self | nan | finite | positiveZero | negativeZero
  deriving DecidableEq, Repr

def Probe.test (v : Input) : Probe → Bool
  | .literal k => k.isEqual v
  | .self => !(numeric v).nan
  | .nan => (numeric v).nan
  | .finite => (numeric v).finite
  | .positiveZero => (numeric v).positiveZero
  | .negativeZero => (numeric v).negativeZero

theorem Probe.self_strict (x : Value) : Probe.self.test (.prim x) = strict x x := by
  cases x with
  | num n => cases n <;> simp [test,numeric,strict]
  | str | big | bool | sym | null | undef => simp [test,numeric,strict]

theorem Probe.stable (p : Probe) (v : Input) : p.test (classify v).value = p.test v := by
  cases p <;> simp [test,numeric_stable,Literal.stable]

-- Logical operators return one of their operands. Preserve those values
-- until a surrounding condition or ! explicitly calls ToBoolean.
def boolean (b : Bool) : Input := .prim (.bool b)

@[simp] theorem boolean_truth (b : Bool) : (boolean b).truth = b := rfl

inductive Expr where
  | input
  | primitive (e : Primitive.Expr)
  | probe (p : Probe)
  | neg (e : Expr)
  | both (a b : Expr)
  | either (a b : Expr)
  deriving DecidableEq

def Expr.eval (v : Input) : Expr → Input
  | .input => v
  | .primitive e => boolean (Assertions.evaluate v e)
  | .probe p => boolean (p.test v)
  | .neg e => boolean (!(e.eval v).truth)
  | .both a b => if (a.eval v).truth then b.eval v else a.eval v
  | .either a b => if (a.eval v).truth then a.eval v else b.eval v

def Expr.run (v : Input) : Expr → Bool
  | .input => v.truth
  | .primitive e => Assertions.evaluate v e
  | .probe p => p.test v
  | .neg e => !(e.run v)
  | .both a b => a.run v && b.run v
  | .either a b => a.run v || b.run v

def Expr.booleanResult : Expr → Bool
  | .input => false
  | .both a b | .either a b => a.booleanResult && b.booleanResult
  | _ => true

theorem Expr.eval_truth (e : Expr) (v : Input) : (e.eval v).truth = e.run v := by
  induction e with
  | input | primitive | probe => rfl
  | neg _ ih => simp [eval,run,ih]
  | both l _ a b | either l _ a b =>
    cases h : l.run v <;> simp [eval,run,a,b,h]

theorem Expr.returns (e : Expr) (ok : e.booleanResult = true) (v : Input) :
    e.eval v = boolean (e.run v) := by
  induction e with
  | input => contradiction
  | primitive | probe => rfl
  | neg e _ => simp [eval,run,e.eval_truth]
  | both l _ a b | either l _ a b =>
    obtain ⟨left,right⟩ := (Bool.and_eq_true ..).mp ok
    cases h : l.run v <;> simp [eval,run,a left,b right,h]

theorem Expr.stable (e : Expr) (v : Input) : e.run (classify v).value = e.run v := by
  induction e with
  | input => exact lift_stable Assertions.Input.sample_truth v
  | primitive e =>
    exact lift_stable (test := fun u => Assertions.evaluate u e)
      (Assertions.evaluate_stable e) v
  | probe p => exact p.stable v
  | neg _ ih => simp [run,ih]
  | both _ _ a b | either _ _ a b => simp [run,a,b]

inductive Body where
  | output (e : Expr)
  | branch (c : Expr) (yes no : Body)
  deriving DecidableEq

def Body.eval (v : Input) : Body → Input
  | .output e => e.eval v
  | .branch c yes no => if (c.eval v).truth then yes.eval v else no.eval v

def Body.run (v : Input) : Body → Bool
  | .output e => e.run v
  | .branch c yes no => if c.run v then yes.run v else no.run v

def Body.booleanResult : Body → Bool
  | .output e => e.booleanResult
  | .branch _ yes no => yes.booleanResult && no.booleanResult

theorem Body.returns (b : Body) (ok : b.booleanResult = true) (v : Input) :
    b.eval v = boolean (b.run v) := by
  induction b with
  | output e => exact e.returns ok v
  | branch c _ _ yes no =>
    obtain ⟨left,right⟩ := (Bool.and_eq_true ..).mp ok
    cases h : c.run v <;> simp [eval,run,c.eval_truth,yes left,no right,h]

theorem Body.stable (b : Body) (v : Input) : b.run (classify v).value = b.run v := by
  induction b <;> simp_all [run,Expr.stable]

structure Function where
  name : List Nat
  input : List Nat
  argument : Ty
  target : Ty
  body : Body
  safe : body.booleanResult = true
  narrow : target.subset argument = true
  deriving DecidableEq

def Function.execute (f : Function) (v : Input) := f.body.eval v

theorem Function.returns (f : Function) (v : Input) :
    f.execute v = boolean (f.body.run v) := f.body.returns f.safe v

theorem Function.target_subset (f : Function) (v : Input) :
    f.target.Accepts v → f.argument.Accepts v := (Ty.subset_iff ..).mp f.narrow v

def Function.Satisfies (f : Function) (v : Input) :=
  (f.execute v = boolean true ↔ f.target.Accepts v) ∧
  (f.execute v = boolean false ↔ ¬f.target.Accepts v)

def Function.Valid (f : Function) := ∀ v, f.argument.Accepts v → f.Satisfies v

def Function.HasInput (f : Function) := ∃ v, f.argument.Accepts v
def Function.hasInput (f : Function) := samples.any fun s => f.argument.holds s.value

theorem Function.hasInput_iff (f : Function) : f.hasInput = true ↔ f.HasInput := by
  rw [hasInput,List.any_eq_true]
  constructor
  · rintro ⟨s,_,accepted⟩
    exact ⟨s.value,(Ty.holds_iff ..).mp accepted⟩
  · rintro ⟨v,accepted⟩
    exact ⟨classify v,(classify v).mem,(f.argument.stable v).trans ((Ty.holds_iff ..).mpr accepted)⟩

theorem Function.empty_valid {f : Function} (empty : ¬f.HasInput) : f.Valid :=
  fun v typed => False.elim (empty ⟨v,typed⟩)

theorem Function.Valid.branch {f : Function} (ok : f.Valid) {v : Input}
    (typed : f.argument.Accepts v) (b : Bool) :
    f.execute v = boolean b ↔ if b then f.target.Accepts v else ¬f.target.Accepts v := by
  cases b
  · exact (ok v typed).2
  · exact (ok v typed).1

def Function.issue (f : Function) (v : Input) :=
  f.argument.holds v && (f.body.run v != f.target.holds v)

theorem Function.issue_iff (f : Function) (v : Input) :
    f.issue v = false ↔ (f.argument.Accepts v → f.Satisfies v) := by
  simp only [issue,Satisfies,returns,← Ty.holds_iff]
  cases f.argument.holds v <;> cases f.body.run v <;> cases f.target.holds v <;> simp [boolean]

theorem Function.stable (f : Function) (v : Input) :
    f.issue (classify v).value = f.issue v := by
  simp [issue,Ty.stable,Body.stable]

structure Witness where
  sample : Sample
  actual : Bool
  expected : Bool
  deriving DecidableEq, Repr

def Witness.value (w : Witness) := w.sample.value

def Function.observe (f : Function) (s : Sample) : Witness :=
  ⟨s,f.body.run s.value,f.target.holds s.value⟩

def Function.verdict (f : Function) :=
  (samples.find? fun s => f.issue s.value).map f.observe

theorem Function.verdict_iff (f : Function) : f.verdict = none ↔ f.Valid := by
  simp only [verdict,Option.map_eq_none_iff,List.find?_eq_none,Bool.not_eq_true,
    Valid,← issue_iff]
  exact ⟨fun good v => (f.stable v).symm.trans (good _ (classify v).mem),
    fun valid s _ => valid s.value⟩

def Function.Reproduces (f : Function) (w : Witness) :=
  f.argument.Accepts w.value ∧ f.execute w.value = boolean w.actual ∧
  (w.expected = true ↔ f.target.Accepts w.value) ∧ w.actual ≠ w.expected

theorem Function.reproduces {f : Function} {w : Witness} (hit : f.verdict = some w) :
    f.Reproduces w := by
  obtain ⟨s,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have bad := List.find?_some found
  simp [issue] at bad
  exact ⟨(Ty.holds_iff ..).mp bad.1,f.returns s.value,f.target.holds_iff s.value,bad.2⟩

theorem Function.Reproduces.refutes {f : Function} {w : Witness}
    (bad : f.Reproduces w) : ¬f.Valid := by
  intro ok
  obtain ⟨typed,observed,expected,ne⟩ := bad
  have result := (ok.branch typed w.actual).mp observed
  cases a : w.actual <;> cases b : w.expected <;> simp [a,b] at result expected ne
  · exact result expected
  · exact expected result

structure File where
  functions : List Function
  deriving DecidableEq

def File.names (f : File) := f.functions.map Function.name
def File.count (f : File) := f.functions.length
def File.verdicts (f : File) := f.functions.map Function.verdict
def File.verify (f : File) := f.verdicts.all Option.isNone
def File.Valid (f : File) := ∀ fn ∈ f.functions, fn.Valid

theorem File.count_eq (f : File) : f.verdicts.length = f.count ∧ f.names.length = f.count := by
  simp [verdicts,count,names]

theorem File.name_at {f : File} {i : Nat} {fn : Function} (pos : f.functions[i]? = some fn) :
    f.names[i]? = some fn.name := by simp [names,pos]

theorem File.verdict_at {f : File} {i : Nat} {ans : Option Witness} :
    f.verdicts[i]? = some ans ↔ ∃ fn, f.functions[i]? = some fn ∧ fn.verdict = ans := by
  rw [verdicts,List.getElem?_map,Option.map_eq_some_iff]

theorem File.verify_iff (f : File) : f.verify = true ↔ f.Valid := by
  simp [verify,verdicts,List.all_eq_true,Function.verdict_iff,Valid]

end ECMA.TypeGuards
