import EcmaArrayIndexed
import EcmaArrayTyped
import EcmaIntrinsicLaws
import AsyncCode

/- Indexed map callbacks are closed over an optional bigint parameter.
   The implementation gets its input from the callback item. The
   postcondition gets it from an actual indexed read of the original
   array. BigInt(i) takes the callback's binary64 index at runtime.
   All referenced arrays are dense, ordinary, stable, and use unchanged
   built-in methods, species and the intrinsic BigInt constructor. -/
namespace ECMA.Arrays.Indexed
open Primitive Methods
open AsyncFunctions (Comparison)

inductive Formula where
  | input
  | position
  | capture
  | literal (n : Int)
  | neg (a : Formula)
  | add (a b : Formula)
  | sub (a b : Formula)
  | mul (a b : Formula)
  | branch (op : Comparison) (a b yes no : Formula)
  deriving DecidableEq

def Formula.value (c : Int) (i : Nat) (x : Int) : Formula → Int
  | .input => x
  | .position => i
  | .capture => c
  | .literal n => n
  | .neg a => -a.value c i x
  | .add a b => a.value c i x + b.value c i x
  | .sub a b => a.value c i x - b.value c i x
  | .mul a b => a.value c i x * b.value c i x
  | .branch op a b t e =>
    if op.eval (a.value c i x) (b.value c i x) then t.value c i x else e.value c i x

def Formula.typed (c : Int) (i : JSNumber) (x : Term Int) : Formula → Term Int
  | .input => x
  | .position => Term.toBig (Term.ret i)
  | .capture => Term.ret c
  | .literal n => Term.ret n
  | .neg a => Term.unary (a.typed c i x) Neg.neg
  | .add a b => Term.binary (a.typed c i x) (b.typed c i x) (· + ·)
  | .sub a b => Term.binary (a.typed c i x) (b.typed c i x) (· - ·)
  | .mul a b => Term.binary (a.typed c i x) (b.typed c i x) (· * ·)
  | .branch op a b t e =>
    Term.branch (Term.binary (a.typed c i x) (b.typed c i x) (fun l r => op.eval l r))
      (t.typed c i x) (e.typed c i x)

def Formula.code (c : Int) (i : JSNumber) (x : Value) : Formula → Expr
  | .input => .lit x
  | .position => .prim .bigInt [.lit (.num i)]
  | .capture => .lit (.big c)
  | .literal n => .lit (.big n)
  | .neg a => .una .neg (a.code c i x)
  | .add a b => .bin .add (a.code c i x) (b.code c i x)
  | .sub a b => .bin .sub (a.code c i x) (b.code c i x)
  | .mul a b => .bin .mul (a.code c i x) (b.code c i x)
  | .branch op a b t e =>
    .cond (.bin op.op (a.code c i x) (b.code c i x)) (t.code c i x) (e.code c i x)

def runCode := Effect.evaluate [] [] (fun _ => 0)

variable {i : Nat} {key : JSNumber} {x : Int} {term : Term Int}

theorem Formula.typed_value (f : Formula) (c : Int)
    (exactIndex : key.toBig? = some (Int.ofNat i))
    (read : term.execute = .ok x) :
    (f.typed c key term).execute = .ok (f.value c i x) := by
  induction f with
  | input => exact read
  | position =>
    rw [typed, Term.execute_toBig, Term.execute_ret]
    simp only [Except.bind, exactIndex]
    rfl
  | capture | literal => rfl
  | neg a ih =>
    rw [typed, Term.execute_unary, ih]
    rfl
  | add a b l r | sub a b l r | mul a b l r =>
    rw [typed, Term.execute_binary, l, r]
    rfl
  | branch op a b t e l r yes no =>
    rw [typed, Term.execute_branch, Term.execute_binary, l, r]
    simp only [Except.bind, Except.map, yes, no, value]
    cases op.eval (a.value c i x) (b.value c i x) <;> rfl

theorem Formula.runtime (f : Formula) (c x : Int)
    (exactIndex : key.toBig? = some (Int.ofNat i)) :
    runCode (f.code c key (.big x)) = some (.ok (.big (f.value c i x))) := by
  unfold runCode Effect.evaluate
  induction f with
  | input | capture | literal => rfl
  | position =>
    exact (convert_big_iff key i).mpr ((JSNumber.toBig_spec ..).mp exactIndex)
  | neg a ih => simp only [code, Eval.expr, ih]; rfl
  | add a b l r | sub a b l r | mul a b l r =>
    simp only [code, Eval.expr, l, r]; rfl
  | branch op a b t e l r yes no =>
    simp only [code, Eval.expr, l, r, yes, no, value]
    have compare : ∀ op : Comparison,
        Eval.right op.op (.big (a.value c i x)) (some (.ok (.big (b.value c i x)))) =
        some (.ok (.bool (op.eval (a.value c i x) (b.value c i x)))) := by
      intro kind
      cases kind <;> rfl
    simp only [Eval.seq, compare]
    cases op.eval (a.value c i x) (b.value c i x) <;> rfl

theorem Formula.evaluates (f : Formula) (c x : Int)
    (exactIndex : key.toBig? = some (Int.ofNat i)) :
    Effect.Evaluates [] [] (fun _ => 0) (f.code c key (.big x)) (.ok (.big (f.value c i x))) :=
  Effect.evaluate_sound (f.runtime c x exactIndex)

variable {xs : List Int}

theorem indexed_read (index : key.index? = some i) (valid : xs.length < NativeArray.limit) (present : xs[i]? = some x) :
    run (xs.map Value.big) (.index key) = .big x ∧
    Reads (xs.map Value.big) (.index key) (.big x) ∧
    (Term.byNumber (Term.ret xs) (Term.ret key)).execute = .ok x := by
  have selected : run (xs.map Value.big) (.index key) = .big x := by
    rw [run, property_map _ _ valid, index]
    simp [present]
  refine ⟨selected, (reads_iff (by simpa using valid : (xs.map Value.big).length <
    NativeArray.limit) ..).mpr selected, ?_⟩
  rw [Term.execute_byNumber, Term.execute_ret, Term.execute_ret]
  simp only [Except.bind, index, Option.bind_some, present]
  rfl

-- Preserve evaluator failure, abrupt completion, and wrong primitive
-- result as distinct outcomes. None is never treated as a return value.
inductive Failure where
  | unsupported
  | abrupt (e : Error)
  | wrongType

def asBigInt : Eval.Answer → Reply Unit Failure Int
  | some (.ok (.big x)) => ⟨(), .ok x⟩
  | some (.ok _) => ⟨(), .error .wrongType⟩
  | some (.error e) => ⟨(), .error (.abrupt e)⟩
  | none => ⟨(), .error .unsupported⟩

def asTest : Eval.Answer → Reply Unit Failure Value
  | some (.ok x) => ⟨(), .ok x⟩
  | some (.error e) => ⟨(), .error (.abrupt e)⟩
  | none => ⟨(), .error .unsupported⟩

def Formula.transform (f : Formula) (c : Int) : Callback Unit Failure Int Int :=
  fun _ arg => asBigInt (runCode (f.code c arg.index (.big arg.item)))

def Formula.transformTerm (f : Formula) (c : Int) (arg : Argument Int) :=
  f.typed c arg.index (Term.ret arg.item)

theorem Formula.maps (f : Formula) (c : Int) (valid : xs.length < NativeArray.limit) :
    Methods.map (f.transform c) () xs =
      ⟨⟨(), .ok (xs.mapIdx fun j y => f.value c j y)⟩, List.range' 0 xs.length⟩ := by
  apply map_total
  intro j y found
  exact congrArg asBigInt (f.runtime c y (exact_index valid found).2.2)

theorem Formula.maps_typed (f : Formula) (c : Int) (valid : xs.length < NativeArray.limit) :
    (Term.mapIndexed (fun y j => f.transformTerm c (call xs j y)) xs).execute =
      .ok (xs.mapIdx fun j y => f.value c j y) := by
  apply map_typed_total (f.transformTerm c)
  exact fun _ _ found => f.typed_value c (exact_index valid found).2.2 (Term.execute_ret _)

def Formula.postCode (f : Formula) (c : Int) (xs : List Int) (arg : Argument Int) : Expr :=
  .bin .eq (.lit (.big arg.item))
    (f.code c arg.index (run (xs.map Value.big) (.index arg.index)))

def Formula.compare (f : Formula) (c : Int) (xs : List Int) : Predicate Unit Failure Int :=
  fun _ arg => asTest (runCode (f.postCode c xs arg))

def Formula.compareTerm (f : Formula) (c : Int) (xs : List Int) (arg : Argument Int) :=
  Term.binary (Term.ret arg.item)
    (f.typed c arg.index (Term.byNumber (Term.ret xs) (Term.ret arg.index))) (· == ·)

theorem Formula.compare_code (f : Formula) (c : Int) (arg : Argument Int)
    (present : xs[i]? = some x) (valid : xs.length < NativeArray.limit)
    (index : arg.index.index? = some i) (converted : arg.index.toBig? = some (Int.ofNat i)) :
    runCode (f.postCode c xs arg) = some (.ok (.bool (arg.item == f.value c i x))) := by
  have correct := f.runtime c x converted
  rw [postCode, (indexed_read index valid present).1]
  unfold runCode Effect.evaluate at correct ⊢
  simp only [Eval.expr, correct]
  rfl

theorem Formula.compare_typed (f : Formula) (c : Int) (arg : Argument Int)
    (present : xs[i]? = some x) (valid : xs.length < NativeArray.limit)
    (index : arg.index.index? = some i) (converted : arg.index.toBig? = some (Int.ofNat i)) :
    (f.compareTerm c xs arg).execute = .ok (arg.item == f.value c i x) := by
  rw [compareTerm, Term.execute_binary, Term.execute_ret,
    f.typed_value c converted (indexed_read index valid present).2.2]
  rfl

end ECMA.Arrays.Indexed
