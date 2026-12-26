import EcmaSource
import EcmaEvaluate

/- An erased assertion can leave a value outside the declared result type.
   A failed projection in the typed evaluator is not a JavaScript exception.
   Replay the untyped procedure and check its actual completion separately. -/
namespace ECMA
open Primitive Source.Scalar Coverage

namespace ReturnProjection

def fits : Kind → Value → Bool
  | .big, .big _ | .bool, .bool _ | .str, .str _ | .num, .num _ => true
  | .labels d, .str s => decide (s ∈ d.values)
  | .union d, x => decide (x.tag ∈ d.tags)
  | _, _ => false

theorem fits_value {k : Kind} {v : Datum} {x : Value}
    (ok : Inputs [k] [v]) (eq : value v = some x) : fits k x = true := by
  cases ok <;> simp [value] at eq <;> subst x <;> simp_all [fits]

def failed (k : Kind) : Completion → Bool
  | .ok x => !fits k x
  | .error .typeError | .error .rangeError => true
  | .error .referenceError => false

def replay (p : Program) (f : Proc) (args : List Datum) (k : Kind) : Bool :=
  match args.mapM value with
  | none => false
  | some vs =>
    match Eval.eval p p.length f vs with
    | some c => failed k c
    | none => false

end ReturnProjection

variable {p : Program} {f : Proc} {ds : List Decl} {text : List Nat}
  {i j : Nat} {args : List Datum} {ps : List Kind} {k : Kind}

def ReturnMismatch (p : Program) (text : List Nat) (ds : List Decl)
    (i j : Nat) (args : List Datum) : Prop :=
  ∃ ps k vs c, signatureOf text ds i = some (ps, k) ∧
    signatureOf text ds j = some (ps ++ [k], .bool) ∧ Inputs ps args ∧
    args.mapM value = some vs ∧ Applies p i vs c ∧ ReturnProjection.failed k c = true

theorem projection_mismatch
    (bad : Source.Scalar.Counterexample text ds i j args (.implementation .projection))
    (sig : signatureOf text ds i = some (ps, k))
    (found : p[i]? = some f) (named : findProc p f.file f.name = some f)
    (observed : ReturnProjection.replay p f args k = true) :
    ReturnMismatch p text ds i j args := by
  obtain ⟨⟨_, _, decl, post, inputs, _⟩, _⟩ := bad
  cases sig.symm.trans decl
  unfold ReturnProjection.replay at observed
  split at observed
  · contradiction
  next vs converted =>
    split at observed
    next c result =>
      exact ⟨ps, k, vs, c, sig, post, inputs, converted,
        ⟨f, found, named, Eval.red result⟩, observed⟩
    · contradiction

theorem ReturnMismatch.refutes (bad : ReturnMismatch p text ds i j args)
    (member : Task.pair i j ∈ Source.tasks ds) : ¬ TypedProgram p text ds := by
  intro correct
  obtain ⟨_, _, _, _, body, _, valid, converted, actual, bad⟩ := bad
  obtain ⟨_, _, same, _, _, law⟩ := correct.laws _ member
  cases body.symm.trans same
  obtain ⟨_, allowed, _, _, conv, val, run, _⟩ := law _ valid
  cases converted.symm.trans conv
  rw [actual.unique run, ReturnProjection.failed, ReturnProjection.fits_value allowed val] at bad
  contradiction

end ECMA
