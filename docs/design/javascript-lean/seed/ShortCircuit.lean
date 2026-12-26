/- A Lean projection of JSCert's short-circuit rules and JSRef dispatch.
   Source revision 891828c11308350836cdb8e832e4d00ed3019d9c:
   coq/JsPrettyRules.v 743-747,1455-1477, JsInterpreter.v 1887-1900.
   See LICENSE-JSCert for the original copyright and redistribution terms.
   Get abstracts expression evaluation and GetValue, including its context.
   ToBoolean is total and does not change state. No parser or ES5 heap is assumed. -/
namespace ShortCircuit

inductive Op where | andOp | orOp

inductive Lazy : Op → Bool → Prop where
  | andOp : Lazy .andOp false
  | orOp : Lazy .orOp true

def stop : Op → Bool
  | .andOp => false
  | .orOp => true

inductive Out (S V E : Type) where
  | ret (state : S) (value : V)
  | thrown (state : S) (error : E)

inductive Stage (S X V E : Type) where
  | start (op : Op) (l r : X)
  | first (b : Bool) (left : Out S V E) (r : X)
  | test (b : Bool) (left : V) (truth : Bool) (r : X)
  | finish (right : Out S V E)

variable {S X V E : Type}

-- The five successful rules correspond in order to JsPrettyRules.v.
-- The last two specialize its general rule for abrupt completion.
inductive Red (get : S → X → Out S V E → Prop) (truth : V → Bool) :
    S → Stage S X V E → Out S V E → Prop where
  | start : Lazy op b → get s l y → Red get truth s (.first b y r) o →
      Red get truth s (.start op l r) o
  | convert : truth v = t → Red get truth s (.test b v t r) o →
      Red get truth s₀ (.first b (.ret s v) r) o
  | first : t = b → Red get truth s (.test b v t r) (.ret s v)
  | second : t ≠ b → get s r z → Red get truth s (.finish z) o →
      Red get truth s (.test b v t r) o
  | finish : Red get truth s₀ (.finish (.ret s v)) (.ret s v)
  | leftThrow : Red get truth s₀ (.first b (.thrown s e) r) (.thrown s e)
  | rightThrow : Red get truth s₀ (.finish (.thrown s e)) (.thrown s e)

-- JSRef-style interpreter. None means that an operand did not yield a
-- completion in this attempt. A language exception is a successful result.
def run (read : S → X → Option (Out S V E)) (truth : V → Bool)
    (s : S) (op : Op) (l r : X) : Option (Out S V E) :=
  match read s l with
  | none => none
  | some (.thrown u e) => some (.thrown u e)
  | some (.ret u v) => if truth v = stop op then some (.ret u v) else read u r

variable {get : S → X → Out S V E → Prop} {truth : V → Bool}
  {s u : S} {l r : X} {o z : Out S V E} {t b : Bool} {v : V} {op : Op}

theorem finish_iff : Red get truth s (.finish z) o ↔ z = o := by
  constructor
  · intro h; cases h <;> rfl
  · rintro rfl; cases z <;> constructor

theorem test_iff : Red get truth s (.test b v t r) o ↔
    if t = b then Out.ret s v = o else get s r o := by
  constructor
  · intro h
    cases h with
    | first eq => simp [eq]
    | second ne hit done => rw [ite_eq_right ne, ← finish_iff.mp done]; exact hit
  · split
    next eq => rintro rfl; exact .first eq
    next ne => intro hit; exact .second ne hit (finish_iff.mpr rfl)

theorem first_iff : Red get truth s (.first b (.ret u v) r) o ↔
    Red get truth u (.test b v (truth v) r) o := by
  constructor
  · intro h; cases h with | convert eq next => subst_vars; exact next
  · exact .convert rfl

theorem throw_iff {e : E} : Red get truth s (.first b (.thrown u e) r) o ↔
    Out.thrown u e = o := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .leftThrow

theorem start_iff : Red get truth s (.start op l r) o ↔
    ∃ y, get s l y ∧ Red get truth s (.first (stop op) y r) o := by
  constructor
  · intro h; cases h with
    | start policy hit next => cases policy <;> exact ⟨_, hit, next⟩
  · rintro ⟨y, hit, next⟩
    exact .start (by cases op <;> constructor : Lazy op (stop op)) hit next

-- This hypothesis is supplied by the proof for the operand evaluator.
theorem run_iff {read : S → X → Option (Out S V E)}
    (operand : ∀ s x y, get s x y ↔ read s x = some y) :
    Red get truth s (.start op l r) o ↔ run read truth s op l r = some o := by
  have after (y : Out S V E) (left : read s l = some y) :
      Red get truth s (.first (stop op) y r) o ↔
        run read truth s op l r = some o := by
    rw [run, left]
    cases y with
    | thrown => simp only [throw_iff, Option.some.injEq]
    | ret u v =>
      rw [first_iff, test_iff]
      by_cases h : truth v = stop op
      · simp only [h, ↓reduceIte, Option.some.injEq]
      · simp only [h, ↓reduceIte]; exact operand _ _ _
  constructor
  · intro red
    obtain ⟨y, hit, next⟩ := start_iff.mp red
    exact (after y ((operand _ _ _).mp hit)).mp next
  · intro done
    cases left : read s l with
    | none => simp only [run, left, reduceCtorEq] at done
    | some y =>
      exact start_iff.mpr ⟨y, (operand _ _ _).mpr left, (after y left).mpr done⟩

end ShortCircuit
