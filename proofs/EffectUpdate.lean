import EffectStep

/- A small regression for assignment order. When the second right-hand
   side throws, only the first assignment is present in the trace. -/
namespace ECMA.Effect.Update
open Primitive

def a : Ident := [97]
def b : Ident := [98]
def x : Ident := [120]

def body : Stmt :=
  .write a (.bin .add (.var a) (.lit (.big 1)))
  (.write b (.bin .div (.lit (.big 1)) (.var x)) (.ret (.var b)))

theorem zero (s : Store) : Exec [a,b] [(x, .big 0)] s body
    ⟨put s a (s a + 1), .error .rangeError, [(a, s a + 1)]⟩ := by
  apply execute_sound
  rfl'

theorem nonzero (s : Store) (n : Int) (hn : n ≠ 0) :
    Exec [a,b] [(x, .big n)] s body
      ⟨put (put s a (s a + 1)) b (Int.tdiv 1 n), .ok (.big (Int.tdiv 1 n)),
        [(a, s a + 1), (b, Int.tdiv 1 n)]⟩ := by
  apply execute_sound
  simp [body, execute, evaluate, Eval.expr, Eval.right, Eval.seq, environment, List.lookup,
    short, binary, bigOp, hn, a, b, x, put, record, stop]

theorem partial_commit (s : Store) {out : Finish} (ran : Exec [a,b] [(x, .big 0)] s body out) :
    out.result = .error .rangeError ∧ out.store a = s a + 1 ∧ out.store b = s b ∧
    out.writes = [(a, s a + 1)] ∧ out.store ≠ s := by
  rw [ran.unique (zero s)]
  refine ⟨rfl, by rfl', by rfl', rfl, ?_⟩
  intro unchanged
  have eq : s a + 1 = s a := congrFun unchanged a
  omega

end ECMA.Effect.Update
