import EcmaPureTextContract

namespace ECMA.Purity.TextTests
open Primitive
set_option maxRecDepth 4096

private def readSize : Proc :=
  ⟨[],[],true,[115],[[120]],.prim .length [.var [120]]⟩

private def source := Source.letters "export function s(x:string):number{return x.length;}"
private def decls : List Coverage.Decl := [⟨0,[115],false,.function,[[120]]⟩]

example : ECMA.read (Source.letters "export function s(x){return x.length;}") =
    some [readSize] := by rfl'

example : ¬Isolated [readSize] := by decide +kernel

private theorem approved : Text.Certified [readSize] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem size_checked : Text.Function [readSize] source decls 0 := by
  apply Text.function (ps := [.str]) (k := .num) (by rfl')
  intro units _
  have parsed : Source.Scalar.invoke source decls 0 [.str units] =
      some ((Except.ok (JSNumber.fromBig units.length) : Except Fault JSNumber).map
        Source.Scalar.Datum.num) := by rfl'
  apply Text.mirrors_observed (wrap := Value.num) (vs := [.str units])
    parsed (by rfl') (fun _ => rfl) (by trivial)
  exact ⟨readSize,rfl,rfl,Text.red (n := 1) (by rfl')⟩

example : ECMA.Function [readSize] source decls 0 := size_checked.forget

example (units : JSText.Units) :
    Text.Always [readSize] 0 [.str units] (.ok (.num (.fromBig units.length))) :=
  approved.always.mpr ⟨readSize,rfl,rfl,Text.red (n := 1) (by rfl')⟩

-- A nullish receiver skips the length read in the guarded program.
private def guarded : Proc := { readSize with
  body := .cond (.bin .eq (.var [120]) (.lit .null)) (.lit (.num (.ord 0))) readSize.body }

example (units : JSText.Units) :
    Text.eval [guarded] 1 guarded [.str units] =
      some (.ok (.num (.fromBig units.length))) := by rfl'
example : Text.eval [guarded] 1 guarded [.null] = some (.ok (.num (.ord 0))) := by rfl'

-- The zero guard leaves nonzero numbers exposed to an inherited getter.
-- The ordinary intrinsic evaluator assumes the default prototype here.
private def unsafeGuard : Proc := { readSize with
  body := .cond (.bin .eq (.var [120]) (.lit (.num (.ord 0)))) (.lit (.num (.ord 0))) readSize.body }
private def one : Value := .num (.ord 4607182418800017408)
private def intercept : Host Nat := fun _ w => (none,w+1)
private def lookup : State := .args (unsafeGuard.enter [one]) (.prim .length) [one] [] []

example : Text.Approved [unsafeGuard] := by decide +kernel
example : Eval.eval [unsafeGuard] 1 unsafeGuard [one] = some (.ok .undef) := by rfl'
example : Text.eval [unsafeGuard] 1 unsafeGuard [one] = none := by rfl'
example : Text.execute [unsafeGuard] intercept 16 (start unsafeGuard [one]) 0 =
    (.unsupported,1,[lookup]) := by rfl'

example (c : Completion) : ¬Text.CleanRun [unsafeGuard] (start unsafeGuard [one]) c := by
  intro clean
  have impossible := congrArg (fun result => result.2.1) (clean.unchanged intercept 0 16)
  change (1 : Nat) = 0 at impossible
  cases impossible

-- External operations stay disallowed, even inside a skipped branch.
example : ¬Text.Approved [{ readSize with
    body := .cond (.lit (.bool true)) readSize.body (.prim .charAt [.var [120], .lit (.num (.ord 0))]) }] :=
  by decide +kernel
example : ¬Text.Approved [{ readSize with body := .prim .bigInt [readSize.body] }] :=
  by decide +kernel
-- Bad arity cannot be masked by a dead branch, either.
example : ¬Text.Approved [{readSize with body := .prim .textIndex [readSize.body]}] :=
  by decide +kernel
example : ¬Text.Approved [{readSize with body := .prim .length [readSize.body,readSize.body]}] :=
  by decide +kernel
example : ECMA.read (Source.letters
    "export function f(){return ({get length(){return 3;}}).length;}") = none := by rfl'

end ECMA.Purity.TextTests
