import EcmaPureContract

namespace ECMA.PurityTests
open ECMA Purity Source

private def checked (source : String) : Bool :=
  match ECMA.read (letters source) with
  | none => false
  | some p => decide (Scoped p ∧ Isolated p ∧ Bounded p)

#guard checked "function negate(x){return -x;}export function f(x){let y=x;y=negate(y);return y;}"
#guard checked "export const f = x => x == null ? 0n : (x + 1n);"
#guard checked "export function f(x){return x && 1n/x;}"
#guard checked "export function f(x){return (void x, x);}"
#guard !checked "export function f(x){return total + x;}"
#guard !checked "export function f(x){return x.value;}"
#guard !checked "export function f(x){return x[0];}"
#guard !checked "export function f(x){return x.length;}"
#guard !checked "export function f(x){return x.charAt(0);}"
#guard !checked "export function f(x){return Math.abs(x);}"
#guard !checked "export function f(x){return Number(x);}"
#guard !checked "export function f(x){return x ? x : Math.floor(x);}"
#guard !checked "export function f(x){return x;}function neverCalled(x){return Math.ceil(x);}"
#guard !checked "function g(x){return x;}export function f(x){return g(Number(x));}"
#guard !checked "export function f(x){return f(x);}"
#guard !checked "let total=0n;export function f(x){total+=x;return total;}"

-- The host can in fact modify the outcome, maintain state and log
-- a read, even before the call's argument expression is evaluated.
private def request : State := .eval ⟨[], [], []⟩ (.prim .abs [.lit (.big 1)]) []
private def intercept : Host Nat := fun _ n => (some (.ret (.big 9) []), n + 1)
example : execute [] intercept 1 request 7 = (.done (.ok (.big 9)), 8, [request]) := rfl
example : execute [] (fun _ n => (none, n)) 1 request 7 = (.unsupported, 7, [request]) := rfl

end ECMA.PurityTests
