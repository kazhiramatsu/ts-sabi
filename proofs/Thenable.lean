import PromiseLaws
import ObjectProxy
import ObjectClass

/- ECMA-262 (2025) §§27.2.1.3, 27.2.2.2. The receiver's [[Get]]
   may be ordinary or exotic. Getter/trap callbacks may mutate the heap
   or synchronously invoke either half of the very same resolving pair.
   Arbitrary side effects of argument evaluation must be executed before
   each attempt. Calls on unrelated promises require a broader scheduler.
   Native promises retain their pristine then and constructor properties. -/
namespace ECMA.Thenables
open Objects
open Promises (Host Resolver Outcome Appends QueueTrace)

-- The caller is allowed to resolve with an object, including a hostile
-- thenable, or even the promise itself. A consumed cell short-circuits
-- every such call before any inspection of the argument.
def attempts (host : Host) (pair : Resolver) :
    List Outcome → Promises.State → Option Promises.State
  | [],s => some s
  | out :: rest,s => do
    let t ← Promises.forward host pair out s
    attempts host pair rest t

theorem locked_attempts (host : Host) {pair : Resolver} {s : Promises.State}
    (locked : s.cells pair.cell = some (pair.promise,true)) (xs : List Outcome) :
    attempts host pair xs s = some s := by
  induction xs with
  | nil => rfl
  | cons out rest ih =>
    have done : Promises.forward host pair out s = some s := by
      cases out <;> exact Promises.claim_used _ locked
    simp [attempts,done,ih]

-- Bridge a real call sequence from an object hook. Only a locked
-- pair may cross this bridge. The proof above justifies returning the
-- heap projection because cells, jobs and events are unchanged too.
def reenter (host : Host) (pair : Resolver) (s : Promises.State) (xs : List Outcome) :
    Action Unit := fun h => do
  _root_.guard (s.cells pair.cell == some (pair.promise,true))
  let t ← attempts host pair xs {s with heap := h}
  return ⟨t.heap,.ok (),[]⟩

theorem reenter_locked (host : Host) {pair : Resolver} {s : Promises.State}
    (locked : s.cells pair.cell = some (pair.promise,true)) (xs : List Outcome) :
    reenter host pair s xs = ret () := by
  funext h
  have same := locked_attempts host (s := {s with heap := h}) (pair := pair) locked xs
  simp [reenter,locked,_root_.guard,same,ret]

abbrev Lookup := Resolver → Promises.State → Ref → Action Val

def ordinary (host : Host) : Lookup := fun _ _ x =>
  ordinaryGet host.hooks host.fuel x Promises.thenKey (.ref x)

def through (proxy : Proxy) (dispatch : Resolver → Promises.State → Proxy.Dispatch) : Lookup :=
  fun pair s x => proxy.get (dispatch pair s) Promises.thenKey (.ref x)

def inspect (host : Host) (get : Lookup) (pair : Resolver) (x : Ref)
    (s : Promises.State) : Option Promises.State := do
  if x = pair.promise then return ← Promises.settle pair.promise (.error (.error .typeError)) s
  let entered := s.record (.getThen x)
  if (s.promises x).isSome then
    return ← Promises.useThen host pair.promise x (.ok (.ref host.promiseThen)) entered
  let got ← get pair entered x s.heap
  Promises.useThen host pair.promise x got.result (entered.objects got)

def resolveVia (host : Host) (get : Lookup) (pair : Resolver) (x : Ref) (s : Promises.State) :=
  Promises.claim pair s (inspect host get pair x)

theorem ordinary_eq (host : Host) (pair : Resolver) (x : Ref) (s : Promises.State) :
    resolveVia host (ordinary host) pair x s = Promises.resolve host pair (.ref x) s := by
  rfl'

section
variable {host : Host} {get : Lookup} {pair : Resolver} {x : Ref} {s t : Promises.State}

theorem inspect_appends (ran : inspect host get pair x s = some t) : Appends s t := by
  by_cases self : x = pair.promise
  · simp [inspect,self] at ran
    exact Promises.settle_appends ran
  cases status : s.promises x with
  | some =>
    simp [inspect,self,status] at ran
    have step := Promises.useThen_appends ran
    exact step
  | none =>
    simp [inspect,self,status,Option.bind_eq_some_iff] at ran
    obtain ⟨got,_,used⟩ := ran
    have step := Promises.useThen_appends used
    exact step

theorem progress (ran : resolveVia host get pair x s = some t) :
    Appends s t ∧ t.cells pair.cell = some (pair.promise,true) :=
  Promises.claim_progress (fun hit => inspect_appends hit) ran

theorem later_inert (ran : resolveVia host get pair x s = some t)
    (again : Lookup) (value : Ref) (xs : List Outcome) :
    resolveVia host again pair value t = some t ∧ attempts host pair xs t = some t :=
  ⟨Promises.claim_used _ (progress ran).2,locked_attempts host (progress ran).2 xs⟩

theorem forever {u : Promises.State} (ran : resolveVia host get pair x s = some t)
    {seen : List Promises.Job} (later : QueueTrace host t seen u) (xs : List Outcome) :
    attempts host pair xs u = some u := by
  have retained : Promises.Retains t u := by
    clear ran
    induction later with
    | stop => exact (Promises.Appends.refl _).1
    | sync action _ ih => exact action.1.trans ih
    | turn _ step _ ih => exact (Promises.step_retains step).trans ih
  exact locked_attempts host (retained.2 _ _ (progress ran).2) xs

theorem self_resolution (host : Host) (get : Lookup)
    (unused : s.cells pair.cell = some (pair.promise,false)) :
    resolveVia host get pair pair.promise s =
      Promises.settle pair.promise (.error (.error .typeError)) (s.mark pair true) := by
  rw [resolveVia,Promises.claim_open _ unused]
  simp [inspect]

def entered (s : Promises.State) (pair : Resolver) (x : Ref) :=
  (s.mark pair true).record (.getThen x)

theorem at_get (s : Promises.State) (pair : Resolver) (x : Ref) :
    (entered s pair x).cells pair.cell = some (pair.promise,true) :=
  Promises.State.mark_here ..

theorem after_get (host : Host) (unused : s.cells pair.cell = some (pair.promise,false))
    (distinct : x ≠ pair.promise) (foreign : s.promises x = none) {got : Finish Val}
    (hit : get pair (entered s pair x) x s.heap = some got) :
    resolveVia host get pair x s = Promises.useThen host pair.promise x got.result
      ((entered s pair x).objects got) := by
  rw [resolveVia,Promises.claim_open _ unused]
  have notNative : (s.mark pair true).promises x = none := foreign
  simp only [inspect,distinct,↓reduceIte,notNative,Option.isSome_none,Bool.false_eq_true]
  change (get pair (entered s pair x) x s.heap >>= _) = _
  rw [hit]
  rfl

theorem getter_failed (host : Host) (unused : s.cells pair.cell = some (pair.promise,false))
    (distinct : x ≠ pair.promise) (foreign : s.promises x = none) {h : Heap} {e : Abrupt}
    {events : List Objects.Event}
    (hit : get pair (entered s pair x) x s.heap = some ⟨h,.error e,events⟩) :
    resolveVia host get pair x s = Promises.settle pair.promise (.error e)
      ((entered s pair x).objects (α := Val) ⟨h,.error e,events⟩) :=
  after_get host unused distinct foreign hit

theorem getter_callable (unused : s.cells pair.cell = some (pair.promise,false))
    (distinct : x ≠ pair.promise) (foreign : s.promises x = none) {h : Heap} {f : Ref}
    {events : List Objects.Event}
    (hit : get pair (entered s pair x) x s.heap = some ⟨h,.ok (.ref f),events⟩)
    (callable : host.function? (.ref f) = some f) :
    resolveVia host get pair x s = some {
      (entered s pair x).objects ⟨h,.ok (Val.ref f),events⟩ with
      jobs := s.jobs ++ [.thenable pair.promise x f]} := by
  rw [after_get host unused distinct foreign hit]
  simp [Promises.useThen,callable]
  rfl

end
end ECMA.Thenables
