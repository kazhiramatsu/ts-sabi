import ObjectProxy
import ObjectLaws

/- ECMA-262 (2025), §§6.2.5.6, 10.1.9, 10.5.9, 13.15, 28.1.12.
   Given the very same [[Set]] operation, the caller chooses how its
   result is consumed. Both callers retain every effect of [[Set]],
   even if a trap reports false after changing the target. -/
namespace ECMA.Objects.SetResult

def reflect (write : Action Bool) : Action Val := do
  let success ← write
  ret (.bool success)

def assignment (rhs : Val) (write : Action Bool) : Action Val := do
  requireSet write
  ret rhs

def finish (strict : Bool) (rhs : Val) (write : Action Bool) :=
  if strict then assignment rhs write else reflect write

def promote (strict : Bool) (rhs : Val) : Except Abrupt Bool → Except Abrupt Val
  | .error err => .error err
  | .ok b =>
    if strict then
      if b then .ok rhs else .error (.error .typeError)
    else .ok (.bool b)

variable {s t : Heap} {write : Action Bool} {r : Except Abrupt Bool}
    {events : List Event} {rhs : Val} {err : Abrupt}

theorem caller (hit : write s = some ⟨t, r, events⟩) (strict : Bool) (rhs : Val) :
    finish strict rhs write s = some ⟨t, promote strict rhs r, events⟩ := by
  cases strict <;> cases r with
  | error => simp [finish, reflect, assignment, requireSet, Bind.bind, bindAction, hit, promote]
  | ok b =>
    cases b <;>
      simp [finish, reflect, assignment, requireSet, Bind.bind, bindAction, hit, promote,
        ret, typeError, abrupt]

theorem assigned (hit : write s = some ⟨t, .ok true, events⟩) (rhs : Val) :
    assignment rhs write s = some ⟨t, .ok rhs, events⟩ ∧
    reflect write s = some ⟨t, .ok (.bool true), events⟩ :=
  ⟨caller hit true rhs, caller hit false rhs⟩

theorem refused (hit : write s = some ⟨t, .ok false, events⟩) (rhs : Val) :
    assignment rhs write s = some ⟨t, .error (.error .typeError), events⟩ ∧
    reflect write s = some ⟨t, .ok (.bool false), events⟩ :=
  ⟨caller hit true rhs, caller hit false rhs⟩

theorem failed (hit : write s = some ⟨t, .error err, events⟩) (rhs : Val) :
    assignment rhs write s = some ⟨t, .error err, events⟩ ∧
    reflect write s = some ⟨t, .error err, events⟩ :=
  ⟨caller hit true rhs, caller hit false rhs⟩

-- In a false-returning set trap there is no descriptor check to undo
-- the trap's changes. The private setter below is just one use of this
-- result. It also applies when trap lookup itself caused side effects.
theorem trap_refused {d : Proxy.Dispatch} {target handler trap : Ref}
    {lookupHeap : Heap} {lookupLog bodyLog : List Event} {k : Key} {receiver value : Val}
    (lookup : Proxy.method d handler Proxy.setKey s = some ⟨lookupHeap, .ok (some trap), lookupLog⟩)
    (body : d.hooks trap (.ref handler) [.ref target, k.value, rhs, receiver] lookupHeap =
      some ⟨t, .ok value, bodyLog⟩) (falsy : value.truth = false) :
    let set := (Proxy.live target handler).set d k rhs receiver
    let log := lookupLog ++ .call trap (.ref handler) [.ref target, k.value, rhs, receiver] :: bodyLog
    assignment rhs set s = some ⟨t, .error (.error .typeError), log⟩ ∧
    reflect set s = some ⟨t, .ok (.bool false), log⟩ := by
  have set := Proxy.trapped_set lookup body
  rw [Proxy.set_falsy _ _ _ falsy] at set
  exact refused set rhs

-- Only the successfully evaluated branch writes to its local variable.
-- A catch clause sets threw and leaves both variables undefined.
structure Slots where
  assigned : Val := .undef
  accepted : Val := .undef
  threw : Bool := false

def record (strict : Bool) : Except Abrupt Val → Slots
  | .error _ => {threw := true}
  | .ok v => if strict then {assigned := v} else {accepted := v}

def attempt (strict : Bool) (rhs : Val) (write : Action Bool) : Action Slots := fun s => do
  let out ← finish strict rhs write s
  return ⟨out.heap, .ok (record strict out.result), out.events⟩

theorem attempted (hit : write s = some ⟨t, r, events⟩) (strict : Bool) (rhs : Val) :
    attempt strict rhs write s =
      some ⟨t, .ok (record strict (promote strict rhs r)), events⟩ := by
  simp [attempt, caller hit]

end ECMA.Objects.SetResult
