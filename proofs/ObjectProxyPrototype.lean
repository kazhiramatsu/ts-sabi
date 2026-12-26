import ObjectProxy
import ObjectMembership

/- ECMA-262 (2025), §§7.3.21 and 10.5.1. The proxy's target has
   ordinary [[GetPrototypeOf]] and [[IsExtensible]]. The trap may
   change the target before its result is checked. For instanceof we
   use an ordinary constructor with the default @@hasInstance, and
   ordinary objects beyond the first prototype link. -/
namespace ECMA.Objects.Proxy

def getPrototypeKey : Key := .str [103,101,116,80,114,111,116,111,116,121,112,101]

def protoValue : Option Ref → Val
  | none => .prim .null
  | some x => .ref x

private def accept (o : Obj) (p : Option Ref) : Except Abrupt (Option Ref) :=
  if o.extensible || o.proto == p then .ok p else .error (.error .typeError)

def prototypeResult (o : Obj) : Val → Except Abrupt (Option Ref)
  | .prim .null => accept o none
  | .ref x => accept o (some x)
  | _ => .error (.error .typeError)

def getPrototypeOf (p : Proxy) (d : Dispatch) : Action (Option Ref) :=
  p.dispatch d getPrototypeKey [] (fun t s => ret (s t).proto s)
    (fun t result s => some ⟨s, prototypeResult (s t) result, []⟩)

def instanceOf (p : Proxy) (d : Dispatch) (ctor : Ref) (fuel : Nat) : Action Bool := do
  let .ref proto ← d.get ctor prototypeKey (.ref ctor) | typeError
  let start ← p.getPrototypeOf d
  fun s => do
    let found ← inherits s proto fuel start
    ret found s

variable {s a b : Heap} {d : Dispatch} {target handler fn ctor y : Ref} {v : Val}
    {xs ys : List Event} {err : Abrupt} {start : Option Ref} {fuel : Nat} {ok : Bool}

theorem prototype_iff (o : Obj) (result : Val) (r : Option Ref) :
    prototypeResult o result = .ok r ↔
      result = protoValue r ∧ (o.extensible = true ∨ o.proto = r) := by
  cases r <;> cases result with
  | ref x =>
    simp only [prototypeResult, protoValue, accept]
    split <;> simp_all <;> intro eq <;> subst x <;> simp_all
  | prim value =>
    cases value <;> simp [prototypeResult, protoValue, accept]
    cases o.extensible <;> simp <;> split <;> simp

theorem prototype_fixed (o : Obj) (r : Option Ref) (closed : o.extensible = false)
    (wrong : o.proto ≠ r) :
    prototypeResult o (protoValue r) = .error (.error .typeError) := by
  cases r <;> simp [prototypeResult, protoValue, accept, closed, wrong]

theorem revoked_prototype : revoked.getPrototypeOf d s =
    some ⟨s, .error (.error .typeError), []⟩ := rfl

theorem forward_prototype
    (lookup : method d handler getPrototypeKey s = some ⟨a, .ok none, xs⟩) :
    (live target handler).getPrototypeOf d s = some ⟨a, .ok (a target).proto, xs⟩ := by
  unfold getPrototypeOf
  simpa only [List.append_nil] using
    forward (target := target) (args := []) (fallback := fun t s => ret (s t).proto s)
      (after := fun t v s => some ⟨s, prototypeResult (s t) v, []⟩)
      (ys := []) (s₂ := a) (out := .ok (a target).proto) lookup rfl

theorem trapped_prototype
    (lookup : method d handler getPrototypeKey s = some ⟨a, .ok (some fn), xs⟩)
    (body : d.hooks fn (.ref handler) [.ref target] a = some ⟨b, .ok v, ys⟩) :
    (live target handler).getPrototypeOf d s =
      some ⟨b, prototypeResult (b target) v, xs ++ .call fn (.ref handler) [.ref target] :: ys⟩ := by
  unfold getPrototypeOf
  simpa only [List.append_nil] using
    trapped (args := []) (fallback := fun t s => ret (s t).proto s)
      (after := fun t v s => some ⟨s, prototypeResult (s t) v, []⟩)
      (zs := []) (s₃ := b) (out := prototypeResult (b target) v) lookup body rfl

theorem prototype_throws
    (lookup : method d handler getPrototypeKey s = some ⟨a, .ok (some fn), xs⟩)
    (body : d.hooks fn (.ref handler) [.ref target] a = some ⟨b, .error err, ys⟩) :
    (live target handler).getPrototypeOf d s =
      some ⟨b, .error err, xs ++ .call fn (.ref handler) [.ref target] :: ys⟩ :=
  trap_error (args := []) lookup body

theorem instanceOf_observed {p : Proxy}
    (link : d.get ctor prototypeKey (.ref ctor) s = some ⟨a, .ok (.ref y), xs⟩)
    (parent : p.getPrototypeOf d a = some ⟨b, .ok start, ys⟩)
    (found : inherits b y fuel start = some ok) :
    p.instanceOf d ctor fuel s = some ⟨b, .ok ok, xs ++ ys⟩ ∧
    (ok = true ↔ Reach b y start) := by
  refine ⟨?_, inherits_iff found⟩
  unfold instanceOf
  apply bind_ok link
  simpa only [List.append_nil] using
    bind_ok (ys := []) (u := b) (r := .ok ok)
      (next := fun first state => do
        let hit ← inherits state y fuel first
        ret hit state) parent (by simp [found]; rfl)

theorem instanceOf_error {p : Proxy}
    (link : d.get ctor prototypeKey (.ref ctor) s = some ⟨a, .ok (.ref y), xs⟩)
    (parent : p.getPrototypeOf d a = some ⟨b, .error err, ys⟩) :
    p.instanceOf d ctor fuel s = some ⟨b, .error err, xs ++ ys⟩ := by
  unfold instanceOf
  exact bind_ok link (bind_error parent _)

end ECMA.Objects.Proxy
