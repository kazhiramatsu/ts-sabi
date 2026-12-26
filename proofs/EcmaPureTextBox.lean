import EcmaPureText
import ObjectOrdinary

/- Project the string wrapper onto the property involved in a length
   read. StringCreate (§10.4.3.4) creates this descriptor on every wrapper.
   Its ordinary [[Get]] consults this own property before the prototype.
   Indexed string properties are immaterial to this particular key. -/
namespace ECMA.Purity.Text.Box
open Objects

def key : Key := .str [108,101,110,103,116,104]

def size (units : JSText.Units) : Val := .prim (.num (.fromBig units.length))

def descriptor (units : JSText.Units) : Descriptor :=
  ⟨.data (size units) false,false,false⟩

def projected (units : JSText.Units) (proto : Option Ref) : Obj :=
  { proto, props := [(key,descriptor units)] }

-- Other own properties, prototype chains, arbitrary getters and hooks
-- are unconstrained. A primitive string length needs a single lookup.
theorem own (units : JSText.Units) (s : Heap) (x : Ref) (hooks : Hooks) (fuel : Nat)
    (found : (s x).own key = some (descriptor units)) :
    ordinaryGet hooks (fuel+1) x key (.prim (.str units)) s = some ⟨s,.ok (size units),[]⟩ := by
  rw [ordinaryGet]
  refine bind_ok (v := s) (t := s) (xs := []) (ys := []) rfl ?_
  rw [found]
  rfl

theorem stringCreate (units : JSText.Units) (s : Heap) (x : Ref) (proto : Option Ref)
    (hooks : Hooks) (fuel : Nat) :
    let wrapped := put s x (projected units proto)
    ordinaryGet hooks (fuel+1) x key (.prim (.str units)) wrapped =
      some ⟨wrapped,.ok (size units),[]⟩ := by
  apply own
  simp [Obj.own,projected]

-- Relate the actual dispatch reached by the machine to the heap model.
theorem reached {p : Program} {f : Proc} {vs done : List Primitive.Value}
    {c : Completion} {ρ : Env} {k : Stack}
    (trace : CleanRun p (start f vs) c)
    (path : Scope.Visited p f vs (.args ρ (.prim .length) done [] k)) :
    ∃ units, done = [.str units] ∧
      native .length done.reverse = some (.ok (.num (.fromBig units.length))) ∧
      ∀ s x proto hooks fuel,
        let wrapped := put s x (projected units proto)
        ordinaryGet hooks (fuel+1) x key (.prim (.str units)) wrapped =
          some ⟨wrapped,.ok (size units),[]⟩ := by
  obtain ⟨units,rfl⟩ := trace.receiver path
  exact ⟨units,rfl,rfl,stringCreate units⟩

-- A wrapper without an own property can invoke an inherited getter
-- with the original primitive as receiver and retain all of its effects.
theorem inherited {s after : Heap} {x parent fn : Ref} {hooks : Hooks}
    {receiver : Val} {set : Option Ref} {enumerable configurable : Bool}
    {result : Except Abrupt Val} {events : List Objects.Event}
    (missing : (s x).own key = none) (link : (s x).proto = some parent)
    (getter : (s parent).own key = some ⟨.accessor (some fn) set,enumerable,configurable⟩)
    (body : hooks fn receiver [] s = some ⟨after,result,events⟩) :
    ordinaryGet hooks 2 x key receiver s =
      some ⟨after,result,.call fn receiver [] :: events⟩ := by
  rw [ordinaryGet]
  refine bind_ok (v := s) (t := s) (xs := []) (ys := .call fn receiver [] :: events) rfl ?_
  simp only [missing,link,ordinaryGet]
  refine bind_ok (v := s) (t := s) (xs := []) (ys := .call fn receiver [] :: events) rfl ?_
  rw [getter]
  exact call_result body

end ECMA.Purity.Text.Box
