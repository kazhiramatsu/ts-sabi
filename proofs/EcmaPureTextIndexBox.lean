import EcmaPureTextBox
import ObjectDense

/- Read-only view of the primitive string wrapper, restricted to its
   length and canonical nonnegative integer keys. The indexed properties
   specified by StringGetOwnProperty (§10.4.3.5) are materialized here.
   Their descriptor flags differ from those of both length and an array
   element. Nothing in this view permits mutation of the string. -/
namespace ECMA.Purity.Text.IndexBox
open Objects

def descriptor (u : UInt16) : Descriptor :=
  ⟨.data (.prim (.str [u])) false,true,false⟩

def projected (units : JSText.Units) (proto : Option Ref) : Obj :=
  { proto
    props := (Box.key,Box.descriptor units) ::
      (units.zipIdx.map fun (u,i) => (Key.index i,descriptor u)) }

private theorem lookup (units : JSText.Units) (first i : Nat) :
    ((units.zipIdx first).map (fun (u,j) => (Key.index j,descriptor u))).lookup
      (Key.index (first+i)) = units[i]?.map descriptor := by
  induction units generalizing first i with
  | nil => rfl
  | cons u us ih =>
    rw [List.zipIdx_cons,List.map_cons]
    cases i with
    | zero => exact List.lookup_cons_self
    | succ i =>
      have ne : Key.index (first + (i+1)) ≠ Key.index first :=
        fun eq => (show first + (i+1) ≠ first by omega) (Key.index_injective eq)
      rw [List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
      rw [show first + (i+1) = first+1+i by omega]
      exact ih (first+1) i

theorem own_index (units : JSText.Units) (proto : Option Ref) (i : Nat) :
    (projected units proto).own (.index i) = units[i]?.map descriptor := by
  have ne : Key.index i ≠ Box.key := Dense.index_ne_length i
  rw [Obj.own,projected,List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
  have entry := lookup units 0 i
  rw [Nat.zero_add] at entry
  exact entry

theorem own_length (units : JSText.Units) (proto : Option Ref) :
    (projected units proto).own Box.key = some (Box.descriptor units) :=
  List.lookup_cons_self

theorem in_bounds {units : JSText.Units} {i : Nat} (lt : i < units.length)
    (s : Heap) (x : Ref) (proto : Option Ref) (hooks : Hooks) (fuel : Nat) :
    let wrapped := put s x (projected units proto)
    ordinaryGet hooks (fuel+1) x (.index i) (.prim (.str units)) wrapped =
      some ⟨wrapped,.ok (.prim (.str [units[i]])),[]⟩ := by
  dsimp only
  rw [ordinaryGet]
  simp [Bind.bind,bindAction,current,own_index,List.getElem?_eq_getElem lt,descriptor,ret]

-- The machine and the wrapper return the same unit independently of
-- the prototype contents, hooks and any other object in the heap.
theorem reached {p : Program} {f : Proc} {vs done : List Primitive.Value}
    {c : Completion} {ρ : Env} {k : Stack}
    (trace : CleanRun p (start f vs) c)
    (path : Scope.Visited p f vs (.args ρ (.prim .textIndex) done [] k)) :
    ∃ key units i u, done = [key,.str units] ∧ Index key i ∧ units[i]? = some u ∧
      native .textIndex done.reverse = some (.ok (.str [u])) ∧
      ∀ s x proto hooks fuel,
        let wrapped := put s x (projected units proto)
        ordinaryGet hooks (fuel+1) x (.index i) (.prim (.str units)) wrapped =
          some ⟨wrapped,.ok (.prim (.str [u])),[]⟩ := by
  obtain ⟨key,units,i,rfl,pos,lt⟩ := trace.indexed path
  exact ⟨key,units,i,units[i],rfl,pos,List.getElem?_eq_getElem lt,
    index_native pos lt,in_bounds lt⟩

-- Beyond the end of the string, a getter may observe the original
-- primitive receiver, mutate the heap, and either return or throw.
theorem inherited {units : JSText.Units} {i : Nat} (out : units.length ≤ i)
    {s after : Heap} {x parent fn : Ref} {hooks : Hooks}
    {set : Option Ref} {enumerable configurable : Bool}
    {result : Except Abrupt Val} {events : List Objects.Event}
    (wrapper : s x = projected units (some parent))
    (getter : (s parent).own (.index i) =
      some ⟨.accessor (some fn) set,enumerable,configurable⟩)
    (body : hooks fn (.prim (.str units)) [] s = some ⟨after,result,events⟩) :
    ordinaryGet hooks 2 x (.index i) (.prim (.str units)) s =
      some ⟨after,result,.call fn (.prim (.str units)) [] :: events⟩ := by
  rw [ordinaryGet]
  refine bind_ok (v := s) (t := s) (xs := [])
    (ys := .call fn (.prim (.str units)) [] :: events) rfl ?_
  rw [wrapper,own_index,List.getElem?_eq_none out]
  change ordinaryGet hooks 1 parent (.index i) (.prim (.str units)) s = _
  rw [ordinaryGet]
  refine bind_ok (v := s) (t := s) (xs := [])
    (ys := .call fn (.prim (.str units)) [] :: events) rfl ?_
  rw [getter]
  exact call_result body

end ECMA.Purity.Text.IndexBox
