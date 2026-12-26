import ClosureApply

namespace ECMA.Closures.CoreTests
open Objects

private def x : Ident := [120]
private def y : Ident := [121]
private def localX (n : Int) := ({} : Context).declare x true (.big n)
private def arrow (n : Int) : Callable Unit :=
  .direct ⟨1,.arrow,.receiver (.big 17) (localX n).scope,[y],()⟩
private def ordinary (n : Int) : Callable Unit :=
  .direct ⟨2,.strict,.receiver (.big 17) (localX n).scope,[x],()⟩

example (n : Int) : (localX n).store.read .module x = .error (.error .referenceError) := by rfl'
example (n : Int) : (localX n).store.initialize 0 (.big n) = none := by rfl'
example (n : Int) : (localX n).store.read (localX n).scope y = .error (.error .referenceError) :=
  by rfl'
example (n v : Int) :
    let call := ((arrow n).route (.big v) [.big v]).enter (localX n).store
    call.store.read call.scope x = .ok (.big n) ∧ call.store.read call.scope y = .ok (.big v) ∧
      call.scope.thisValue = .big 17 := by exact ⟨rfl,rfl,rfl⟩
example (n v : Int) :
    let call := ((ordinary n).route (.big v) [.big v]).enter (localX n).store
    call.store.read call.scope x = .ok (.big v) ∧ call.store.read (localX n).scope x = .ok (.big n) ∧
      call.scope.thisValue = .big v := by exact ⟨rfl,rfl,rfl⟩
example (n : Int) :
    let call := ((ordinary n).route (.prim .null) []).enter (localX n).store
    call.store.read call.scope x = .ok .undef ∧ call.scope.thisValue = .prim .null :=
  by exact ⟨rfl,rfl⟩
example (n v : Int) :
    let incoming := localX n
    let invocation := (arrow n).route .undef []
    ∃ s, incoming.store.write incoming.scope x (.big v) = .ok s ∧
      (invocation.enter s).store.read (invocation.enter s).scope x = .ok (.big v) :=
  by exact ⟨(localX n).store.put 0 ⟨true,some (.big v)⟩,rfl,rfl⟩

private def repeated (n : Int) :=
  Callable.bound 4 (.bound 3 (ordinary n) (.big 1) [.big 2]) (.big 3) [.big 4]
example (n : Int) : ((repeated n).route (.big 5) [.big 6]).args = [.big 2,.big 4,.big 6] := rfl
example (n : Int) : (((repeated n).route (.big 5) []).enter (localX n).store).scope.thisValue =
    .big 1 := rfl
example (n : Int) : (repeated n).arity = 0 := rfl
example (n : Int) : (Callable.bound 2 (arrow n) (.big 0) []).arity = 1 := rfl
example : ({} : Registry Unit).lookup (.ref 10) = .error (.error .typeError) := rfl

private def props (k : Key) (getter : Ref) : Key × Descriptor :=
  (k,{kind := .accessor (some getter) none})
private def heap : Heap := put (fun _ => {}) 1 {
  props := [props Dense.lengthKey 10,props (.index 0) 11,props (.index 1) 12,props (.index 2) 13] }
private def hooks : Hooks := fun f _ _ => match f with
  | 10 => ret (.prim (.num (.ord 0x4008000000000000)))
  | 11 => do
    commit 8 {proto := some 9} (.prototype 8 (some 9))
    ret (.big 7)
  | 12 => abrupt (.thrown (.big 12))
  | _ => unsupported
private def dispatch := Proxy.ordinary hooks (fun _ => true) 1

set_option maxRecDepth 16000 in
set_option exponentiation.threshold 2048 in
example : applyArgs dispatch (.ref 1) heap =
    some ⟨put heap 8 {proto := some 9},.error (.thrown (.big 12)),
      [.call 10 (.ref 1) [],.call 11 (.ref 1) [],.prototype 8 (some 9),.call 12 (.ref 1) []]⟩ :=
  by rfl'
example : applyInvocation ({} : Registry Unit) dispatch (.ref 8) .undef (.ref 1) heap =
    some ⟨heap,.error (.error .typeError),[]⟩ := rfl
example : applyArgs dispatch (.prim .null) heap = some ⟨heap,.ok [],[]⟩ := rfl
example : applyArgs dispatch .undef heap = some ⟨heap,.ok [],[]⟩ := rfl
example : applyArgs dispatch (.big 3) heap = some ⟨heap,.error (.error .typeError),[]⟩ := rfl
example (a b c : Val) :
    let h := put heap 1 (Dense.arrayObject (some 5) [a,b,c])
    applyArgs dispatch (.ref 1) h = some ⟨h,.ok [a,b,c],[]⟩ :=
  dense_args hooks _ 0 (put_here _ _ _) (by change 3 < 4294967296; decide)
example : Proxy.numberLength (.fromBig 4294967295) = 4294967295 := length_exact _ (by decide)

end ECMA.Closures.CoreTests
