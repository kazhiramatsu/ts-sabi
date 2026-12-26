import ObjectProxy

/- The assertions compare whole heaps and event sequences. The handler,
   target and receiver have distinct identities. -/
namespace ECMA.Objects.ProxyTests
open Proxy

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 4096

private def x : Key := .str [120]
private def y : Key := .sym 9
private def receiver := Val.ref 3
private def proxy := Proxy.live 0 1
private def data (v : Val) : Descriptor := { kind := .data v true }
private def frozen (v : Val) : Descriptor := ⟨.data v false, true, false⟩
private def target (d : Descriptor) : Obj := { props := [(x, d)] }
private def handler : Obj :=
  { props := [getKey, setKey, ownKeysKey].map fun k => (k, data (.ref 7)) }
private def heap (obj : Obj) (h : Obj := handler) (arr : Obj := {}) : Heap
  | 0 => obj
  | 1 => h
  | 2 => arr
  | _ => {}

private def runtime (a : Action Val) : Dispatch :=
  ordinary (fun _ _ _ => a) (fun fn => fn ≥ 7) 3

private def getCall := Event.call 7 (.ref 1) [.ref 0, x.value, receiver]
private def setCall (v : Val) := Event.call 7 (.ref 1) [.ref 0, x.value, v, receiver]
private def keysCall := Event.call 7 (.ref 1) [.ref 0]

example (d : Dispatch) (s : Heap) :
    revoked.get d x receiver s = some ⟨s, .error (.error .typeError), []⟩ := rfl
example (d : Dispatch) (s : Heap) :
    revoked.set d x .undef receiver s = some ⟨s, .error (.error .typeError), []⟩ := rfl
example (d : Dispatch) (s : Heap) :
    revoked.ownKeys d s = some ⟨s, .error (.error .typeError), []⟩ := rfl

-- Missing traps forward the original receiver even for an inherited
-- getter. A non-callable trap must never invoke the provided hook.
private def protoHeap : Heap
  | 0 => { proto := some 4 }
  | 4 => target { kind := .accessor (some 11) (some 12) }
  | _ => {}

private def echo := ordinary (fun _ self _ => ret self) (fun fn => fn != 7) 3
example : proxy.get echo x receiver protoHeap =
    some ⟨protoHeap, .ok receiver, [.call 11 receiver []]⟩ := by rfl'
example : proxy.set echo x (.big 8) receiver protoHeap =
    some ⟨protoHeap, .ok true, [.call 12 receiver [.big 8]]⟩ := by rfl'
example : proxy.get echo x receiver (heap {}) =
    some ⟨heap {}, .error (.error .typeError), []⟩ := by rfl'

-- GetMethod can run a getter. Here its update is visible to the
-- fallback because a null value indicates an absent trap.
private def nullHandler : Obj := { props := [(getKey, { kind := .accessor (some 8) none })] }
private def change (result : Val) : Action Val := do
  commit 0 (target (frozen (.big 3))) (.define 0 x (.big 3))
  ret result

private def changed (s : Heap) := put s 0 (target (frozen (.big 3)))
private def mutation := Event.define 0 x (.big 3)

example : proxy.get (runtime (change (.prim .null))) x receiver (heap {} nullHandler) =
    some ⟨changed (heap {} nullHandler), .ok (.big 3), [.call 8 (.ref 1) [], mutation]⟩ := by rfl'

-- Both invariant checks see the descriptor installed by the trap.
-- No rollback occurs on a TypeError or an explicit thrown value.
example : proxy.get (runtime (change (.big 4))) x receiver (heap {}) =
    some ⟨changed (heap {}), .error (.error .typeError), [getCall, mutation]⟩ := by rfl'
example : proxy.set (runtime (change (.ref 2))) x (.big 4) receiver (heap {}) =
    some ⟨changed (heap {}), .error (.error .typeError), [setCall (.big 4), mutation]⟩ := by rfl'
example : proxy.set (runtime (change (.big 0))) x (.big 4) receiver (heap {}) =
    some ⟨changed (heap {}), .ok false, [setCall (.big 4), mutation]⟩ := by rfl'
example : requireSet (proxy.set (runtime (change (.big 0))) x (.big 4) receiver) (heap {}) =
    some ⟨changed (heap {}), .error (.error .typeError), [setCall (.big 4), mutation]⟩ := by rfl'

private def failTrap : Action Val := do
  let _ ← change .undef
  abrupt (.thrown (.big 88))

example : proxy.get (runtime failTrap) x receiver (heap {}) =
    some ⟨changed (heap {}), .error (.thrown (.big 88)), [getCall, mutation]⟩ := by rfl'

example : proxy.get (runtime failTrap) x receiver (heap {} nullHandler) =
    some ⟨changed (heap {} nullHandler), .error (.thrown (.big 88)),
      [.call 8 (.ref 1) [], mutation]⟩ := by rfl'

private def nan := Val.prim (.num .nan)
private def negativeZero := Val.prim (.num .negZero)
private def positiveZero := Val.prim (.num (.ord 0))
private def locked (v : Val) := heap (target (frozen v))
private def absent := heap (target ⟨.accessor none none, false, false⟩)

example : proxy.get (runtime (ret nan)) x receiver (locked nan) =
    some ⟨locked nan, .ok nan, [getCall]⟩ := by rfl'
example : proxy.get (runtime (ret negativeZero)) x receiver (locked positiveZero) =
    some ⟨locked positiveZero, .error (.error .typeError), [getCall]⟩ := by rfl'
example : proxy.set (runtime (ret (.big 1))) x negativeZero receiver (locked positiveZero) =
    some ⟨locked positiveZero, .error (.error .typeError), [setCall negativeZero]⟩ := by rfl'
example : proxy.get (runtime (ret .undef)) x receiver absent =
    some ⟨absent, .ok .undef, [getCall]⟩ := by rfl'
example : proxy.get (runtime (ret (.prim .null))) x receiver absent =
    some ⟨absent, .error (.error .typeError), [getCall]⟩ := by rfl'
example : proxy.set (runtime (ret (.bool true))) x .undef receiver absent =
    some ⟨absent, .error (.error .typeError), [setCall .undef]⟩ := by rfl'

private def fixed : Obj := { props := [(x, frozen (.big 3)), (y, data .undef)] }
private def closed : Obj := { fixed with extensible := false }
private def array (ds : List Descriptor) : Obj :=
  { props := (lengthKey, data (.prim (.num (.fromBig ds.length)))) ::
      ds.mapIdx (fun i d => (.index i, d)) }
private def listing (o : Obj) (ks : List Key) := heap o handler (array (ks.map (data ·.value)))
private def keysRuntime := runtime (ret (.ref 2))

-- Ordinary forwarding keeps ordinary order. A trap can rearrange keys.
example : proxy.ownKeys echo (heap closed {}) =
    some ⟨heap closed {}, .ok [x, y], []⟩ := by rfl'
example : proxy.ownKeys keysRuntime (listing closed [y, x]) =
    some ⟨listing closed [y, x], .ok [y, x], [keysCall]⟩ := by rfl'
example : proxy.ownKeys keysRuntime (listing closed [x]) =
    some ⟨listing closed [x], .error (.error .typeError), [keysCall]⟩ := by rfl'
example : proxy.ownKeys keysRuntime (listing fixed [x]) =
    some ⟨listing fixed [x], .ok [x], [keysCall]⟩ := by rfl'
example : proxy.ownKeys keysRuntime (listing fixed [y]) =
    some ⟨listing fixed [y], .error (.error .typeError), [keysCall]⟩ := by rfl'
example : proxy.ownKeys keysRuntime (listing {} [y, y]) =
    some ⟨listing {} [y, y], .error (.error .typeError), [keysCall]⟩ := by rfl'
example : proxy.ownKeys keysRuntime (listing {extensible := false} [y]) =
    some ⟨listing {extensible := false} [y], .error (.error .typeError), [keysCall]⟩ := by rfl'
example : proxy.ownKeys (runtime (ret (.big 2))) (heap {}) =
    some ⟨heap {}, .error (.error .typeError), [keysCall]⟩ := by rfl'

private def readKeys : Dispatch :=
  ordinary (fun fn _ _ =>
    if fn == 7 then ret (.ref 2)
    else if fn == 8 then change y.value
    else abrupt (.thrown (.big 88))) (fun _ => true) 3
private def getter (f : Ref) : Descriptor := { kind := .accessor (some f) none }
private def readEvent (f : Ref) := Event.call f (.ref 2) []
private def fromList (ds : List Descriptor) := heap {} handler (array ds)

-- An invalid element stops iteration immediately. A duplicate alone
-- does not preempt an exception thrown by a later getter.
private def invalid := fromList [data (.big 1), getter 9]
private def duplicate := fromList [data x.value, data x.value, getter 9]
example : proxy.ownKeys readKeys invalid =
    some ⟨invalid, .error (.error .typeError), [keysCall]⟩ := by rfl'
example : proxy.ownKeys readKeys duplicate =
    some ⟨duplicate, .error (.thrown (.big 88)), [keysCall, readEvent 9]⟩ := by rfl'

-- Snapshot the target after the result object's getters have finished.
-- This getter adds a frozen x but returns y, so x is now missing.
private def modified := fromList [getter 8]
example : proxy.ownKeys readKeys modified =
    some ⟨changed modified, .error (.error .typeError), [keysCall, readEvent 8, mutation]⟩ := by rfl'

-- Ordinary targets sort array indices numerically. A non-canonical
-- spelling and the reserved 2^32 - 1 are ordinary string keys.
private def numbered : Obj :=
  { props := [y, .index 10, x, .index 4294967295, .str [48, 50], .index 2].map
      fun k => (k, data .undef) }

example : numbered.ownKeys =
    [.index 2, .index 10, x, .index 4294967295, .str [48, 50], y] := by
  change (([(10, Key.index 10), (2, Key.index 2)] : List (Nat × Key)).mergeSort
    (fun a b => a.1 ≤ b.1)).map Prod.snd ++ [x, .index 4294967295, .str [48, 50]] ++ [y] = _
  rw [List.mergeSort_pair]
  rfl'
example : numberLength (.ord 0x4004000000000000) = 2 := by rfl'
example : numberLength .nan = 0 := rfl
example (s : Heap) : toLength (.ref 4) s = none := rfl
example (s : Heap) : toLength (.big 1) s = some ⟨s, .error (.error .typeError), []⟩ := rfl

end ECMA.Objects.ProxyTests
