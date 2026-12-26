import ObjectDeleteRead

namespace ECMA.Objects.Delete.ReadTests
open Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

-- Pinned strict TypeScript and the compiler's emitted ESNext modules.
private def source := letters "interface Cell {
    value?: bigint;
}

export function drop(target: Cell): boolean {
    return delete target.value;
}
"
private def emitted := letters "export function drop(target) {
    return delete target.value;
}
"
private def sourceReflect := letters "interface Bag {
    [key: string | symbol]: bigint | undefined;
}

export function remove(target: Bag, key: string | symbol): boolean {
    return Reflect.deleteProperty(target, key);
}
"
private def emittedReflect := letters "export function remove(target, key) {
    return Reflect.deleteProperty(target, key);
}
"

private theorem accepted : (readPair source emitted).isSome = true := by rfl'
private theorem acceptedReflect : (readPair sourceReflect emittedReflect).isSome = true := by rfl'
private def drop := (readPair source emitted).get accepted
private def erase := (readPair sourceReflect emittedReflect).get acceptedReflect
example : ProgramCorrect source emitted := program_iff.mp accepted
example : ProgramCorrect sourceReflect emittedReflect := program_iff.mp acceptedReflect

-- Every locked own descriptor, including a non-enumerable accessor,
-- fails in both modes with different observable completions.
example (s : Heap) (x : Ref) (d : Descriptor)
    (found : (s x).own valueKey = some d) (fixed : d.configurable = false) :
    drop.invoke x valueKey s = some ⟨s, .error (.error .typeError), []⟩ ∧
    erase.invoke x valueKey s = some ⟨s, .ok (.bool false), []⟩ :=
  ⟨blocked .strict found fixed, blocked .reflect found fixed⟩

example (s : Heap) (x : Ref) (k : Key) (d : Descriptor)
    (found : (s x).own k = some d) (allowed : d.configurable = true) :
    erase.invoke x k s = some ⟨remove s x k, .ok (.bool true), [.delete x k]⟩ ∧
    Frame s x k (remove s x k) ∧
    erase.invoke x k (remove s x k) = some ⟨remove s x k, .ok (.bool true), []⟩ :=
  ⟨deleted .reflect found allowed, frame .., absent .reflect (frame s x k).missing⟩

private def parent : Descriptor := ⟨.accessor (some 2) (some 3), false, false⟩
private def child : Descriptor := ⟨.accessor (some 4) (some 5), false, true⟩
private def other : Descriptor := ⟨.data (.big 9) true, true, false⟩
private def sample : Heap
  | 0 => { proto := some 1, props := [
      (.sym 0, other), (.index 10, other), (valueKey, child),
      (.str [97], other), (.index 2, child), (.sym 1, child)], extensible := false }
  | 1 => { props := [(valueKey, parent)] }
  | _ => {}

private def after := remove sample 0 valueKey

-- The inherited accessor is revealed, not deleted. The delete itself
-- never calls the getter. Reading afterwards uses the original child.
example : drop.invoke 0 valueKey sample =
    some ⟨after, .ok (.bool true), [.delete 0 valueKey]⟩ := by rfl'
example : drop.invoke 0 valueKey after = some ⟨after, .ok (.bool true), []⟩ := by rfl'
example : (after 0).ownKeys = [.index 2, .index 10, .str [97], .sym 0, .sym 1] := by cbv
example : (remove sample 0 (.sym 1) 0).ownKeys =
    [.index 2, .index 10, valueKey, .str [97], .sym 0] := by cbv
example : (remove sample 0 (.index 2) 0).ownKeys =
    [.index 10, valueKey, .str [97], .sym 0, .sym 1] := by cbv

private def hooks : Hooks := fun _ receiver _ => ret receiver
private theorem revealed : Resolves after valueKey 0 2 (some parent) :=
  (frame sample 0 valueKey).reveals (y := 1) rfl (.here (by decide)) (.own rfl)

example : ordinaryGet hooks 2 0 valueKey (.ref 0) after =
    some ⟨after, .ok (.ref 0), [.call 2 (.ref 0) []]⟩ :=
  revealed.getter (hooks := hooks) (self := .ref 0) rfl rfl 0

example (v : Int) : ordinarySet hooks 2 0 valueKey (.big v) (.ref 0) after =
    some ⟨after, .ok true, [.call 3 (.ref 0) [.big v]]⟩ :=
  revealed.setter_ok (hooks := hooks) (self := .ref 0) (v := .big v) (ignored := .ref 0) rfl rfl 0

-- A nonextensible object can lose a configurable property permanently.
example (v : Int) : Define.Method.reflect.invoke 0 valueKey { value := some (.big v) } after =
    some ⟨after, .ok (.bool false), []⟩ :=
  (frame sample 0 valueKey).irreversible _ _ rfl rfl

private def js (body : String) := readJS (letters ("export function f(x){" ++ body ++ "}"))
private def dynamic (body : String) := readJS (letters ("export function f(x,k){" ++ body ++ "}"))

example : (js "return delete (x['value']);").isSome = true := by rfl'
example : (js "return Reflect.deleteProperty(x,'value');").isSome = true := by rfl'
example : (dynamic "return delete x[k];").isSome = true := by rfl'
example : (dynamic "return delete\nx[k];").isSome = true := by rfl'
example : dynamic "return delete k[x];" = none := by rfl'
example : dynamic "return delete x['k'];" = none := by rfl'
example : dynamic "return Reflect.deleteProperty(x,k,1n);" = none := by rfl'
example : dynamic "return Reflect.deleteProperty(x,x);" = none := by rfl'
example : js "return delete x;" = none := by rfl'
example : js "return delete (x);" = none := by rfl'
example : js "return delete super.value;" = none := by rfl'
example : js "return delete x.#value;" = none := by rfl'
example : js "return delete x?.value;" = none := by rfl'
example : js "return delete x.other;" = none := by rfl'
example : js "return delete x['value' + ''];" = none := by rfl'
example : js "return delete x.value;return true;" = none := by rfl'
example : js "return\ndelete x.value;" = none := by rfl'
example : js "return\rdelete x.value;" = none := by rfl'
example : js "return\r\ndelete x.value;" = none := by rfl'
example : readJS (letters "function f(x){return delete x.value;}") = none := by rfl'
example : readJS (letters
    "export function Reflect(x){return Reflect.deleteProperty(x,'value');}") = none := by rfl'
example : readJS (letters
    "export function f(x,Reflect){return Reflect.deleteProperty(x,Reflect);}") = none := by rfl'
example : readJS source = none := by rfl'
example : readTS emitted = none := by rfl'
example : readPair source (letters
    "export function drop(target){return Reflect.deleteProperty(target,'value');}") = none := by rfl'

example : readTS (letters
    "interface Cell{value:bigint;}export function drop(x:Cell):boolean{return delete x.value;}") =
    none := by rfl'
example : readTS (letters "interface Bag{[k:string|symbol]:bigint|undefined;}
    export function f(x:Bag,k:number):boolean{return delete x[k];}") = none := by rfl'
example : readTS (letters "interface Bag{[k:string|symbol]:bigint|undefined;}
    export function f(x:Bag,k:string|symbol):bigint{return delete x[k];}") = none := by rfl'

end ECMA.Objects.Delete.ReadTests
