import ObjectDefineRead

namespace ECMA.Objects.Define.ReadTests
open Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

-- objects/define.ts and objects/defineAccessor.ts with the emitted ESNext text.
private def source := letters "interface Cell {
    value?: bigint;
}

export function define(target: Cell, value: bigint): Cell {
    return Object.defineProperty(target, \"value\", {
        value,
        writable: false,
        enumerable: true,
        configurable: false
    });
}
"
private def emitted := letters "export function define(target, value) {
    return Object.defineProperty(target, \"value\", {
        value,
        writable: false,
        enumerable: true,
        configurable: false
    });
}
"
private def accessorSource := letters "interface Cell {
    value?: bigint;
}

export function accessor(
    target: Cell,
    read: (this: Cell) => bigint,
    write: (this: Cell, next: bigint) => void
): boolean {
    return Reflect.defineProperty(target, \"value\", {
        get: read,
        set: write,
        enumerable: false,
        configurable: true
    });
}
"
private def accessorEmitted := letters "export function accessor(target, read, write) {
    return Reflect.defineProperty(target, \"value\", {
        get: read,
        set: write,
        enumerable: false,
        configurable: true
    });
}
"

private theorem accepted : (readPair source emitted).isSome = true := by rfl'
private theorem accessorAccepted : (readPair accessorSource accessorEmitted).isSome = true := by rfl'
private def dataFile := (readPair source emitted).get accepted
private def accessorFile := (readPair accessorSource accessorEmitted).get accessorAccepted
example : ProgramCorrect source emitted := program_iff.mp accepted
example : ProgramCorrect accessorSource accessorEmitted := program_iff.mp accessorAccepted

private def data (v : Int) : Descriptor := ⟨.data (.big v) false, true, false⟩
private def methods (g t : Ref) : Descriptor := ⟨.accessor (some g) (some t), false, true⟩

-- Even a nonextensible object can have its existing configurable own
-- accessor changed to data. The operation does not call either hook.
private theorem replaced (v : Int) (s : Heap) (x g t : Ref)
    (before : (s x).own key = some (methods g t)) :
    dataFile.invoke x v g t s =
      some ⟨install s x key (data v), .ok (.ref x), [.define x key (.big v)]⟩ := by
  have ok : Accepts (s x) key (dataFile.request v g t) :=
    (configurable_iff before rfl).mpr (by rfl')
  have result := succeeded .object ok
  rw [before] at result
  exact result

example (v : Int) (s : Heap) (x g t : Ref)
    (before : (s x).own key = some (methods g t))
    (h : Hooks) (receiver value : Val) :
    ∃ after, dataFile.invoke x v g t s =
      some ⟨after, .ok (.ref x), [.define x key (.big v)]⟩ ∧
      ordinaryGet h 1 x key receiver after = some ⟨after, .ok (.big v), []⟩ ∧
      ordinarySet h 1 x key value receiver after = some ⟨after, .ok false, []⟩ ∧
      requireSet (ordinarySet h 1 x key value receiver) after =
        some ⟨after, .error (.error .typeError), []⟩ :=
  ⟨_, replaced v s x g t before, (frame s x key (data v)).readonly h receiver value rfl⟩

private def sample (initial : Descriptor) : Heap
  | 0 => { props := [(key, initial)], extensible := false }
  | 1 => { proto := some 0 }
  | _ => {}

private def beforeData (v : Int) := sample ⟨.data (.big v) false, true, true⟩
private def afterAccessor (v : Int) (g t : Ref) := install (beforeData v) 0 key (methods g t)

example (v : Int) (g t : Ref) :
    accessorFile.invoke 0 v g t (beforeData v) =
      some ⟨afterAccessor v g t, .ok (.bool true), [.define 0 key .undef]⟩ := by rfl'

private def hooks : Hooks := fun _ receiver _ => ret receiver

-- Both inherited calls use the child as receiver. The setter result
-- is ignored, and its single argument is exactly the proposed value.
example (v : Int) (g t : Ref) :
    ordinaryGet hooks 2 1 key (.ref 1) (afterAccessor v g t) =
      some ⟨afterAccessor v g t, .ok (.ref 1), [.call g (.ref 1) []]⟩ :=
  ((frame (beforeData v) 0 key (methods g t)).inherited (y := 1) (by decide) rfl rfl).getter
    (hooks := hooks) (self := .ref 1) rfl rfl 0

example (v n : Int) (g t : Ref) :
    ordinarySet hooks 2 1 key (.big n) (.ref 1) (afterAccessor v g t) =
      some ⟨afterAccessor v g t, .ok true, [.call t (.ref 1) [.big n]]⟩ :=
  ((frame (beforeData v) 0 key (methods g t)).inherited (y := 1) (by decide) rfl rfl).setter_ok
    (hooks := hooks) (self := .ref 1) (v := .big n) (ignored := .ref 1) rfl rfl 0

-- Changing a locked data property into an accessor fails without effects.
example (v : Int) (g t : Ref) :
    accessorFile.invoke 0 v g t (sample (data v)) =
      some ⟨sample (data v), .ok (.bool false), []⟩ := by rfl'

-- Nonextensible and missing admits neither operation. Reflect signals
-- failure normally and Object throws. The prototype is not consulted.
private def missing : Heap
  | 0 => { proto := some 1, extensible := false }
  | 1 => { props := [(key, methods 2 3)] }
  | _ => {}

example (v : Int) (g t : Ref) :
    accessorFile.invoke 0 v g t missing = some ⟨missing, .ok (.bool false), []⟩ := by rfl'

example (v : Int) (g t : Ref) :
    dataFile.invoke 0 v g t missing = some ⟨missing, .error (.error .typeError), []⟩ := by rfl'

-- Defining an own property on a child does not run the inherited setter.
example (v : Int) (g t : Ref) :
    dataFile.invoke 1 v g t (sample (methods g t)) =
      some ⟨install (sample (methods g t)) 1 key (data v), .ok (.ref 1),
        [.define 1 key (.big v)]⟩ := by rfl'

example (v : Int) :
    dataFile.invoke 0 v 2 3 (sample (data v)) =
      some ⟨sample (data v), .ok (.ref 0), [.define 0 key (.big v)]⟩ := by
  have ok : Accepts (sample (data v) 0) key (dataFile.request v 2 3) := by
    rw [Accepts, ← permits_iff]
    exact ⟨by rfl', show (Val.big v).same (.big v) = true from Val.same_iff.mpr rfl⟩
  exact fixed_success .object (old := data v) rfl rfl rfl ok

example : dataFile.invoke 0 7 2 3 (sample (data 8)) =
    some ⟨sample (data 8), .error (.error .typeError), []⟩ := by rfl'

-- Generic attributes preserve a previous descriptor, including callbacks.
-- Omitted methods are distinct from explicitly supplied undefined.
example (g t : Ref) :
    ({ enumerable := some true } : Patch).complete (some (methods g t)) =
      ⟨.accessor (some g) (some t), true, true⟩ := by rfl'
example (g t : Ref) :
    ({ getter := some none } : Patch).complete (some (methods g t)) =
      ⟨.accessor none (some t), false, true⟩ := by rfl'
example : ({} : Patch).complete none = ⟨.data .undef false, false, false⟩ := by rfl'
example (g t : Ref) :
    ({ writable := some true } : Patch).complete (some (methods g t)) =
      ⟨.data .undef true, false, true⟩ := by rfl'
example (s : Heap) (method : Method) :
    method.invoke 0 key { getter := some none, value := some .undef } s =
      some ⟨s, .error (.error .typeError), []⟩ := invalid method rfl

private def js (p : String) :=
  readJS (letters ("export function f(x){return Reflect.defineProperty(x,'value',{" ++ p ++ "});}"))

example : (js "").isSome = true := by rfl'
example : (js "value:-123n,").isSome = true := by rfl'
example : (js "get:undefined").isSome = true := by rfl'
example : (js "get:undefined,value:undefined").isSome = true := by rfl'
example : js "value:01n" = none := by rfl'
example : js "value:0" = none := by rfl'
example : js "value" = none := by rfl'
example : js "value:x" = none := by rfl'
example : js "enumerable:true,enumerable:false" = none := by rfl'
example : js "configurable:1n" = none := by rfl'
example : js "value:1n,,writable:true" = none := by rfl'
example : js "get:nonCallable" = none := by rfl'
example : js "get value(){return 1n;}" = none := by rfl'
example : js "get:42n" = none := by rfl'
example : js "...x" = none := by rfl'
example : js "__proto__:x" = none := by rfl'

private def body (text : String) :=
  readJS (letters ("export function f(x,y){" ++ text ++ "}"))

example : body "return Object.defineProperty(y,'value',{value:y});" = none := by rfl'
example : body "return Object.defineProperty(x,'other',{value:y});" = none := by rfl'
example : body "return Object.defineProperty(x,'value',{value:y});x.value=0n;" = none := by rfl'
example : body "return\nObject.defineProperty(x,'value',{});" = none := by rfl'
example : body "return\rObject.defineProperty(x,'value',{});" = none := by rfl'
example : body "return\r\nObject.defineProperty(x,'value',{});" = none := by rfl'
example : readJS (letters
    "export function f(Object){return Object.defineProperty(Object,'value',{});}") = none := by rfl'
example : readJS (letters
    "export function Reflect(x){return Reflect.defineProperty(x,'value',{});}") = none := by rfl'
example : readJS (letters
    "export function f(x,g,t){return Object.defineProperty(x,'value',{set:g});}") = none := by rfl'
example : readJS source = none := by rfl'
example : readTS emitted = none := by rfl'
example : readPair source (letters
    "export function define(target,value){return Object.defineProperty(target,'value',{
      value,writable:true,enumerable:true,configurable:false});}") = none := by rfl'

private def typed (header : String) :=
  readTS (letters ("interface Cell{value?:bigint;}export function f(" ++ header ++
    "{return Object.defineProperty(x,'value',{});}"))
example : typed "x:Cell):boolean" = none := by rfl'
example : typed "x:Cell,y:number):Cell" = none := by rfl'
example : typed "x:Cell,g:(this:Cell)= >bigint,t:(this:Cell,n:bigint)=>void):Cell" = none := by rfl'
example : typed "x:Cell,g:(this:Cell)=>bigint,t:(this:Cell,n:string)=>void):Cell" = none := by rfl'

end ECMA.Objects.Define.ReadTests
