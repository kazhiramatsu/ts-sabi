import ObjectAssignLaws
import ObjectPrototype
import ObjectClass

/- Kernel-reduced examples with potentially aliased references. All
   payloads in the two assignment scenarios are arbitrary BigInts. -/
namespace ECMA.Objects.AssignTests

def a : Key := .str [97]
def b : Key := .str [98]
def c : Key := .str [99]
def mark : Key := .str [109]
def data (n : Int) : Descriptor := { kind := .data (.big n) true }

-- The source is object 0. Object 1 inherits a setter from 2. Getter 3
-- reads the second source property, and setter 4 records its argument
-- on the original receiver and throws that same argument.
def initial (n : Int) : Heap
  | 0 => { props := [(a, data n), (b, { kind := .accessor (some 3) none }), (c, data 9)] }
  | 1 => { proto := some 2 }
  | 2 => { props := [(b, { kind := .accessor none (some 4) })] }
  | _ => {}

def callbacks (v : Int) : Hooks
  | 3, .ref 0, [] => ret (.big v)
  | 4, .ref receiver, [arg] => do
    requireSet (writeData (.ref receiver) mark arg)
    abrupt (.thrown arg)
  | _, _, _ => unsupported

def afterThrow (n v : Int) : Heap :=
  put (put (initial n) 1 { proto := some 2, props := [(a, data n)] }) 1
    { proto := some 2, props := [(a, data n), (mark, data v)] }

theorem setter_interrupted (n v : Int) (more : List Val) :
    objectAssign (ordinary (callbacks v) 2) 1 (.ref 0 :: more) (initial n) =
      some ⟨afterThrow n v, .error (.thrown (.big v)), [
        .keys 0 [a, b, c], .inspect 0 a, .define 1 a (.big n),
        .inspect 0 b, .call 3 (.ref 0) [], .call 4 (.ref 1) [.big v], .define 1 mark (.big v)
      ]⟩ := by rfl'

theorem committed (n v : Int) :
    (afterThrow n v 1).own a = some (data n) ∧ (afterThrow n v 1).own b = none ∧
    (afterThrow n v 1).own c = none ∧ (afterThrow n v 1).own mark = some (data v) ∧
    afterThrow n v 2 = initial n 2 := by exact ⟨rfl, rfl, rfl, rfl, rfl⟩

def deleting : Heap
  | 0 => { props := [(a, { kind := .accessor (some 3) none }), (b, data 2)] }
  | _ => {}

-- The getter removes b and adds c. The key snapshot still contains b.
def editDuringRead (n : Int) : Hooks
  | 3, .ref x, [] => do
    requireSet (ordinaryDelete x b)
    requireSet (writeData (.ref x) c (.big 3))
    ret (.big n)
  | _, _, _ => unsupported

def afterEdit (n : Int) : Heap :=
  let removed := put deleting 0 ((deleting 0).remove b)
  let added := put removed 0 ((removed 0).define c (data 3))
  put added 1 { props := [(a, data n)] }

theorem live_descriptor (n : Int) :
    objectAssign (ordinary (editDuringRead n) 1) 1 [.prim .null, .ref 0, .undef] deleting =
      some ⟨afterEdit n, .ok (.ref 1), [
        .keys 0 [a,b], .inspect 0 a, .call 3 (.ref 0) [], .delete 0 b,
        .define 0 c (.big 3), .define 1 a (.big n), .inspect 0 b
      ]⟩ := by rfl'

example : orderKeys [.sym 7, c, .str [48,49], .index 4, .sym 0, .index 2, .index 4294967295,
    .index 0, a, .index 4294967294] =
    [.index 0, .index 2, .index 4, .index 4294967294, c, .str [48,49], .index 4294967295,
      a, .sym 7, .sym 0] := by cbv

-- A private field on the receiver is not a property of its prototype.
def base : Heap
  | 0 => { props := [(a, data 7)] }
  | 1 => { proto := some 0, privates := [(5, .field (.big 23))] }
  | 2 => { props := [(a, data 11)], privates := [(6, .field (.big 12))] }
  | _ => {}

def changed := reparent base 1 (some 2)

example : objectSetPrototypeOf 1 1 (some 2) base =
    some ⟨changed, .ok (.ref 1), [.prototype 1 (some 2)]⟩ := by rfl'

example (h : Hooks) :
    ordinaryGet h 2 1 a (.ref 1) base = some ⟨base, .ok (.big 7), []⟩ ∧
    ordinaryGet h 2 1 a (.ref 1) changed = some ⟨changed, .ok (.big 11), []⟩ ∧
    privateGet h (.ref 1) 5 changed = some ⟨changed, .ok (.big 23), []⟩ ∧
    privateGet h (.ref 1) 6 changed = some ⟨changed, .error (.error .typeError), []⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

example : objectSetPrototypeOf 2 0 (some 1) base =
    some ⟨base, .error (.error .typeError), []⟩ := by rfl'

example : ordinarySetPrototypeOf 1 0 (some 1) base = none := by rfl'

end ECMA.Objects.AssignTests
