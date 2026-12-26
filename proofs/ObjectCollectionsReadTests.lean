import ObjectCollectionsWitness

namespace ECMA.Objects.Collections.ReadTests
open Source
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

-- Pinned TypeScript fixtures under objects/ and the emitted ESNext modules.
private def keysTs := letters "interface Bag {
    [key: string | symbol]: bigint;
}

export function keys(obj: Bag): string[] {
    return Object.keys(obj);
}

function keys_ensures(obj: Bag, result: string[]): boolean {
    return Object.keys(obj).length === 0 ? result.length === 0 : result.length > 0;
}
"
private def keysJs := letters "export function keys(obj) {
    return Object.keys(obj);
}
function keys_ensures(obj, result) {
    return Object.keys(obj).length === 0 ? result.length === 0 : result.length > 0;
}
"
example : ProgramCorrect keysTs keysJs := program_iff.mp (by rfl')

private def valuesTs := letters "interface Bag {
    [key: string | symbol]: bigint;
}

export function values(obj: Bag): bigint[] {
    return Object.values(obj);
}

function values_ensures(obj: Bag, result: bigint[]): boolean {
    return result.length === Object.keys(obj).length;
}
"
private def valuesJs := letters "export function values(obj) {
    return Object.values(obj);
}
function values_ensures(obj, result) {
    return result.length === Object.keys(obj).length;
}
"
example : ProgramCorrect valuesTs valuesJs := program_iff.mp (by rfl')

private def entriesTs := letters "interface Bag {
    [key: string | symbol]: bigint;
}

export function entries(obj: Bag): [string, bigint][] {
    return Object.entries(obj);
}

function entries_ensures(obj: Bag, result: [string, bigint][]): boolean {
    return result.length <= Reflect.ownKeys(obj).length;
}
"
private def entriesJs := letters "export function entries(obj) {
    return Object.entries(obj);
}
function entries_ensures(obj, result) {
    return result.length <= Reflect.ownKeys(obj).length;
}
"
example : ProgramCorrect entriesTs entriesJs := program_iff.mp (by rfl')

private def ownKeysTs := letters "interface Bag {
    [key: string | symbol]: bigint;
}

export function ownKeys(obj: Bag): (string | symbol)[] {
    return Reflect.ownKeys(obj);
}

function ownKeys_ensures(obj: Bag, result: (string | symbol)[]): boolean {
    return result.length >= Object.keys(obj).length;
}
"
private def ownKeysJs := letters "export function ownKeys(obj) {
    return Reflect.ownKeys(obj);
}
function ownKeys_ensures(obj, result) {
    return result.length >= Object.keys(obj).length;
}
"
example : ProgramCorrect ownKeysTs ownKeysJs := program_iff.mp (by rfl')

private def inheritedKeysTs := letters "interface Bag {
    [key: string | symbol]: bigint;
}

export function inheritedKeys(obj: Bag): string[] {
    const keys: string[] = [];
    for (const key in obj) {
        keys.push(key);
    }
    return keys;
}

function inheritedKeys_ensures(obj: Bag, result: string[]): boolean {
    return result.length >= Object.keys(obj).length;
}
"
private def inheritedKeysJs := letters "export function inheritedKeys(obj) {
    const keys = [];
    for (const key in obj) {
        keys.push(key);
    }
    return keys;
}
function inheritedKeys_ensures(obj, result) {
    return result.length >= Object.keys(obj).length;
}
"
example : ProgramCorrect inheritedKeysTs inheritedKeysJs := program_iff.mp (by rfl')

private def spreadTs := letters "interface Bag {
    [key: string | symbol]: bigint;
}

export function copy(obj: Bag): Bag {
    return { ...obj };
}

function copy_ensures(obj: Bag, result: Bag): boolean {
    return Reflect.ownKeys(result).length >= Object.keys(obj).length;
}
"
private def spreadJs := letters "export function copy(obj) {
    return { ...obj };
}
function copy_ensures(obj, result) {
    return Reflect.ownKeys(result).length >= Object.keys(obj).length;
}
"
example : ProgramCorrect spreadTs spreadJs := program_iff.mp (by rfl')

private def ownKeysFaultTs := letters "interface Bag {
    [key: string | symbol]: bigint;
}

export function fault(obj: Bag): (string | symbol)[] {
    return Reflect.ownKeys(obj);
}

function fault_ensures(obj: Bag, result: (string | symbol)[]): boolean {
    return result.length === Object.keys(obj).length;
}
"
private def ownKeysFaultJs := letters "export function fault(obj) {
    return Reflect.ownKeys(obj);
}
function fault_ensures(obj, result) {
    return result.length === Object.keys(obj).length;
}
"
private theorem found : (readPair ownKeysFaultTs ownKeysFaultJs).isSome = true := by rfl'
private def fault := (readPair ownKeysFaultTs ownKeysFaultJs).get found
example : fault.counterexample = some ⟨0, 1, 1⟩ := by rfl'
example : check ownKeysFaultTs ownKeysFaultJs = false := by rfl'
example : ¬ProgramCorrect ownKeysFaultTs ownKeysFaultJs := by
  intro correct
  have : check ownKeysFaultTs ownKeysFaultJs = false := by rfl'
  rw [program_iff.mpr correct] at this
  contradiction

private def collectionTs := letters "interface Bag {
    [key: string | symbol]: bigint;
}

export function collect(obj: Bag): string[] {
    return Object.keys(obj);
}
"
private def collectionJs := letters "export function collect(obj) {
    return Object.keys(obj);
}
"
example : ProgramCorrect collectionTs collectionJs := program_iff.mp (by rfl')

-- The wrong equality above fails with a single hidden own string.
private def noHooks : Hooks := fun _ _ _ => unsupported
private def hiddenHeap := Witness.heap .reflect ⟨0, 1, 1⟩
example : fault.invoke noHooks 2 0 hiddenHeap =
    some ⟨hiddenHeap, .ok (.names [.str [104]]), [.keys 0 [.str [104]]]⟩ := by rfl'

private def a : Key := .str [97]
private def b : Key := .str [98]
private def c : Key := .str [99]
private def d : Key := .str [100]

private def cell (v : Int) (shown := true) : Descriptor := ⟨.data (.big v) false, shown, true⟩
private def getter (f : Ref) (shown := true) : Descriptor := ⟨.accessor (some f) none, shown, true⟩
private def fresh (v : Int) : Descriptor := ⟨.data (.big v) true, true, true⟩

private def hierarchy : Heap
  | 0 => { proto := some 1, props := [(b, cell 9), (.index 10, cell 10),
      (a, getter 7 false), (.sym 0, cell 0), (.index 2, cell 2)] }
  | 1 => { props := [(a, cell 91), (b, cell 92), (c, cell 93), (.index 3, cell 3)] }
  | _ => {}

private def plain (op : Op) := (op.run noHooks 2 0 hierarchy).map Finish.result

example : plain .keys = some (.ok (.names [.index 2, .index 10, b])) := by cbv
example : plain .values = some (.ok (.values [.big 2, .big 10, .big 9])) := by cbv
example : plain .entries = some (.ok (.entries
    [(.index 2, .big 2), (.index 10, .big 10), (b, .big 9)])) := by cbv
example : plain .reflect = some (.ok (.names [.index 2, .index 10, b, a, .sym 0])) := by cbv
example : plain .inherited = some (.ok (.names [.index 2, .index 10, b, .index 3, c])) := by cbv
example : plain .spread = some (.ok (.copy [
    (.index 2, fresh 2), (.index 10, fresh 10), (b, fresh 9), (.sym 0, fresh 0)])) := by cbv

-- A getter removes the next key, exposes a hidden key, and adds a key.
-- The remaining snapshot is rechecked. The new key is not visited.
private def changing : Heap
  | 0 => { props := [(a, getter 2), (b, getter 3), (c, cell 0 false), (.sym 0, getter 4)] }
  | _ => {}

private def hooks : Hooks := fun f _ _ =>
  if f == 2 then do
    let _ ← ordinaryDelete 0 b
    let s ← current
    commit 0 ((s 0).define c (cell 7)) (.define 0 c (.big 7))
    let t ← current
    commit 0 ((t 0).define d (cell 8)) (.define 0 d (.big 8))
    ret (.big 1)
  else abrupt (.thrown (.big f))

private def after : Heap :=
  let s := put changing 0 ((changing 0).remove b)
  let t := put s 0 ((s 0).define c (cell 7))
  put t 0 ((t 0).define d (cell 8))
private def trace := [Event.keys 0 [a, b, c, .sym 0], .inspect 0 a, .call 2 (.ref 0) [],
    .delete 0 b, .define 0 c (.big 7), .define 0 d (.big 8), .inspect 0 b, .inspect 0 c]

example : Op.keys.run hooks 1 0 changing = some ⟨changing, .ok (.names [a, b]),
    [.keys 0 [a, b, c, .sym 0], .inspect 0 a, .inspect 0 b, .inspect 0 c]⟩ := by rfl'
example : Op.values.run hooks 1 0 changing =
    some ⟨after, .ok (.values [.big 1, .big 7]), trace⟩ := by rfl'
example : Op.entries.run hooks 1 0 changing =
    some ⟨after, .ok (.entries [(a, .big 1), (c, .big 7)]), trace⟩ := by rfl'
example : Op.spread.run hooks 1 0 changing = some ⟨after, .error (.thrown (.big 4)),
    trace ++ [.inspect 0 (.sym 0), .call 4 (.ref 0) []]⟩ := by rfl'
example : copyExcept hooks 0 [.sym 0] changing =
    some ⟨after, .ok (.copy [(a, fresh 1), (c, fresh 7)]), trace⟩ := by rfl'

private def js (terms : String) := readJS (letters ("export function f(x){" ++ terms ++ "}"))
private def spec (expr : String) :=
  readJS (letters ("export function f(x){return Object.keys(x);}function f_ensures(x,r){return " ++
    expr ++ ";}"))

example : js "return Object.keys(y);" = none := by rfl'
example : js "return Object.keys(x,x);" = none := by rfl'
example : js "return Object.getOwnPropertyNames(x);" = none := by rfl'
example : js "return Reflect.keys(x);" = none := by rfl'
example : js "return { . . .x };" = none := by rfl'
example : js "return { ...x, ...x };" = none := by rfl'
example : js "return Object.entries(x);x.a=0n;" = none := by rfl'
example : js "return\nObject.keys(x);" = none := by rfl'
example : js "return\rReflect.ownKeys(x);" = none := by rfl'
example : js "return\r\n{ ...x };" = none := by rfl'
example : js "const a=[];for(const k of x){a.push(k);}return a;" = none := by rfl'
example : js "const a=[];for(const k in x){a.push(x);}return a;" = none := by rfl'
example : js "const a=[];for(const k in x){a.push(k);}return x;" = none := by rfl'
example : readJS (letters "export function Object(x){return Object.keys(x);}") = none := by rfl'
example : readJS (letters "export function f(Reflect){return Reflect.ownKeys(Reflect);}") = none :=
  by rfl'
example : spec "r.length == 0" = none := by rfl'
example : spec "r.length > = 0" = none := by rfl'
example : spec "r.length >= 1" = none := by rfl'
example : spec "r.length === Object.entries(x).length" = none := by rfl'
example : spec "r.length === Object.keys(r).length" = none := by rfl'
example : spec "r.length === 0 ? true : false" = none := by rfl'
example : readTS collectionJs = none := by rfl'
example : readJS collectionTs = none := by rfl'
example : readPair collectionTs (letters
    "export function collect(obj){return Object.values(obj);}") = none := by rfl'
example : readPair keysTs (letters
    "export function keys(obj){return Object.keys(obj);}") = none := by rfl'
example : readTS (letters "interface Bag{[key:string|symbol]:bigint;}
    export function f(x:Bag):bigint[]{return Object.keys(x);}") = none := by rfl'

end ECMA.Objects.Collections.ReadTests
