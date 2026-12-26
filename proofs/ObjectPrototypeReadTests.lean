import ObjectPrototypeRead

/- Snapshots of proofs/objects/prototype.ts and its ESNext emission. -/
namespace ECMA.Objects.Prototypes.ReadTests
open Source
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def source := letters
  "interface Cell {
    value?: bigint;
}

export function adopt(item: Cell, parent: Cell | null): bigint | undefined {
    Object.setPrototypeOf(item, parent);
    return item.value;
}

export function attempt(item: Cell, parent: Cell | null): boolean {
    return Reflect.setPrototypeOf(item, parent);
}
"
def emitted := letters
  "export function adopt(item, parent) {
    Object.setPrototypeOf(item, parent);
    return item.value;
}
export function attempt(item, parent) {
    return Reflect.setPrototypeOf(item, parent);
}
"

def adopt : Decl := ⟨letters "adopt", letters "item", letters "parent", .read⟩
def attempt : Decl := ⟨letters "attempt", letters "item", letters "parent", .reflect⟩
def methods : File := ⟨adopt, [attempt]⟩

theorem matched : Corresponds source emitted methods := ⟨by rfl', by rfl'⟩
theorem certified : ProgramCorrect source emitted := matched.correct
theorem checked : readPair source emitted = some methods := readPair_iff.mpr matched

def fromText : File := (readTS source).get (by rfl')
theorem from_text : Corresponds source emitted fromText := ⟨by rfl', by rfl'⟩

theorem read_member : adopt ∈ methods.all := by simp [methods, File.all]
theorem reflect_member : attempt ∈ methods.all := by simp [methods, File.all]

variable {s : Heap} {x : Ref} {p : Option Ref} {n fuel : Nat}

-- Applies to a direct alias and to a descendant at any finite depth.
-- Neither branch should attempt a value lookup on a rejected change.
theorem cycle (h : Hooks) (valid : Acyclic s) (loop : Reach s x p)
    (path : Depth s p n) (enough : n ≤ fuel) :
    runFile (readJS emitted) adopt.name h fuel x p s =
      some ⟨s, .error (.error .typeError), []⟩ ∧
    runFile (readJS emitted) attempt.name h fuel x p s =
      some ⟨s, .ok (.bool false), []⟩ := by
  have different : (s x).proto ≠ p := fun eq => valid x (eq.symm ▸ loop)
  have refused : Change s x p s false [] := by
    cases ext : (s x).extensible
    · exact .locked different ext
    · exact .cycle different ext loop
  exact ⟨(matched.execute read_member (.denied refused) path enough).2,
         (matched.execute reflect_member (.reflect refused) path enough).2⟩

theorem self (h : Hooks) (valid : Acyclic s) (path : Depth s (some x) n) :
    runFile (readJS emitted) adopt.name h n x (some x) s =
      some ⟨s, .error (.error .typeError), []⟩ ∧
    runFile (readJS emitted) attempt.name h n x (some x) s =
      some ⟨s, .ok (.bool false), []⟩ :=
  cycle h valid .here path (Nat.le_refl _)

theorem unchanged (h : Hooks) (same : (s x).proto = p)
    (path : Depth s p n) (enough : n ≤ fuel) :
    runFile (readJS emitted) attempt.name h fuel x p s = some ⟨s, .ok (.bool true), []⟩ :=
  (matched.execute reflect_member (.reflect (.same same)) path enough).2

theorem locked (h : Hooks) (diff : (s x).proto ≠ p) (sealed : (s x).extensible = false)
    (path : Depth s p n) (enough : n ≤ fuel) :
    runFile (readJS emitted) adopt.name h fuel x p s =
      some ⟨s, .error (.error .typeError), []⟩ ∧
    runFile (readJS emitted) attempt.name h fuel x p s =
      some ⟨s, .ok (.bool false), []⟩ :=
  ⟨(matched.execute read_member (.denied (.locked diff sealed)) path enough).2,
   (matched.execute reflect_member (.reflect (.locked diff sealed)) path enough).2⟩

theorem clear (h : Hooks) (diff : (s x).proto ≠ none) (ext : (s x).extensible)
    (missing : (s x).own key = none) :
    runFile (readJS emitted) adopt.name h 0 x none s =
      some ⟨reparent s x none, .ok .undef, [.prototype x none]⟩ := by
  have moved := Change.moved diff ext (by intro bad; cases bad)
  have gone : (reparent s x none x).own key = none := by simpa [reparent, Obj.own] using missing
  exact (matched.execute read_member (.missing moved (.missing gone parent_here))
    .root (Nat.le_refl _)).2

theorem inherited (h : Hooks) {value : Int} {count : Nat}
    (diff : (s x).proto ≠ p) (ext : (s x).extensible) (safe : ¬Reach s x p)
    (path : Depth s p n) (enough : n ≤ fuel)
    (route : Resolves (reparent s x p) key x count
      (some ⟨.data (.big value) false, false, false⟩)) :
    runFile (readJS emitted) adopt.name h fuel x p s =
      some ⟨reparent s x p, .ok (.big value), [.prototype x p]⟩ :=
  (matched.execute read_member (.data (.moved diff ext safe) route) path enough).2

private def noHooks : Hooks := fun _ _ _ => unsupported
private def marker := Key.str [109]
private def getter : Descriptor := ⟨.accessor (some 4) none, false, false⟩

private def chain (desc : Descriptor) : Heap
  | 0 => { proto := some 1 }
  | 1 => { props := [(key, ⟨.data (.big (-1)) true, true, true⟩)] }
  | 2 => { proto := some 3 }
  | 3 => { props := [(key, desc)] }
  | _ => {}

-- An inherited non-enumerable, non-writable property can still be read.
theorem grandparent (value : Int) :
    let start := chain ⟨.data (.big value) false, false, false⟩
    runFile (readJS emitted) adopt.name noHooks 2 0 (some 2) start =
      some ⟨reparent start 0 (some 2), .ok (.big value), [.prototype 0 (some 2)]⟩ := by
  rw [matched.2]
  rfl'

-- No hook is provided. A shadowing own property must suppress the getter.
theorem shadowed (value : Int) :
    let start := put (chain getter) 0 { props := [(key, ⟨.data (.big value) true, true, true⟩)] }
    runFile (readJS emitted) adopt.name noHooks 2 0 (some 2) start =
      some ⟨reparent start 0 (some 2), .ok (.big value), [.prototype 0 (some 2)]⟩ := by
  rw [matched.2]
  rfl'

private def throwing (value : Int) : Hooks
  | 4, receiver, [] => do
    requireSet (writeData receiver marker (.big value))
    abrupt (.thrown (.big value))
  | _, _, _ => unsupported

-- The getter runs on the child. Both the changed parent and the getter's
-- own write remain committed on abrupt completion.
theorem getter_throws (v : Int) :
    runFile (readJS emitted) adopt.name (throwing v) 2 0 (some 2) (chain getter) =
      some ⟨put (reparent (chain getter) 0 (some 2)) 0
        { proto := some 2, props := [(marker, ⟨.data (.big v) true, true, true⟩)] },
        .error (.thrown (.big v)), [.prototype 0 (some 2), .call 4 (.ref 0) [],
          .define 0 marker (.big v)]⟩ := by
  rw [matched.2]
  rfl'

theorem reflect_skips_getter (v : Int) :
    runFile (readJS emitted) attempt.name (throwing v) 2 0 (some 2) (chain getter) =
      some ⟨reparent (chain getter) 0 (some 2), .ok (.bool true), [.prototype 0 (some 2)]⟩ := by
  rw [matched.2]
  rfl'

example : runFile (readJS emitted) adopt.name noHooks 1 0 (some 2) (chain getter) = none := by
  rw [matched.2]
  rfl'

private def js (body : String) := letters ("export function adopt(item, parent) { " ++ body ++ " }")
private def strict := js "Object.setPrototypeOf(item, parent); return item.value;"
private def reflect := js "return Reflect.setPrototypeOf(item, parent);"

theorem changed : ¬ProgramCorrect source (reflect ++ letters
    "export function attempt(item, parent) { return Reflect.setPrototypeOf(item, parent); }") := by
  rintro ⟨f, ⟨ts, target⟩, _⟩
  obtain rfl := Option.some.inj (ts.symm.trans matched.1)
  have altered : readJS (reflect ++ letters
    "export function attempt(item, parent) { return Reflect.setPrototypeOf(item, parent); }") ≠
      some methods := by decide +kernel
  exact altered target

example : readTS emitted = none := by rfl'
example : readJS source = none := by rfl'
example : readJS (strict ++ reflect) = none := by rfl'
example : readJS (emitted ++ letters "other();") = none := by rfl'
example : readJS (letters "export function f(x,x){return Reflect.setPrototypeOf(x,x);}") = none :=
  by rfl'
example : readJS (letters "export function Object(a,b){return Reflect.setPrototypeOf(a,b);}") =
    none := by rfl'
example : readJS (letters "export function f(a,Reflect){return Reflect.setPrototypeOf(a,Reflect);}") =
    none := by rfl'
example : readJS (js "Object.setPrototypeOf(parent, item); return item.value;") = none := by rfl'
example : readJS (js "Object.setPrototypeOf(item, parent); return parent.value;") = none := by rfl'
example : readJS (js "Reflect.setPrototypeOf(item, parent); return item.value;") = none := by rfl'
example : readJS (js "return Object.setPrototypeOf(item, parent);") = none := by rfl'
example : readJS (js "return Reflect.setPrototypeOf(item, other);") = none := by rfl'
example : readJS (js "return\nReflect.setPrototypeOf(item, parent);") = none := by rfl'
example : readJS (js "Object.setPrototypeOf(item, parent); return\ritem.value;") = none := by rfl'
example : readJS (js "Object.setPrototypeOf(item, parent); return\r\nitem.value;") = none := by rfl'
example : readTS (letters "interface Cell { value?: number; }
  export function trySet(o: Cell, p: Cell | null): boolean { return Reflect.setPrototypeOf(o,p); }") =
    none := by rfl'
example : readTS (letters "interface Cell { value?: bigint; }
  export function trySet(o: Cell, p: Cell | null): bigint { return Reflect.setPrototypeOf(o,p); }") =
    none := by rfl'

end ECMA.Objects.Prototypes.ReadTests
