import ObjectProxyRead

/- Explicit specifications for the strict Proxy operation in
   ObjectProxyRead. The getter reads y, the setter adds or subtracts
   the supplied bigint and tests it against zero (or returns a Boolean).
   Descriptor flags are independent of the Cell interface. -/
namespace ECMA.Objects.Proxy.SourceProgram.Spec

inductive Change where
  | add | sub
  deriving DecidableEq

def Change.expression : Change → Expr
  | .add => .binary .add .y .input
  | .sub => .binary .sub .y .input

def Change.apply : Change → Int → Int → Int
  | .add => (· + ·)
  | .sub => (· - ·)

inductive Test where
  | constant (ok : Bool)
  | zero (equal : Bool)
  deriving DecidableEq

def Test.verdict : Test → Verdict
  | .constant ok => .constant ok
  | .zero eq => .compare eq .input (.literal 0)

def Test.accepts (zero : Bool) : Test → Bool
  | .constant ok => ok
  | .zero eq => zero == eq

structure Observation where
  beforeX : Int
  beforeY : Int
  input : Int
  frozenX : Bool
  writableY : Bool
  afterX : Int
  afterY : Int
  result : Option Int
  calls : String
  deriving DecidableEq, Repr

-- The extended predicate observes TypeError as undefined. A successful
-- getter always returns a bigint, so these observations are disjoint.
private def completion : Except Abrupt Val → Option (Option Int)
  | .ok (.prim (.big n)) => some (some n)
  | .error (.error .typeError) => some none
  | _ => none

private def trap (a : Places) : Event → Option String
  | .call fn _ _ =>
    if fn = a.setterRef then some "set" else if fn = a.getterRef then some "get" else some "unknown"
  | _ => none

def frozen (c : Cell) := !(c.x.writable || c.x.configurable)

def extract (a : Places) (c : Cell) (v : Int) (out : Finish Val) : Option Observation := do
  let after ← layout (out.heap a.target)
  let result ← completion out.result
  return ⟨c.x.value, c.y.value, v, frozen c, c.y.writable, after.x.value, after.y.value,
    result, String.intercalate "," (out.events.filterMap (trap a))⟩

inductive Atom where
  | constant (b : Bool)
  | frozenX | writableY | zero | setSame | getSame
  | xKept | yKept | yChanged (op : Change)
  | missing | returnsX | returnsY | log (both : Bool)
  deriving DecidableEq

def Atom.eval (op : Change) (o : Observation) : Atom → Bool
  | .constant b => b
  | .frozenX => o.frozenX
  | .writableY => o.writableY
  | .zero => o.input == 0
  | .setSame => o.input == o.beforeX
  | .getSame => op.apply o.beforeY o.input == o.beforeX
  | .xKept => o.afterX == o.beforeX
  | .yKept => o.afterY == o.beforeY
  | .yChanged sign => o.afterY == sign.apply o.beforeY o.input
  | .missing => o.result.isNone
  | .returnsX => o.result == some o.afterX
  | .returnsY => o.result == some o.afterY
  | .log both => o.calls == if both then "set,get" else "set"

inductive Predicate where
  | atom (a : Atom)
  | neg (arg : Predicate)
  | conj (left right : Predicate)
  | disj (left right : Predicate)
  | branch (guard yes no : Predicate)
  deriving DecidableEq

def Predicate.eval (atom : Atom → Bool) : Predicate → Bool
  | .atom a => atom a
  | .neg e => !(e.eval atom)
  | .conj a b => a.eval atom && b.eval atom
  | .disj a b => a.eval atom || b.eval atom
  | .branch g a b => if g.eval atom then a.eval atom else b.eval atom

structure File where
  program : SourceProgram.File
  change : Change
  test : Test
  post : Predicate
  get : program.getter.value = .y
  set : program.setter.write = change.expression
  verdict : program.setter.verdict = test.verdict
  deriving DecidableEq

def File.name (f : File) := f.program.name
def File.holds (f : File) (o : Observation) := f.post.eval (Atom.eval f.change o)

-- A call is characterized by two descriptor bits and three arithmetic
-- equalities. They determine whether the handler can write, whether
-- [[Set]] accepts its verdict, and whether [[Get]] permits the answer.
structure Pattern where
  frozenX : Bool
  writableY : Bool
  zero : Bool
  setSame : Bool
  getSame : Bool
  deriving DecidableEq

def pattern (op : Change) (c : Cell) (v : Int) : Pattern :=
  ⟨frozen c, c.y.writable, v == 0, v == c.x.value, op.apply c.y.value v == c.x.value⟩

def Pattern.allowed (p : Pattern) (test : Test) :=
  test.accepts p.zero && (!p.frozenX || p.setSame)

def Pattern.read (p : Pattern) (test : Test) := p.writableY && p.allowed test

def Pattern.success (p : Pattern) (test : Test) :=
  p.read test && (!p.frozenX || p.getSame)

def File.observe (f : File) (c : Cell) (v : Int) : Observation :=
  let p := pattern f.change c v
  let next := f.change.apply c.y.value v
  ⟨c.x.value, c.y.value, v, p.frozenX, p.writableY, c.x.value,
    if p.writableY then next else c.y.value,
    if p.success f.test then some next else none, if p.read f.test then "set,get" else "set"⟩

variable {s : Heap} {a : Places} {c : Cell}

theorem File.written (f : File) (c : Cell) (v : Int) :
    f.program.written c v = c.update (f.change.apply c.y.value v) := by
  rw [SourceProgram.File.written, f.set]
  cases f.change <;> rfl

theorem File.allowed (f : File) (c : Cell) (v : Int) :
    f.program.allowed c v = (pattern f.change c v).allowed f.test := by
  rw [SourceProgram.File.allowed, f.verdict]
  cases f.test <;> simp [Test.verdict, Verdict.eval, Expr.eval, Pattern.allowed, pattern,
    Test.accepts, Field.permits, frozen]

theorem File.returned (f : File) (s : Heap) (a : Places) (c : Cell) (v : Int) :
    completion (f.program.outcome s a c v).result =
      some (if (pattern f.change c v).success f.test then some (f.change.apply c.y.value v) else none) := by
  rw [f.program.result, f.get, f.written, f.allowed]
  simp [Expr.eval, Cell.update, Field.permits, Pattern.success, Pattern.read, pattern, frozen]
  split <;> rfl

theorem File.trace (f : File) (s : Heap) (a : Places) (c : Cell) (v : Int) :
    String.intercalate "," ((f.program.outcome s a c v).events.filterMap (trap a)) =
      if (pattern f.change c v).read f.test then "set,get" else "set" := by
  have distinct : a.getterRef ≠ a.setterRef := by simp [Places.getterRef, Places.setterRef]
  unfold SourceProgram.File.outcome
  rw [f.allowed]
  cases writable : c.y.writable <;> cases yes : (pattern f.change c v).allowed f.test <;>
    simp only [Pattern.read, yes, failure, Bool.false_eq_true, ↓reduceIte, Places.setCall,
      Places.getCall, List.filterMap_cons, trap] <;>
    simp [pattern, writable, distinct, List.filterMap, trap] <;> rfl

theorem File.observed (f : File) (ok : Admitted s a c) (v : Int) :
    extract a c v (f.program.outcome s a c v) = some (f.observe c v) := by
  rw [extract, layout_iff.mpr (f.program.values ok v), f.returned, f.written]
  simp only [Option.bind_eq_bind, Option.bind_some, f.trace, observe]
  cases writable : c.y.writable <;> simp [pattern, writable, Cell.update]

def Pattern.atom (p : Pattern) (op : Change) (test : Test) : Atom → Bool
  | .constant b => b
  | .frozenX => p.frozenX
  | .writableY => p.writableY
  | .zero => p.zero
  | .setSame => p.setSame
  | .getSame => p.getSame
  | .xKept => true
  | .yKept => !p.writableY || p.zero
  | .yChanged sign => p.zero || (p.writableY && op == sign)
  | .missing => !p.success test
  | .returnsX => p.success test && p.getSame
  | .returnsY => p.success test
  | .log both => p.read test == both

private theorem kept (w : Bool) (op : Change) (y v : Int) :
    ((if w then op.apply y v else y) == y) = (!w || v == 0) := by
  apply Bool.eq_iff_iff.mpr
  cases w <;> cases op <;> simp [Change.apply] <;> omega

private theorem changed (w : Bool) (op other : Change) (y v : Int) :
    ((if w then op.apply y v else y) == other.apply y v) = (v == 0 || (w && op == other)) := by
  apply Bool.eq_iff_iff.mpr
  cases w <;> cases op <;> cases other <;> simp [Change.apply] <;> omega

theorem File.atom (f : File) (c : Cell) (v : Int) (a : Atom) :
    a.eval f.change (f.observe c v) = (pattern f.change c v).atom f.change f.test a := by
  cases a with
  | constant | frozenX | writableY | zero | setSame | getSame => rfl
  | yKept => exact kept c.y.writable f.change c.y.value v
  | yChanged other => exact changed c.y.writable f.change other c.y.value v
  | xKept => simp [Atom.eval, observe, Pattern.atom]
  | missing | returnsX =>
    simp only [Atom.eval, observe, Pattern.atom]
    cases (pattern f.change c v).success f.test <;> rfl
  | returnsY =>
    cases good : (pattern f.change c v).success f.test with
    | false => simp [Atom.eval, observe, Pattern.atom, good]
    | true =>
      have yes := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).1
      simp [Atom.eval, observe, Pattern.atom, good, yes]
  | log both =>
    simp only [Atom.eval, observe, Pattern.atom]
    cases (pattern f.change c v).read f.test <;> cases both <;> rfl'

theorem File.abstracted (f : File) (c : Cell) (v : Int) :
    f.holds (f.observe c v) =
      f.post.eval ((pattern f.change c v).atom f.change f.test) := by
  rw [holds, funext (f.atom c v)]

-- Independent representatives for every combination. Solve for x
-- given the set equality and for y given the getter equality.
def Pattern.input (p : Pattern) : Int := if p.zero then 0 else 1

def Pattern.cell (p : Pattern) (op : Change) : Cell :=
  let x := if p.setSame then p.input else p.input + 1
  let next := if p.getSame then x else x + 1
  let y := match op with
    | .add => next - p.input
    | .sub => next + p.input
  ⟨⟨x, !p.frozenX, true, !p.frozenX⟩, ⟨y, p.writableY, true, true⟩⟩

theorem Pattern.recover (p : Pattern) (op : Change) :
    pattern op (p.cell op) p.input = p := by
  obtain ⟨fixed, w, zero, set, get⟩ := p
  cases op <;> cases zero <;> cases set <;> cases get <;>
    simp [pattern, cell, input, frozen, Change.apply]

def patterns : List Pattern :=
  [false, true].flatMap fun frozen =>
    [false, true].flatMap fun writable =>
      [false, true].flatMap fun zero =>
        [false, true].flatMap fun sameSet =>
          [false, true].map fun sameGet => ⟨frozen, writable, zero, sameSet, sameGet⟩

theorem Pattern.covered (p : Pattern) : p ∈ patterns := by
  have mem (b : Bool) : b ∈ [false, true] := by cases b <;> simp
  exact List.mem_flatMap.mpr ⟨_, mem p.frozenX, List.mem_flatMap.mpr ⟨_, mem p.writableY,
    List.mem_flatMap.mpr ⟨_, mem p.zero, List.mem_flatMap.mpr ⟨_, mem p.setSame,
      List.mem_map.mpr ⟨_, mem p.getSame, rfl⟩⟩⟩⟩⟩

def File.bad (f : File) (p : Pattern) :=
  !(f.post.eval (p.atom f.change f.test))

def File.counterexample (f : File) : Option Observation := do
  let p ← patterns.find? f.bad
  return f.observe (p.cell f.change) p.input

def File.verify (f : File) := (patterns.find? f.bad).isNone

theorem File.verify_iff (f : File) :
    f.verify = true ↔ ∀ c v, f.holds (f.observe c v) = true := by
  simp only [verify, Option.isNone_iff_eq_none, List.find?_eq_none, bad, Bool.not_eq_true',
    Bool.not_eq_false]
  constructor
  · intro all c v
    rw [abstracted]
    exact all _ (Pattern.covered _)
  · intro all p _
    have ok := all (p.cell f.change) p.input
    rw [abstracted, Pattern.recover] at ok
    exact ok

def Observation.cell (o : Observation) : Cell :=
  ⟨⟨o.beforeX, !o.frozenX, true, !o.frozenX⟩, ⟨o.beforeY, o.writableY, true, true⟩⟩

private theorem cell_roundtrip (f : File) (p : Pattern) :
    (f.observe (p.cell f.change) p.input).cell = p.cell f.change := by
  simp [Observation.cell, File.observe, Pattern.cell, pattern, frozen]

theorem File.counterexample_correct {f : File} {o : Observation}
    (hit : f.counterexample = some o) :
    o = f.observe o.cell o.input ∧ f.holds o = false := by
  obtain ⟨p, found, eq⟩ := Option.bind_eq_some_iff.mp hit
  cases eq
  constructor
  · rw [cell_roundtrip]; rfl
  · rw [abstracted, Pattern.recover]
    simpa [bad] using List.find?_some found

end ECMA.Objects.Proxy.SourceProgram.Spec
