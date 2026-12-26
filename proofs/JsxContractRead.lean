import JsxComponents

/- A grouped certificate checks a private postcondition immediately
   after every component and the exported renderer's own postcondition.
   The component domain is a fresh ordinary object with one own bigint
   data property, matching the factory's call site. Every implementation
   participates, including components unused by the renderer. -/
namespace ECMA.JSX.Contracts
open Source

structure Check where
  fn : Component
  parameter : Ident
  expected : Formula
  deriving DecidableEq

structure Module (α : Type) where
  renderer : Render α
  privateChecks : List Check
  expected : Formula
  deriving DecidableEq

abbrev File := Module Attributes
abbrev Emitted := Module Argument

inductive Task where
  | component (spec : Check)
  | renderer (name : Ident) (expected : Formula)
  deriving DecidableEq

def Task.name : Task → Ident
  | .component c => c.fn.name
  | .renderer name _ => name

def Module.tasks (m : Module α) : List Task :=
  m.privateChecks.map Task.component ++ [.renderer m.renderer.name m.expected]

def Module.names (m : Module α) := m.tasks.map Task.name

def File.lowered (f : File) : Emitted :=
  ⟨JSX.File.lowered f.renderer, f.privateChecks, f.expected⟩

private def assertion (typed : Bool) : JSX.Reader.Following Check := fun fuel fn raw => do
  let .word kw :: .word name :: .group 40 args :: tail := raw | none
  _root_.guard (kw == letters "function" && !(letters "_ensures").isSuffixOf fn.name &&
    name == fn.name ++ letters "_ensures")
  let [input, result] := args.splitOnP (Item.atCode 44) | none
  let p ← JSX.Reader.componentParam typed false input
  _root_.guard (Effect.Reader.binding p && p != letters "result" &&
    Objects.Post.parameter typed (letters "result") "bigint" result)
  let .group 123 (.word ret :: terms) :: next ← Objects.Locals.Reader.annotation typed "boolean" tail | none
  _root_.guard (ret == letters "return")
  let (expr, [.punct 59]) ← Scalar.parse fuel 1 terms | none
  let .binary .eq left right := expr.ungroup | none
  let .var id := left.ungroup | none
  _root_.guard (id == letters "result")
  let expected ← Objects.Locals.Reader.arithmetic {target := some p} right
  return (⟨fn, p, expected⟩, next)

-- The private assertion evaluates its RHS in a scope with only the
-- parameter object's value slot. The renderer's RHS has only its input.
def independent : Formula → Bool
  | .value => false
  | .input | .lit _ => true
  | .add a b | .sub a b => independent a && independent b
  | .scale _ e => independent e

theorem independent_eval (e : Formula) (ok : independent e = true) (x result : Int) :
    e.eval x result = e.eval x 0 := by
  induction e with
  | input | lit => rfl
  | value => contradiction
  | add _ _ ih jh | sub _ _ ih jh =>
    simp only [independent, Bool.and_eq_true] at ok
    simp only [Objects.Locals.Expr.eval, ih ok.1, jh ok.2]
  | scale _ _ ih =>
    exact congrArg _ (ih ok)

private def assemble (render : Render α) (checks : List Check) : Option (Module α) := do
  let [.equal (.sub .value wanted)] := render.clauses | none
  _root_.guard (independent wanted && !checks.isEmpty && !(letters "_ensures").isSuffixOf render.name)
  return ⟨render, checks, wanted⟩

def readTS (ts : List Nat) : Option File := do
  let (renderer, checks) ← JSX.Reader.sourceWith (assertion true) ts
  assemble renderer checks

def readJS (js : List Nat) : Option Emitted := do
  let (renderer, checks) ← JSX.Reader.emissionWith (assertion false) js
  assemble renderer checks

def File.Valid (f : File) : Prop :=
  f.privateChecks.map Check.fn = f.renderer.components ∧
  f.privateChecks ≠ [] ∧ f.names.Nodup ∧
  f.renderer.root.bound f.renderer.components = true ∧
  wellScoped f.renderer.components f.renderer.layouts = true ∧
  f.renderer.clauses = [.equal (.sub .value f.expected)] ∧ independent f.expected = true

instance (f : File) : Decidable f.Valid := by
  unfold File.Valid
  infer_instance

def Corresponds (ts js : List Nat) (f : File) : Prop :=
  readTS ts = some f ∧ readJS js = some f.lowered ∧ f.Valid

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let g ← readJS js
  if g = f.lowered ∧ f.Valid then some f else none

variable {ts js : List Nat} {f : File}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro ok
    obtain ⟨src, source, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨out, target, checked⟩ := Option.bind_eq_some_iff.mp rest
    split at checked
    · rename_i keep
      cases checked
      exact ⟨source, target.trans (congrArg some keep.1), keep.2⟩
    contradiction
  · rintro ⟨src, dst, ok⟩
    simp [readPair, src, dst, ok]

theorem Corresponds.coverage (h : Corresponds ts js f) :
    f.names = f.renderer.components.map Component.name ++ [f.renderer.name] ∧ f.names.Nodup := by
  refine ⟨?_, h.2.2.2.2.1⟩
  rw [← h.2.2.1]
  simp [Module.names, Module.tasks, List.map_map, Function.comp_def, Task.name]

theorem Corresponds.assertion (h : Corresponds ts js f) (x v : Int) :
    JSX.File.holds f.renderer ⟨x,v⟩ = true ↔ v = f.expected.eval x 0 := by
  obtain ⟨_,_,_,_,_,clauses,ok⟩ := h.2.2
  simp [JSX.File.holds, clauses, Objects.Locals.Clause.eval, Objects.Locals.Expr.eval,
    independent_eval f.expected ok x v, Int.sub_eq_zero]

theorem Corresponds.scoped (h : Corresponds ts js f) :
    wellScoped f.renderer.components f.renderer.layouts = true := h.2.2.2.2.2.2.1

theorem Corresponds.component (h : Corresponds ts js f)
    {b : Layout Attributes} (mem : b ∈ f.renderer.layouts) (x : Int) :
    (b.root.run attributes x).value = .big (b.fn.invoke x) ∧
      (b.lowered.root.run properties x).value = .big (b.fn.invoke x) := by
  obtain ⟨_,_,ok⟩ := wellScoped_member h.scoped mem
  exact Layout.exact ok x

theorem Corresponds.order (h : Corresponds ts js f) (x : Int) :
    (readTS ts).map (fun p => p.renderer.events attributes x) =
    (readJS js).map (fun p => p.renderer.events properties x) := by
  simp [h.1, h.2.1, File.lowered, JSX.File.order]

def Task.invoke (run : Int → α → Writes) (r : Render α) (x : Int) : Task → Evaluation
  | .component c => r.direct run c.fn x
  | .renderer .. => r.evaluate run x

def Module.invoke (m : Module α) (run : Int → α → Writes) (i : Nat) (x : Int) :=
  m.tasks[i]?.map (Task.invoke run m.renderer x)

def executeTS (ts : List Nat) (i : Nat) (x : Int) :=
  (readTS ts).bind (fun p => p.invoke attributes i x)

def executeJS (js : List Nat) (i : Nat) (x : Int) :=
  (readJS js).bind (fun p => p.invoke properties i x)

def Executed (ts js : List Nat) (i : Nat) (x result : Int) :=
  ∃ calls, executeTS ts i x = some ⟨.big result,calls⟩ ∧
    executeJS js i x = some ⟨.big result,calls⟩

theorem Executed.unique {i : Nat} {x a b : Int} (ha : Executed ts js i x a)
    (hb : Executed ts js i x b) : a = b := by
  obtain ⟨_,aRun,_⟩ := ha
  obtain ⟨_,bRun,_⟩ := hb
  have eq := aRun.symm.trans bRun
  cases eq
  rfl

def Task.answer (f : File) (x : Int) : Task → Int
  | .component c => c.fn.invoke x
  | .renderer .. => (JSX.File.observe f.renderer x).result

def Task.wanted (x : Int) : Task → Int
  | .component c => c.expected.eval 0 x
  | .renderer _ e => e.eval x 0

private theorem Task.same (f : File) (q : Task) (x : Int) :
    q.invoke attributes f.renderer x = q.invoke properties f.lowered.renderer x := by
  cases q with
  | component c => exact JSX.File.direct_compile f.renderer c.fn x
  | renderer => exact JSX.File.compile f.renderer x

private theorem Task.returned (f : File) (q : Task) (x : Int) :
    (q.invoke attributes f.renderer x).value = .big (q.answer f x) := by
  cases q with
  | component => rfl
  | renderer => exact JSX.File.executed f.renderer x

theorem Corresponds.executedAt (h : Corresponds ts js f) {i : Nat} {q : Task}
    (at_i : f.tasks[i]? = some q) (x : Int) : Executed ts js i x (q.answer f x) := by
  have same : f.lowered.tasks = f.tasks := rfl
  refine ⟨(q.invoke attributes f.renderer x).calls, ?_⟩
  simp [executeTS, executeJS, h.1, h.2.1, Module.invoke, same, at_i,
    ← q.same f x, ← q.returned f x]

end ECMA.JSX.Contracts
