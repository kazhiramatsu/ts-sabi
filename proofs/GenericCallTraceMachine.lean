import GenericCallTrace
import GenericCallMachine

/- Relate positions in the source call chain to concrete interpreter
   states. A forwarding call first finds its target, then evaluates the
   one argument, and enters the target with the stack empty. -/
namespace ECMA.GenericCalls.Machine
open ECMA.Assertions (Input)
open ECMA.GenericFunctions (Refinement Within)
open ECMA.Overloads (Body)
open Primitive (Value)

variable {ts js : List Nat} {src : File} {f g : Proc} {p : Program}
  {s t : State} {d e : Declaration} {b : Body} {path : List Declaration}
  {i k n : Nat} {v out : Value} {w : Witness} {fn : Function}

def advance (p : Program) : Nat → State → Option State
  | 0, s => some s
  | n+1, s => (tick p s).bind (advance p n)

theorem advance_step (h : Step p s t) : advance p (n+1) s = advance p n t := by
  simp [advance, h.tick_eq]

theorem advance_run (hit : advance p k s = some t) (fuel : Nat) :
    run p (fuel + k) s = run p fuel t := by
  induction k generalizing s with
  | zero => cases hit; rfl
  | succ n ih =>
    obtain ⟨u, ticked, done⟩ := Option.bind_eq_some_iff.mp hit
    have step := tick_step ticked
    rw [Nat.add_succ, run, step.incomplete, ticked]
    exact ih done

private theorem shape {script : Script} {name : Ident}
    (ok : accepts script f = true) (call : script.code = .call name) :
    f.body = .call name [.var script.input] := by
  rw [accepts, call, Bool.and_eq_true] at ok
  have exactBody := ok.2
  cases view : f.body <;> rw [view] at exactBody <;> try contradiction
  case call target args =>
    cases args with
    | nil => contradiction
    | cons first tail =>
      cases tail with
      | cons => cases first <;> contradiction
      | nil =>
        cases first <;> try contradiction
        case var x =>
          change (target == name && x == script.input) = true at exactBody
          simp only [Bool.and_eq_true, beq_iff_eq] at exactBody
          rw [exactBody.1, exactBody.2]

theorem forward_ticks {script : Script} {name : Ident}
    (ok : accepts script f = true) (call : script.code = .call name)
    (fresh : name ≠ script.input) (found : findProc p [] name = some g) (v : Value) (n : Nat) :
    advance p (n + 5) (start f [v]) = advance p n (start g [v]) := by
  obtain ⟨file, _, _, params, imports⟩ := accepts_info ok
  have outside : (f.enter [v]).locals.lookup name = none := by
    simp [Proc.enter, params, parameters, List.lookup, beq_eq_false_iff_ne.mpr fresh]
  have resolved : resolve p (f.enter [v]).file (f.enter [v]).imports name = some g := by
    simp [resolve, Proc.enter, file, imports, found]
  have arg : (f.enter [v]).locals.lookup script.input = some v := by
    simp [Proc.enter, params, parameters]
  rw [start, shape ok call, advance_step (Step.callee outside resolved), advance_step Step.nextArg,
    advance_step (Step.variableValue arg), advance_step Step.saveArg, advance_step Step.call]
  rfl

structure EntryAt (src : File) (p : Program) (i : Nat) (d : Declaration) (f : Proc) : Prop where
  source : src.declarations[i]? = some d
  slot : p[i]? = some f
  found : findProc p [] d.script.name = some f
  checked : accepts d.script f = true

theorem Bridge.locate (bridge : Bridge js src.scripts p)
    (pos : src.declarations[i]? = some d) : ∃ f, EntryAt src p i d f := by
  have slot : src.scripts[i]? = some d.script := by simp [File.scripts, pos]
  obtain ⟨f, atF, found, checked⟩ := bridge.entry slot
  obtain ⟨file, _, key, _⟩ := accepts_info checked
  rw [file, key] at found
  exact ⟨_, pos, atF, found, checked⟩

theorem Bridge.atStep (bridge : Bridge js src.scripts p)
    (r : Route src.declarations b d path) (first : EntryAt src p i d f)
    (pos : path[k]? = some e) :
    ∃ j g, EntryAt src p j e g ∧
      ∀ v, advance p (5 * k) (start f [v]) = some (start g [v]) := by
  induction r generalizing i k f with
  | direct _ _ =>
    cases k with
    | zero => cases pos; exact ⟨i, f, first, fun _ => rfl⟩
    | succ k => simp at pos
  | @call caller next rest _ edge fresh tail ih =>
    cases k with
    | zero => cases pos; exact ⟨i, f, first, fun _ => rfl⟩
    | succ k =>
      obtain ⟨j, slot⟩ := List.mem_iff_getElem?.mp tail.member
      obtain ⟨g, target⟩ := bridge.locate slot
      obtain ⟨l, h, entered, later⟩ := ih (k := k) target pos
      refine ⟨l, h, entered, fun v => ?_⟩
      rw [Nat.mul_succ, forward_ticks first.checked edge fresh target.found, later]

-- The source positions are also machine states of the original caller.
-- Each one is itself an isolated invocation with the same final value.
structure History (ts js : List Nat) (src : File) (p : Program) (i : Nat) (v out : Value) : Prop where
  attached : Attached ts js src p
  paired : PairedTraceAt ts js src i (.prim v) (.prim out)
  entries : ∃ d f, EntryAt src p i d f ∧
    ∀ k e, (src.trace i)[k]? = some e → ∃ j g, EntryAt src p j e g ∧
      advance p (5 * k) (start f [v]) = some (start g [v]) ∧
      Execution ts js p j e.script.name v out

theorem Attached.traced (a : Attached ts js src p)
    (trace : PairedTraceAt ts js src i (.prim v) (.prim out)) : History ts js src p i v out := by
  obtain ⟨_, atIndex⟩ := trace.complete
  obtain ⟨d, slot, _, route⟩ := atIndex.path
  obtain ⟨f, entry⟩ := a.bridge.locate slot
  refine ⟨a, trace, d, f, entry, ?_⟩
  intro k e pos
  obtain ⟨j, g, visit, step⟩ := a.bridge.atStep route entry pos
  obtain ⟨typed, emitted⟩ := trace.invocations e (List.mem_of_getElem? pos)
  have ran : Exports p [] e.script.name [v] (.ok out) :=
    a.bridge.exports.mpr ⟨_, rfl, emitted⟩
  refine ⟨j, g, visit, step v, typed, emitted, ran, ?_⟩
  obtain ⟨h, find, _, red⟩ := ran
  obtain rfl := Option.some.inj (find.symm.trans visit.found)
  obtain ⟨file, _, name, _⟩ := accepts_info visit.checked
  exact a.bridge.certified.always.mpr ⟨_, visit.slot, by rw [file, name, visit.found], red⟩

def TracedReplayAt (ts js : List Nat) (src : File) (p : Program) (i : Nat) (w : Witness) :=
  ReplaysAt ts js src p i w ∧ ∃ v, w.value = .prim v ∧
    History ts js src p i v (Overloads.Machine.value v w.returned)

theorem Attached.traceReplaysAt (a : Attached ts js src p) (hit : src.verdicts[i]? = some (some w))
    (input : ∃ v, w.value = .prim v) : TracedReplayAt ts js src p i w := by
  refine ⟨a.replaysAt hit input, ?_⟩
  obtain ⟨v, atV⟩ := input
  have trace := (a.pair.exposesAt hit).traced
  rw [atV, ← Overloads.Machine.value_exact] at trace
  exact ⟨v, atV, a.traced trace⟩

theorem Attached.traceReturnsAt (a : Attached ts js src p) (pos : src.functions[i]? = some fn)
    (ok : src.verdicts[i]? = some none) (t : Refinement) (bound : Within fn.upper t)
    (typed : fn.argument.Accepts t (.prim v)) :
    ∃ y, History ts js src p i v y ∧ fn.result.Accepts t (.prim y) := by
  obtain ⟨trace, ret⟩ := (a.pair.correctAt ok).traced pos t bound typed
  rw [← Overloads.Machine.result_exact] at trace ret
  exact ⟨_, a.traced trace, ret⟩

end ECMA.GenericCalls.Machine
