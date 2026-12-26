import GenericCallRead
import GenericFunctionExpr
import EcmaPureContract

/- Decode each original call target from ECMA.read. A wrapper resolves
   a procedure in its own lexical module and evaluates its argument on
   the small-step machine. Only the terminal expression uses the unary
   symbolic theorem. The actual machine program retains all wrappers. -/
namespace ECMA.GenericCalls.Machine
open ECMA.Assertions (Input)
open ECMA.GenericFunctions (Refinement Within)
open ECMA.Overloads.Machine (result result_exact)
open Primitive (Value)

private def callShape (name x : Ident) : Expr → Bool
  | .call target [.var y] => target == name && y == x
  | _ => false

private theorem callShape_ok {e : Expr} {name x : Ident} (shape : callShape name x e = true) :
    e = .call name [.var x] := by
  unfold callShape at shape
  split at shape <;> simp_all

def accepts (s : Script) (f : Proc) : Bool :=
  f.file == [] && f.imports == [] && f.exported && f.name == s.name && f.params == [s.input] &&
    match s.code with
    | .direct b => Overloads.Machine.accepts (s.withBody b) f
    | .call target => callShape target s.input f.body

theorem accepts_info {s : Script} {f : Proc} (ok : accepts s f = true) :
    f.file = [] ∧ f.exported = true ∧ f.name = s.name ∧ f.params = [s.input] ∧ f.imports = [] := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨file, imports⟩, pub⟩, name⟩, params⟩, _⟩ := ok
  exact ⟨file, pub, name, params, imports⟩

-- Lookup must precede argument evaluation. The invocation uses five steps
-- to enter the resolved target and leaves no pending caller frame.
theorem forward_iff {p : Program} {s : Script} {f g : Proc} {target : Ident}
    (ok : accepts s f = true) (calls : s.code = .call target) (fresh : target ≠ s.input)
    (found : findProc p [] target = some g) (v : Value) (c : Completion) :
    Red p (start f [v]) c ↔ Red p (start g [v]) c := by
  obtain ⟨file, _, _, params, imports⟩ := accepts_info ok
  have exactCall : f.body = .call target [.var s.input] := by
    rw [accepts, calls, Bool.and_eq_true] at ok
    exact callShape_ok ok.2
  have outside : (f.enter [v]).locals.lookup target = none := by
    simp [Proc.enter, params, parameters, List.lookup, beq_eq_false_iff_ne.mpr fresh]
  have resolved : resolve p (f.enter [v]).file (f.enter [v]).imports target = some g := by
    simp [resolve, Proc.enter, file, imports, found]
  have arg : (f.enter [v]).locals.lookup s.input = some v := by
    simp [Proc.enter, params, parameters]
  rw [start, exactCall, (Step.callee outside resolved).red_iff, Step.nextArg.red_iff,
    (Step.variableValue arg).red_iff, Step.saveArg.red_iff, Step.call.red_iff]
  rfl

def aligned : List Script → Program → Bool
  | [], [] => true
  | s :: code, f :: p => accepts s f && aligned code p
  | _, _ => false

variable {js ts : List Nat} {code : List Script} {p : Program} {f : Proc} {name : Ident}
  {v : Value} {c : Completion} {src : File} {fn : Function} {i : Nat} {w : Witness}

private inductive Related : Option Script → Option Proc → Prop
  | absent : Related none none
  | present {s : Script} {proc : Proc} (ok : accepts s proc = true) :
      Related (some s) (some proc)

private theorem aligned_find (ok : aligned code p = true) (name : Ident) :
    Related (code.find? (fun s => s.name == name)) (findProc p [] name) := by
  induction code generalizing p with
  | nil => cases p <;> first | contradiction | exact .absent
  | cons s code ih =>
    cases p with
    | nil => contradiction
    | cons f p =>
      obtain ⟨head, rest⟩ := (Bool.and_eq_true ..).mp ok
      obtain ⟨file, _, key, _⟩ := accepts_info head
      unfold findProc
      by_cases hit : s.name = name
      · simp only [List.find?_cons, file, key, hit, beq_self_eq_true, Bool.and_self]
        exact .present head
      · have miss : (s.name == name) = false := by simp [hit]
        simp only [List.find?_cons, file, key, miss, Bool.and_false]
        exact ih rest


private theorem target {s : Script} (ok : aligned code p = true)
    (found : lookup code name = some s) :
    ∃ f, findProc p [] name = some f ∧ accepts s f = true := by
  have rel := aligned_find ok name
  unfold lookup at found
  rw [found] at rel
  generalize findProc p [] name = proc at rel ⊢
  cases rel with
  | @present s f hit => exact ⟨f, rfl, hit⟩

theorem reaches {s : Script} {f : Proc} {depth : Nat} {body : Overloads.Body}
    (ok : aligned code p = true) (checked : accepts s f = true)
    (done : leaf code depth s = some body) (v : Value) :
    Red p (start f [v]) (.ok (result (s.withBody body) v)) := by
  induction depth generalizing s f with
  | zero => contradiction
  | succ n ih =>
    cases view : s.code with
    | direct b =>
      rw [leaf, view] at done
      cases done
      rw [accepts, view, Bool.and_eq_true] at checked
      exact Overloads.Machine.accepts_red checked.2 p v
    | call key =>
      have fresh := (leaf_callee done view).1
      rw [leaf, view] at done
      obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨next, found, sub⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨g, entry, linked⟩ := target ok found
      exact (forward_iff checked view fresh entry v _).mpr (ih (s := next) linked sub)


-- Runtime callers can supply fewer or more actual arguments. The first
-- one defaults to undefined. No call in this fragment reads arguments.
theorem reachesArgs {s : Script} {f : Proc} {depth : Nat} {body : Overloads.Body}
    (ok : aligned code p = true) (checked : accepts s f = true)
    (done : leaf code depth s = some body) (vs : List Value) :
    Red p (start f vs) (.ok (result (s.withBody body) (vs.headD .undef))) := by
  obtain ⟨_, _, _, params, _⟩ := accepts_info checked
  have enter : start f vs = start f [vs.headD .undef] := by
    cases vs <;> simp [start, Proc.enter, params, parameters]
  rw [enter]
  exact reaches ok checked done _

-- The machine checks lexical scope, isolation and its transition budget
-- independently of the resolution of the source calls.
def attach (code : List Script) (js : List Nat) :=
  (ECMA.read js).filter fun p =>
    aligned code p && decide (Scoped p ∧ Purity.Isolated p ∧ Bounded p)

structure Bridge (js : List Nat) (code : List Script) (p : Program) : Prop where
  parsed : readJS js = some code
  machine : ECMA.read js = some p
  checked : aligned code p = true
  «scoped» : Scoped p
  isolated : Purity.Isolated p
  bounded : Bounded p

theorem attach_iff (parsed : readJS js = some code) :
    attach code js = some p ↔ Bridge js code p := by
  simp only [attach, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨machine, ok, scope, iso, bound⟩ => ⟨parsed, machine, ok, scope, iso, bound⟩,
    fun b => ⟨b.machine, b.checked, b.scoped, b.isolated, b.bounded⟩⟩

theorem Bridge.closed (b : Bridge js code p) : Closed p := read_closed b.machine


private theorem Bridge.leaf (b : Bridge js code p) {s : Script} (member : s ∈ code) :
    ∃ body, GenericCalls.leaf code code.length s = some body := by
  have checked := (Option.filter_eq_some_iff.mp b.parsed).2
  have safe := List.all_eq_true.mp ((Bool.and_eq_true ..).mp checked).2 s member
  cases view : s.code with
  | direct body =>
    cases code with
    | nil => contradiction
    | cons _ _ => exact ⟨body, by simp [GenericCalls.leaf, view]⟩
  | call key =>
    rw [Script.closed, view] at safe
    exact Option.isSome_iff_exists.mp safe

theorem Bridge.exportsArgs {vs : List Value} (b : Bridge js code p) :
    Exports p [] name vs c ↔ ∃ out : Value, c = .ok out ∧
      (readJS js).bind (fun scripts => invoke scripts name (.prim (vs.headD .undef))) = some (.prim out) := by
  rw [b.parsed, Option.bind_some]
  cases found : lookup code name with
  | none =>
    have rel := aligned_find b.checked name
    unfold lookup at found
    rw [found] at rel
    have absent : findProc p [] name = none := by
      generalize findProc p [] name = proc at rel ⊢
      cases rel
      rfl
    simp [Exports, absent, invoke, lookup, found]
  | some s =>
    obtain ⟨f, entered, checked⟩ := target b.checked found
    have offered := (accepts_info checked).2.1
    obtain ⟨body, done⟩ := b.leaf (List.mem_of_find?_eq_some found)
    have actual := reachesArgs b.checked checked done vs
    have output : invoke code name (.prim (vs.headD .undef)) = some (.prim (result (s.withBody body) (vs.headD .undef))) := by
      simp only [invoke, found, Option.bind_eq_bind, Option.bind_some, leaf_executes done, result_exact]
    rw [output]
    constructor
    · rintro ⟨g, enter, _, ran⟩
      obtain rfl := Option.some.inj (enter.symm.trans entered)
      exact ⟨_, ran.unique actual, rfl⟩
    · rintro ⟨out, rfl, eq⟩
      exact ⟨f, entered, offered, Input.prim.inj (Option.some.inj eq) ▸ actual⟩

theorem Bridge.exports (b : Bridge js code p) :
    Exports p [] name [v] c ↔ ∃ out : Value, c = .ok out ∧
      (readJS js).bind (fun scripts => invoke scripts name (.prim v)) = some (.prim out) :=
  b.exportsArgs (vs := [v])

private theorem aligned_slot (ok : aligned code p = true) (i : Nat) :
    Related code[i]? p[i]? := by
  induction code generalizing p i with
  | nil =>
    cases p with
    | nil => simp; exact .absent
    | cons => contradiction
  | cons s code ih =>
    cases p with
    | nil => contradiction
    | cons f p =>
      obtain ⟨head, rest⟩ := (Bool.and_eq_true ..).mp ok
      cases i with
      | zero => exact .present head
      | succ n => exact ih rest n

theorem Bridge.certified (b : Bridge js code p) : Purity.Certified p :=
  ⟨b.closed, b.scoped, b.isolated, b.bounded⟩

theorem Bridge.entry (b : Bridge js code p) {s : Script} (slot : code[i]? = some s) :
    ∃ f, p[i]? = some f ∧ findProc p f.file f.name = some f ∧ accepts s f = true := by
  have h := aligned_slot b.checked i
  rw [slot] at h
  generalize pos : p[i]? = proc at h
  cases h with
  | @present _ f ok =>
    have member := List.mem_of_getElem? pos
    refine ⟨f, rfl, ?_, ok⟩
    cases key : findProc p f.file f.name with
    | none =>
      have impossible := List.find?_eq_none.mp key _ member
      simp at impossible
    | some g =>
      obtain ⟨gm, file, name⟩ := findProc_some key
      exact congrArg some (b.closed.unique gm member file name)

theorem Bridge.execute (b : Bridge js code p) {s : Script} {body : Overloads.Body}
    (slot : code[i]? = some s) (done : GenericCalls.leaf code code.length s = some body) (v : Value) :
    Exports p [] s.name [v] (.ok (result (s.withBody body) v)) ∧
    Purity.Always p i [v] (.ok (result (s.withBody body) v)) := by
  obtain ⟨f, loc, found, ok⟩ := b.entry slot
  have ran := reaches b.checked ok done v
  obtain ⟨file, pub, key, _⟩ := accepts_info ok
  refine ⟨⟨f, ?_, pub, ran⟩, b.certified.always.mpr ⟨f, loc, found, ran⟩⟩
  rwa [file, key] at found

theorem Bridge.forward (b : Bridge js code p) {s : Script}
    (slot : code[i]? = some s) (call : s.code = .call name) :
    ∃ f g, p[i]? = some f ∧ findProc p [] name = some g ∧
      ∀ v c, Red p (start f [v]) c ↔ Red p (start g [v]) c := by
  obtain ⟨f, loc, _, ok⟩ := b.entry slot
  obtain ⟨_, done⟩ := b.leaf (List.mem_of_getElem? slot)
  obtain ⟨fresh, _, found, _⟩ := leaf_callee done call
  obtain ⟨g, invoked, _⟩ := target b.checked found
  exact ⟨f, g, loc, invoked, forward_iff ok call fresh invoked⟩

structure Attached (ts js : List Nat) (src : File) (p : Program) : Prop where
  pair : Corresponds ts js src
  bridge : Bridge js src.scripts p

theorem attached_iff (pair : Corresponds ts js src) :
    attach src.scripts js = some p ↔ Attached ts js src p :=
  (attach_iff pair.2).trans ⟨fun b => ⟨pair, b⟩, Attached.bridge⟩

-- At each source index recover both original blocks, the unchanged
-- target in the emitted code, the expanded body and the machine entry.
theorem Attached.slot (a : Attached ts js src p) (pos : src.functions[i]? = some fn) :
    ∃ d left right proc, src.declarations[i]? = some d ∧
      Reader.declaration ts.length left = some d ∧
      Reader.definition js.length right = some d.script ∧ d.expand src.scripts = some fn ∧
      p[i]? = some proc ∧ findProc p [] fn.body.name = some proc ∧
      proc.exported = true ∧ proc.params = [fn.body.input] ∧
      ∀ vs, Red p (start proc vs) (.ok (result fn.body (vs.headD .undef))) := by
  obtain ⟨d, idx, expanded⟩ := a.pair.parsed.linked.slot pos
  obtain ⟨name, input, done, _⟩ := Declaration.expanded expanded
  have loc : src.scripts[i]? = some d.script := by simp [File.scripts, idx]
  obtain ⟨⟨_, _, _, _, _, _, _, _, typed⟩, ⟨_, _, _, _, _, _, _, _, plain⟩⟩ := a.pair.covered
  obtain ⟨left, _, parsed⟩ := Option.bind_eq_some_iff.mp ((typed i).trans idx)
  obtain ⟨right, _, emitted⟩ := Option.bind_eq_some_iff.mp ((plain i).trans loc)
  obtain ⟨f, member, found, ok⟩ := a.bridge.entry loc
  obtain ⟨file, pub, key, params, _⟩ := accepts_info ok
  rw [file, key, ← name] at found
  rw [← input] at params
  refine ⟨d, left, right, f, idx, parsed, emitted, expanded, member, found, pub, params, ?_⟩
  intro vs
  have ran := reachesArgs a.bridge.checked ok done vs
  simp only [Script.withBody, ← name, ← input] at ran
  exact ran

-- Separate call-by-name and call-by-index claims. A successful execution
-- reaches this result for every host with unchanged state and empty log.
structure Execution (ts js : List Nat) (p : Program) (i : Nat) (name : Ident)
    (v out : Value) : Prop where
  source : (readTS ts).bind (fun f => invoke f.scripts name (.prim v)) = some (.prim out)
  script : (readJS js).bind (fun code => invoke code name (.prim v)) = some (.prim out)
  machine : Exports p [] name [v] (.ok out)
  pure : Purity.Always p i [v] (.ok out)

theorem Attached.execute (a : Attached ts js src p) (pos : src.functions[i]? = some fn)
    (v : Value) : Execution ts js p i fn.body.name v (result fn.body v) := by
  obtain ⟨s, loc, name, _, done⟩ := a.pair.parsed.linked.entry pos
  obtain ⟨ran, pure⟩ := a.bridge.execute loc done v
  rw [← name] at ran
  have source := (a.pair.parsed.invoked (List.mem_of_getElem? pos) (.prim v)).trans
    (congrArg some (result_exact fn.body v).symm)
  exact ⟨source, (a.pair.agrees _ _).symm.trans source, ran, pure⟩

theorem Attached.returns (a : Attached ts js src p)
    (pos : src.functions[i]? = some fn) (valid : fn.Valid)
    (t : Refinement) (within : Within fn.upper t) (v : Value)
    (typed : fn.argument.Accepts t (.prim v)) :
    ∃ y, Execution ts js p i fn.body.name v y ∧ fn.result.Accepts t (.prim y) := by
  refine ⟨_, a.execute pos v, ?_⟩
  rw [result_exact]
  exact valid t within _ typed

theorem Attached.returnsAt (a : Attached ts js src p)
    (pos : src.functions[i]? = some fn) (checked : src.verdicts[i]? = some none)
    (t : Refinement) (within : Within fn.upper t) (v : Value)
    (typed : fn.argument.Accepts t (.prim v)) :
    ∃ y, Execution ts js p i fn.body.name v y ∧ fn.result.Accepts t (.prim y) := by
  obtain ⟨_, other, there, _, valid⟩ := a.pair.parsed.correctAt checked
  obtain rfl := Option.some.inj (pos.symm.trans there)
  exact a.returns pos valid t within v typed

-- Reuse a checked counterexample from the type checker. Opaque objects
-- and callable references have no representation in the scalar machine.
theorem Attached.replay (a : Attached ts js src p)
    (pos : src.functions[i]? = some fn) (hit : src.verdicts[i]? = some (some w))
    (input : w.value = .prim v) :
    Within fn.upper w.inst ∧ fn.argument.Accepts w.inst (.prim v) ∧
    Execution ts js p i fn.body.name v (Overloads.Machine.value v w.returned) ∧
    ¬fn.result.Accepts w.inst (.prim (Overloads.Machine.value v w.returned)) := by
  obtain ⟨within, typed, _, ran, rejected⟩ := (a.pair.exposesAt hit).replay pos
  rw [input] at typed ran rejected
  have actual := a.execute pos v
  rw [← Overloads.Machine.value_exact] at ran rejected
  have eq := Input.prim.inj (Option.some.inj (actual.script.symm.trans ran))
  exact ⟨within, typed, eq ▸ actual, rejected⟩

-- Project a mixed report one slot at a time. A failure elsewhere in the
-- file must not discard the execution guarantee for an approved function.
def SatisfiesAt (ts js : List Nat) (src : File) (p : Program) (i : Nat) : Prop :=
  Attached ts js src p ∧ ∃ fn, src.functions[i]? = some fn ∧
    ∀ t : Refinement, Within fn.upper t → ∀ v : Value, fn.argument.Accepts t (.prim v) →
      ∃ y, Execution ts js p i fn.body.name v y ∧ fn.result.Accepts t (.prim y)

theorem Attached.satisfiesAt (a : Attached ts js src p) (hit : src.verdicts[i]? = some none) :
    SatisfiesAt ts js src p i := by
  obtain ⟨fn, pos, _⟩ := File.verdict_at.mp hit
  exact ⟨a, fn, pos, a.returnsAt pos hit⟩

def ReplaysAt (ts js : List Nat) (src : File) (p : Program) (i : Nat) (w : Witness) : Prop :=
  Attached ts js src p ∧ ∃ fn v, src.functions[i]? = some fn ∧ w.value = .prim v ∧
    Within fn.upper w.inst ∧ fn.argument.Accepts w.inst (.prim v) ∧
    Execution ts js p i fn.body.name v (Overloads.Machine.value v w.returned) ∧
    ¬fn.result.Accepts w.inst (.prim (Overloads.Machine.value v w.returned))

theorem Attached.replaysAt (a : Attached ts js src p) (hit : src.verdicts[i]? = some (some w))
    (input : ∃ v, w.value = .prim v) : ReplaysAt ts js src p i w := by
  obtain ⟨fn, pos, _⟩ := File.verdict_at.mp hit
  obtain ⟨v, atV⟩ := input
  exact ⟨a, fn, v, pos, atV, a.replay pos hit atV⟩

def verify (ts js : List Nat) :=
  (readPair ts js).any fun src => src.verify && (attach src.scripts js).isSome

def Certified (ts js : List Nat) :=
  ∃ src p, Attached ts js src p ∧ src.Valid

theorem certified_iff : verify ts js = true ↔ Certified ts js := by
  constructor
  · intro ok
    obtain ⟨src, parsed, yes⟩ := (Option.any_eq_true ..).mp ok
    obtain ⟨valid, present⟩ := (Bool.and_eq_true ..).mp yes
    obtain ⟨p, hit⟩ := Option.isSome_iff_exists.mp present
    exact ⟨src, p, (attached_iff (readPair_iff.mp parsed)).mp hit, src.verify_iff.mp valid⟩
  · rintro ⟨src, p, a, valid⟩
    exact (Option.any_eq_true ..).mpr ⟨src, readPair_iff.mpr a.pair,
      (Bool.and_eq_true ..).mpr ⟨src.verify_iff.mpr valid,
        Option.isSome_iff_exists.mpr ⟨p, (attached_iff a.pair).mpr a⟩⟩⟩

theorem Certified.correct (cert : Certified ts js) : ProgramCorrect ts js := by
  obtain ⟨src, p, a, valid⟩ := cert
  exact ⟨src, a.pair, a.pair.agrees, valid⟩

theorem Certified.all (cert : Certified ts js) :
    ∃ src p, Attached ts js src p ∧ Purity.Certified p ∧
      ∀ i fn, src.functions[i]? = some fn → ∀ t : Refinement, Within fn.upper t →
      ∀ v : Value, fn.argument.Accepts t (.prim v) →
        ∃ y, Execution ts js p i fn.body.name v y ∧ fn.result.Accepts t (.prim y) := by
  obtain ⟨src, p, a, valid⟩ := cert
  exact ⟨src, p, a, a.bridge.certified,
    fun _ fn pos => a.returns pos (valid fn (List.mem_of_getElem? pos))⟩
end ECMA.GenericCalls.Machine
