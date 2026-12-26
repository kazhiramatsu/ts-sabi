import GenericModuleRead
import GenericPairExpr
import EcmaPureContract

/- The whole JavaScript file goes through ECMA.read independently.
   Each symbolically checked slot inherits its single- or two-parameter
   small-step theorem. Arbitrary argument lists are permitted for the
   operational equality. Only well-typed lists satisfy the formal contract. -/
namespace ECMA.GenericModules.Machine
open ECMA.Assertions (Input)
open ECMA.GenericFunctions (Refinement)
open Primitive (Value)

def accepts (s : Script) (f : Proc) : Bool :=
  match s with
  | .unary a => Overloads.Machine.accepts a f
  | .pair b => GenericPairs.Machine.accepts b f

theorem accepts_info {s : Script} {f : Proc} (ok : accepts s f = true) :
    f.file = [] ∧ f.exported = true ∧ f.name = s.name ∧ f.params.length = s.arity := by
  cases s with
  | unary a =>
    obtain ⟨file, pub, key, params, _⟩ := Overloads.Machine.accepts_info ok
    exact ⟨file, pub, key, by rw [params]; rfl⟩
  | pair b =>
    obtain ⟨file, pub, key, params, _⟩ := GenericPairs.Machine.accepts_info ok
    exact ⟨file, pub, key, by rw [params]; rfl⟩

def result (s : Script) (vs : List Value) : Value :=
  match s with
  | .unary a => Overloads.Machine.result a (vs.headD .undef)
  | .pair b => GenericPairs.Machine.result b (vs.headD .undef) (vs.tail.headD .undef)

theorem result_exact (s : Script) (vs : List Value) :
    Input.prim (result s vs) = s.execute (vs.map Input.prim) := by
  have first : (vs.map Input.prim).headD (.prim .undef) = .prim (vs.headD .undef) := by
    cases vs <;> rfl
  have second : (vs.map Input.prim).tail.headD (.prim .undef) = .prim (vs.tail.headD .undef) := by
    match vs with
    | [] | [_] | _ :: _ :: _ => rfl
  cases s with
  | unary a => simp only [result, Script.execute, first, Overloads.Machine.result_exact]
  | pair b => simp only [result, Script.execute, first, second, GenericPairs.Machine.result_exact]

theorem accepts_red {s : Script} {f : Proc} (ok : accepts s f = true) (p : Program)
    (vs : List Value) : Red p (start f vs) (.ok (result s vs)) := by
  cases s with
  | unary a =>
    obtain ⟨_, _, _, params, _⟩ := Overloads.Machine.accepts_info ok
    have enter : start f vs = start f [vs.headD .undef] := by
      cases vs <;> simp [start, Proc.enter, params, parameters]
    rw [enter]
    exact Overloads.Machine.accepts_red ok p _
  | pair b =>
    obtain ⟨_, _, _, params, _⟩ := GenericPairs.Machine.accepts_info ok
    have enter : start f vs = start f [vs.headD .undef, vs.tail.headD .undef] := by
      match vs with
      | [] | [_] | _ :: _ :: _ => simp [start, Proc.enter, params, parameters]
    rw [enter]
    exact GenericPairs.Machine.accepts_red ok p _ _

def aligned : List Script → Program → Bool
  | [], [] => true
  | s :: code, f :: p => accepts s f && aligned code p
  | _, _ => false

variable {js ts : List Nat} {code : List Script} {p : Program} {f : Proc} {name : Ident}
  {vs : List Value} {c : Completion} {src : File} {fn : Function} {i : Nat} {w : Witness}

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

theorem aligned_exports (ok : aligned code p = true) :
    Exports p [] name vs c ↔ ∃ out : Value,
      c = .ok out ∧ invoke code name (vs.map Input.prim) = some (.prim out) := by
  have matchName := aligned_find ok name
  unfold Exports invoke
  generalize code.find? (fun s => s.name == name) = entry at matchName ⊢
  generalize findProc p [] name = proc at matchName ⊢
  cases matchName with
  | absent => simp
  | @present s f matched =>
    have exported := (accepts_info matched).2.1
    have ran := accepts_red matched p vs
    constructor
    · rintro ⟨g, eq, _, done⟩
      obtain rfl := Option.some.inj eq
      exact ⟨result s vs, done.unique ran, congrArg some (result_exact s vs).symm⟩
    · rintro ⟨out, rfl, hit⟩
      have same := Input.prim.inj ((result_exact s vs).trans (Option.some.inj hit))
      exact ⟨f, rfl, exported, same ▸ ran⟩

-- The machine checks lexical scope, isolation and its transition budget
-- independently of the two-parameter symbolic evaluator.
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

theorem Bridge.exports (b : Bridge js code p) :
    Exports p [] name vs c ↔ ∃ out : Value, c = .ok out ∧
      (readJS js).bind (fun scripts => invoke scripts name (vs.map Input.prim)) = some (.prim out) := by
  rw [b.parsed]
  exact aligned_exports b.checked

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

theorem Bridge.execute (b : Bridge js code p) {s : Script}
    (slot : code[i]? = some s) (vs : List Value) :
    Exports p [] s.name vs (.ok (result s vs)) ∧
    Purity.Always p i vs (.ok (result s vs)) := by
  obtain ⟨f, loc, found, ok⟩ := b.entry slot
  have ran := accepts_red ok p vs
  obtain ⟨file, pub, key, _⟩ := accepts_info ok
  refine ⟨⟨f, ?_, pub, ran⟩, b.certified.always.mpr ⟨f, loc, found, ran⟩⟩
  rwa [file, key] at found

structure Attached (ts js : List Nat) (src : File) (p : Program) : Prop where
  pair : Corresponds ts js src
  bridge : Bridge js src.scripts p

theorem attached_iff (pair : Corresponds ts js src) :
    attach src.scripts js = some p ↔ Attached ts js src p :=
  (attach_iff pair.2).trans ⟨fun b => ⟨pair, b⟩, Attached.bridge⟩

-- At the same position in the three independent readings we have a
-- typed declaration, an untyped definition, and an exported procedure.
theorem Attached.slot (a : Attached ts js src p) (pos : src.functions[i]? = some fn) :
    ∃ left right proc, Reader.declaration ts.length left = some fn ∧
      Reader.definition js.length right = some fn.body ∧ p[i]? = some proc ∧
      findProc p [] fn.body.name = some proc ∧ proc.exported = true ∧
      proc.params.length = fn.body.arity ∧
      ∀ vs, Red p (start proc vs) (.ok (result fn.body vs)) := by
  obtain ⟨l, r, tsBlock, jsBlock⟩ := a.pair.blocks pos
  have loc : src.scripts[i]? = some fn.body := by simp [File.scripts, pos]
  obtain ⟨f, idx, name, ok⟩ := a.bridge.entry loc
  obtain ⟨file, pub, key, arity⟩ := accepts_info ok
  rw [file, key] at name
  exact ⟨l, r, f, tsBlock, jsBlock, idx, name, pub, arity, accepts_red ok p⟩

structure Execution (ts js : List Nat) (p : Program) (i : Nat) (name : Ident)
    (vs : List Value) (out : Value) : Prop where
  source : (readTS ts).bind (fun f =>
    invoke f.scripts name (vs.map Input.prim)) = some (.prim out)
  script : (readJS js).bind (fun code =>
    invoke code name (vs.map Input.prim)) = some (.prim out)
  machine : Exports p [] name vs (.ok out)
  pure : Purity.Always p i vs (.ok out)

theorem Attached.execute (a : Attached ts js src p) (pos : src.functions[i]? = some fn)
    (vs : List Value) : Execution ts js p i fn.body.name vs (result fn.body vs) := by
  have loc : src.scripts[i]? = some fn.body := by simp [File.scripts, pos]
  obtain ⟨ran, pure⟩ := a.bridge.execute loc vs
  have source := (a.pair.parsed.invoked (List.mem_of_getElem? pos) (vs.map Input.prim)).trans
    (congrArg some (result_exact fn.body vs).symm)
  exact ⟨source, (a.pair.agrees _ _).symm.trans source, ran, pure⟩

theorem Attached.returns (a : Attached ts js src p)
    (pos : src.functions[i]? = some fn) (valid : fn.Valid)
    (l r : Refinement) (vs : List Value) (typed : fn.Accepts l r (vs.map Input.prim)) :
    ∃ out, Execution ts js p i fn.body.name vs out ∧ fn.Returns l r (.prim out) := by
  refine ⟨_, a.execute pos vs, ?_⟩
  rw [result_exact]
  exact valid l r _ typed

def SatisfiesAt (ts js : List Nat) (src : File) (p : Program) (i : Nat) : Prop :=
  Attached ts js src p ∧ ∃ fn, src.functions[i]? = some fn ∧
    ∀ l r : Refinement, ∀ vs : List Value, fn.Accepts l r (vs.map Input.prim) →
      ∃ out, Execution ts js p i fn.body.name vs out ∧ fn.Returns l r (.prim out)

theorem Attached.satisfiesAt (a : Attached ts js src p) (hit : src.verdicts[i]? = some none) :
    SatisfiesAt ts js src p i := by
  obtain ⟨fn, pos, valid⟩ := File.verdict_at.mp hit
  exact ⟨a, fn, pos, a.returns pos (fn.verdict_iff.mp valid)⟩

theorem Attached.replay (a : Attached ts js src p)
    (pos : src.functions[i]? = some fn) (hit : src.verdicts[i]? = some (some w))
    (inputs : w.inputs = vs.map Input.prim) :
    fn.Accepts w.left w.right (vs.map Input.prim) ∧
    ∃ out, w.output = Input.prim out ∧ Execution ts js p i fn.body.name vs out ∧
      ¬fn.Returns w.left w.right (.prim out) := by
  obtain ⟨typed, _, ran, rejected⟩ := (a.pair.exposesAt hit).replay pos
  rw [inputs] at typed ran
  have actual := a.execute pos vs
  have same := Option.some.inj (ran.symm.trans actual.script)
  exact ⟨typed, _, same, actual, same ▸ rejected⟩

def ReplaysAt (ts js : List Nat) (src : File) (p : Program) (i : Nat) (w : Witness) : Prop :=
  Attached ts js src p ∧ ∃ fn vs, src.functions[i]? = some fn ∧
    w.inputs = vs.map Input.prim ∧ fn.Accepts w.left w.right (vs.map Input.prim) ∧
    ∃ out, w.output = Input.prim out ∧ Execution ts js p i fn.body.name vs out ∧
      ¬fn.Returns w.left w.right (.prim out)

theorem Attached.replaysAt (a : Attached ts js src p) (hit : src.verdicts[i]? = some (some w))
    (inputs : ∃ vs : List Value, w.inputs = vs.map Input.prim) :
    ReplaysAt ts js src p i w := by
  obtain ⟨fn, pos, _⟩ := File.verdict_at.mp hit
  obtain ⟨args, actual⟩ := inputs
  exact ⟨a, fn, args, pos, actual, a.replay pos hit actual⟩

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
      ∀ (i : Nat) (fn : Function), src.functions[i]? = some fn →
        ∀ l r : Refinement, ∀ vs : List Value, fn.Accepts l r (vs.map Input.prim) →
          ∃ out, Execution ts js p i fn.body.name vs out ∧ fn.Returns l r (.prim out) := by
  obtain ⟨src, p, a, valid⟩ := cert
  exact ⟨src, p, a, a.bridge.certified,
    fun _ fn pos => a.returns pos (valid fn (List.mem_of_getElem? pos))⟩

end ECMA.GenericModules.Machine
