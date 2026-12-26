import GenericPairExpr
import GenericPairRead
import EcmaPureContract

/- Join the independently parsed ECMA program and the untyped scripts.
   Check the exact function sequence, including visibility and parameters.
   The resulting equivalence quantifies over arbitrary procedure names,
   primitive inputs and completions. This excludes hidden extra exports. -/
namespace ECMA.GenericPairs.Machine
open ECMA.Assertions (Input)
open ECMA.GenericFunctions (Refinement)
open Primitive (Value)

def aligned : List Script → Program → Bool
  | [], [] => true
  | s :: code, f :: p => accepts s f && aligned code p
  | _, _ => false

variable {js ts : List Nat} {code : List Script} {p : Program} {f : Proc} {name : Ident}
  {x y : Value} {c : Completion} {src : File} {fn : Function} {i : Nat} {w : Witness}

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
    Exports p [] name [x, y] c ↔ ∃ out : Value,
      c = .ok out ∧ invoke code name (.prim x) (.prim y) = some (.prim out) := by
  have matchName := aligned_find ok name
  unfold Exports invoke
  generalize code.find? (fun s => s.name == name) = entry at matchName ⊢
  generalize findProc p [] name = proc at matchName ⊢
  cases matchName with
  | absent => simp
  | @present s f matched =>
    have exported := (accepts_info matched).2.1
    have ran := accepts_red matched p x y
    constructor
    · rintro ⟨g, eq, _, done⟩
      obtain rfl := Option.some.inj eq
      exact ⟨result s x y, done.unique ran, congrArg some (result_exact s x y).symm⟩
    · rintro ⟨out, rfl, hit⟩
      have same := Input.prim.inj ((result_exact s x y).trans (Option.some.inj hit))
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
    Exports p [] name [x, y] c ↔ ∃ out : Value, c = .ok out ∧
      (readJS js).bind (fun scripts => invoke scripts name (.prim x) (.prim y)) = some (.prim out) := by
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
    (slot : code[i]? = some s) (x y : Value) :
    Exports p [] s.name [x, y] (.ok (result s x y)) ∧
    Purity.Always p i [x, y] (.ok (result s x y)) := by
  obtain ⟨f, loc, found, ok⟩ := b.entry slot
  have ran := accepts_red ok p x y
  obtain ⟨file, pub, key, _⟩ := accepts_info ok
  refine ⟨⟨f, ?_, pub, ran⟩, b.certified.always.mpr ⟨f, loc, found, ran⟩⟩
  rwa [file, key] at found

structure Attached (ts js : List Nat) (src : File) (p : Program) : Prop where
  pair : Corresponds ts js src
  bridge : Bridge js src.scripts p

theorem attached_iff (pair : Corresponds ts js src) :
    attach src.scripts js = some p ↔ Attached ts js src p :=
  (attach_iff pair.2).trans ⟨fun b => ⟨pair, b⟩, Attached.bridge⟩

structure Execution (ts js : List Nat) (p : Program) (i : Nat) (name : Ident)
    (x y out : Value) : Prop where
  source : (readTS ts).bind (fun f =>
    invoke f.scripts name (.prim x) (.prim y)) = some (.prim out)
  script : (readJS js).bind (fun code =>
    invoke code name (.prim x) (.prim y)) = some (.prim out)
  selected : out = x ∨ out = y
  machine : Exports p [] name [x, y] (.ok out)
  pure : Purity.Always p i [x, y] (.ok out)

theorem Attached.execute (a : Attached ts js src p) (pos : src.functions[i]? = some fn)
    (x y : Value) : Execution ts js p i fn.body.name x y (result fn.body x y) := by
  have loc : src.scripts[i]? = some fn.body := by simp [File.scripts, pos]
  obtain ⟨ran, pure⟩ := a.bridge.execute loc x y
  have source := (a.pair.parsed.invoked (List.mem_of_getElem? pos) (.prim x) (.prim y)).trans
    (congrArg some (result_exact fn.body x y).symm)
  refine ⟨source, (a.pair.agrees _ _ _).symm.trans source, ?_, ran, pure⟩
  unfold result
  cases fn.body.body.run (.prim x) (.prim y) <;> simp [Side.pick]

theorem Attached.returns (a : Attached ts js src p)
    (pos : src.functions[i]? = some fn) (valid : fn.Valid)
    (l r : Refinement) (x y : Value)
    (first : fn.first.Accepts l (.prim x)) (second : fn.second.Accepts r (.prim y)) :
    ∃ z, Execution ts js p i fn.body.name x y z ∧ fn.result.Accepts l r (.prim z) := by
  refine ⟨_, a.execute pos x y, ?_⟩
  rw [result_exact]
  exact valid l r _ _ first second

theorem Attached.returnsAt (a : Attached ts js src p)
    (pos : src.functions[i]? = some fn) (checked : src.verdicts[i]? = some none)
    (l r : Refinement) (x y : Value)
    (first : fn.first.Accepts l (.prim x)) (second : fn.second.Accepts r (.prim y)) :
    ∃ z, Execution ts js p i fn.body.name x y z ∧ fn.result.Accepts l r (.prim z) := by
  obtain ⟨_, other, there, _, valid⟩ := a.pair.parsed.correctAt checked
  obtain rfl := Option.some.inj (pos.symm.trans there)
  exact a.returns pos valid l r x y first second

def SatisfiesAt (ts js : List Nat) (src : File) (p : Program) (i : Nat) : Prop :=
  Attached ts js src p ∧ ∃ fn, src.functions[i]? = some fn ∧
    ∀ l r : Refinement, ∀ x y : Value,
      fn.first.Accepts l (.prim x) → fn.second.Accepts r (.prim y) →
      ∃ z, Execution ts js p i fn.body.name x y z ∧ fn.result.Accepts l r (.prim z)

theorem Attached.satisfiesAt (a : Attached ts js src p) (hit : src.verdicts[i]? = some none) :
    SatisfiesAt ts js src p i := by
  obtain ⟨fn, pos, _⟩ := File.verdict_at.mp hit
  exact ⟨a, fn, pos, a.returnsAt pos hit⟩

theorem Attached.replay (a : Attached ts js src p)
    (pos : src.functions[i]? = some fn) (hit : src.verdicts[i]? = some (some w))
    (lx : w.first.value = .prim x) (ry : w.second.value = .prim y) :
    fn.first.Accepts w.first.inst (.prim x) ∧ fn.second.Accepts w.second.inst (.prim y) ∧
    Execution ts js p i fn.body.name x y (w.returned.pick x y) ∧
    ¬fn.result.Accepts w.first.inst w.second.inst (.prim (w.returned.pick x y)) := by
  obtain ⟨first, second, _, ran, rejected⟩ := (a.pair.exposesAt hit).replay pos
  have output : w.output = Input.prim (w.returned.pick x y) := by
    rw [Witness.output, lx, ry]
    cases w.returned <;> rfl
  rw [lx] at first
  rw [ry] at second
  rw [lx, ry, output] at ran
  rw [output] at rejected
  have actual := a.execute pos x y
  have eq := Input.prim.inj (Option.some.inj (actual.script.symm.trans ran))
  exact ⟨first, second, eq ▸ actual, rejected⟩

def ReplaysAt (ts js : List Nat) (src : File) (p : Program) (i : Nat) (w : Witness) : Prop :=
  Attached ts js src p ∧ ∃ fn x y, src.functions[i]? = some fn ∧
    w.first.value = .prim x ∧ w.second.value = .prim y ∧
    fn.first.Accepts w.first.inst (.prim x) ∧ fn.second.Accepts w.second.inst (.prim y) ∧
    Execution ts js p i fn.body.name x y (w.returned.pick x y) ∧
    ¬fn.result.Accepts w.first.inst w.second.inst (.prim (w.returned.pick x y))

theorem Attached.replaysAt (a : Attached ts js src p) (hit : src.verdicts[i]? = some (some w))
    (left : ∃ v, w.first.value = .prim v) (right : ∃ u, w.second.value = .prim u) :
    ReplaysAt ts js src p i w := by
  obtain ⟨fn, pos, _⟩ := File.verdict_at.mp hit
  obtain ⟨x, lx⟩ := left
  obtain ⟨y, ry⟩ := right
  exact ⟨a, fn, x, y, pos, lx, ry, a.replay pos hit lx ry⟩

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
        ∀ l r : Refinement, ∀ x y : Value,
          fn.first.Accepts l (.prim x) → fn.second.Accepts r (.prim y) →
          ∃ z, Execution ts js p i fn.body.name x y z ∧ fn.result.Accepts l r (.prim z) := by
  obtain ⟨src, p, a, valid⟩ := cert
  exact ⟨src, p, a, a.bridge.certified,
    fun _ fn pos => a.returns pos (valid fn (List.mem_of_getElem? pos))⟩

end ECMA.GenericPairs.Machine
