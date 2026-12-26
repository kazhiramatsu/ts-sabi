import GenericFunctionExpr
import GenericFunctionRead
import EcmaPureContract

/- Join the independently parsed ECMA program and the untyped scripts.
   Check the exact function sequence, including visibility and parameters.
   The resulting equivalence quantifies over arbitrary procedure names,
   primitive inputs and completions. This excludes hidden extra exports. -/
namespace ECMA.GenericFunctions.Machine
open ECMA.Assertions (Input)
open ECMA.Overloads (Script)
open ECMA.Overloads.Machine
open Primitive (Value)

def aligned : List Script → Program → Bool
  | [], [] => true
  | s :: code, f :: p => accepts s f && aligned code p
  | _, _ => false

variable {js ts : List Nat} {code : List Script} {p : Program} {f : Proc} {name : Ident}
  {v out : Value} {c : Completion} {src : File} {fn : Function} {i : Nat} {w : Witness}

theorem aligned_safe (ok : aligned code p = true) : Scoped p ∧ Purity.Isolated p := by
  induction code generalizing p with
  | nil => cases p <;> simp_all [aligned, Scoped, Purity.Isolated]
  | cons s code ih =>
    cases p with
    | nil => contradiction
    | cons f p =>
      obtain ⟨head, rest⟩ := (Bool.and_eq_true ..).mp ok
      obtain ⟨lex, pure⟩ := accepts_scope head
      obtain ⟨scope, iso⟩ := ih rest
      constructor
      · intro proc member
        rcases List.mem_cons.mp member with rfl | h
        · exact lex
        · exact scope proc h
      · intro proc member
        rcases List.mem_cons.mp member with rfl | h
        · exact pure
        · exact iso proc h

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
    Exports p [] name [v] c ↔ ∃ y : Value,
      c = .ok y ∧ invoke code name (.prim v) = some (.prim y) := by
  have matchName := aligned_find ok name
  unfold Exports invoke
  generalize code.find? (fun s => s.name == name) = entry at matchName ⊢
  generalize findProc p [] name = proc at matchName ⊢
  cases matchName with
  | absent => simp
  | @present s f matched =>
    have exported := (accepts_info matched).2.1
    have ran := accepts_red matched p v
    constructor
    · rintro ⟨g, eq, _, done⟩
      obtain rfl := Option.some.inj eq
      exact ⟨result s v, done.unique ran, congrArg some (result_exact s v).symm⟩
    · rintro ⟨y, rfl, hit⟩
      have same := Input.prim.inj ((result_exact s v).trans (Option.some.inj hit))
      exact ⟨f, rfl, exported, same ▸ ran⟩

def attach (code : List Script) (js : List Nat) :=
  (ECMA.read js).filter (aligned code)

structure Bridge (js : List Nat) (code : List Script) (p : Program) : Prop where
  parsed : readJS js = some code
  machine : ECMA.read js = some p
  checked : aligned code p = true

theorem attach_iff (parsed : readJS js = some code) :
    attach code js = some p ↔ Bridge js code p := by
  rw [attach, Option.filter_eq_some_iff]
  exact ⟨fun ok => ⟨parsed, ok.1, ok.2⟩, fun b => ⟨b.machine, b.checked⟩⟩

theorem Bridge.closed (b : Bridge js code p) : Closed p := read_closed b.machine

theorem Bridge.scoped (b : Bridge js code p) : Scoped p := (aligned_safe b.checked).1

theorem Bridge.isolated (b : Bridge js code p) : Purity.Isolated p := (aligned_safe b.checked).2

theorem Bridge.exports (b : Bridge js code p) :
    Exports p [] name [v] c ↔ ∃ y : Value, c = .ok y ∧
      (readJS js).bind (fun scripts => invoke scripts name (.prim v)) = some (.prim y) := by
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

-- Express the static transition budget without any charge for calls.
-- Both branches have a bound even when one is unreachable.
private theorem no_calls {x : Ident} {r : Overloads.Returned} {z : Input}
    (p : Program) (charge other : Proc → Nat) (file : Ident) (imps : Imports)
    (e : Expr) (ok : analyze x z e = some r) :
    Cost.expr p charge file imps e = Cost.expr p other file imps e := by
  cases e with
  | lit | var => rfl
  | una op a =>
    obtain ⟨_, seen, _⟩ := Option.bind_eq_some_iff.mp ok
    rw [Cost.expr, Cost.expr, no_calls p charge other file imps a seen]
  | bin op a b =>
    obtain ⟨_, first, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, second, _⟩ := Option.bind_eq_some_iff.mp rest
    rw [Cost.expr, Cost.expr, no_calls p charge other file imps a first,
      no_calls p charge other file imps b second]
  | cond c a b =>
    obtain ⟨_, test, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, first, tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, second, _⟩ := Option.bind_eq_some_iff.mp tail
    rw [Cost.expr, Cost.expr, no_calls p charge other file imps c test,
      no_calls p charge other file imps a first, no_calls p charge other file imps b second]
  | _ => cases ok

theorem Bridge.bounded (b : Bridge js code p) : Bounded p := by
  intro f member
  obtain ⟨i, slot⟩ := List.mem_iff_getElem?.mp member
  have h := aligned_slot b.checked i
  rw [slot] at h
  generalize code[i]? = script at h
  cases h with
  | @present s proc ok =>
    obtain ⟨_, _, _, _, seen⟩ := accepts_info ok
    have length : p.length = p.length - 1 + 1 := by
      have positive := List.length_pos_of_mem member
      omega
    have same : Cost.body p (cost p) f = Cost.body p (Cost.estimate p (p.length - 1)) f :=
      no_calls p (cost p) (Cost.estimate p (p.length - 1)) f.file f.imports f.body (seen (.prim .undef))
    conv => rhs; unfold cost; rw [length, Cost.estimate]
    rw [same]
    exact Nat.le_refl _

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
    (slot : code[i]? = some s) (v : Value) :
    Exports p [] s.name [v] (.ok (result s v)) ∧
    Purity.Always p i [v] (.ok (result s v)) := by
  obtain ⟨f, loc, found, ok⟩ := b.entry slot
  have ran := accepts_red ok p v
  obtain ⟨file, pub, key, _⟩ := accepts_info ok
  refine ⟨⟨f, ?_, pub, ran⟩, b.certified.always.mpr ⟨f, loc, found, ran⟩⟩
  rwa [file, key] at found

structure Attached (ts js : List Nat) (src : File) (p : Program) : Prop where
  pair : Corresponds ts js src
  bridge : Bridge js src.scripts p

theorem attached_iff (pair : Corresponds ts js src) :
    attach src.scripts js = some p ↔ Attached ts js src p :=
  (attach_iff pair.2).trans ⟨fun b => ⟨pair, b⟩, Attached.bridge⟩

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
  have loc : src.scripts[i]? = some fn.body := by simp [File.scripts, pos]
  obtain ⟨ran, pure⟩ := a.bridge.execute loc v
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
  rw [← value_exact] at ran rejected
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

end ECMA.GenericFunctions.Machine
