import SourceTyping
import EcmaInterpreter

/- A correspondence between independently parsed source declarations and
   JavaScript procedures. Evaluation on the right uses only the untyped
   operational rules. In particular, a missing derivation, an unsupported
   representation, or a translation fault cannot stand for a JS result. -/
namespace ECMA
open Primitive Coverage Source.Scalar

def value : Datum → Option Value
  | .big x => some (.big x)
  | .bool x => some (.bool x)
  | .num x => some (.num x)
  | .str x => some (.str x)
  | .union x => some x
  | .record .. | .array .. => none

-- Division by zero, a negative exponent and an invalid Number conversion
-- all raise RangeError. Retain the first specific failure in the source.
@[simp] def RangeFault (f : Fault) : Prop := f = .divisor ∨ f = .conversion ∨ f = .exponent

def completion : Except Fault Datum → Option Completion
  | .ok x => (value x).map Except.ok
  | .error .divisor | .error .conversion | .error .exponent => some (.error .rangeError)
  | .error _ => none

theorem completion_fault {f : Fault} {c : Completion} :
    completion (.error f) = some c ↔ RangeFault f ∧ c = .error .rangeError := by
  cases f <;> simp [completion, eq_comm]

def Applies (p : Program) (i : Nat) (vs : List Value) (c : Completion) : Prop :=
  ∃ f, p[i]? = some f ∧ findProc p f.file f.name = some f ∧ Red p (start f vs) c

def Mirrors (p : Program) (text : List Nat) (ds : List Decl) (i : Nat) (args : List Datum) : Prop :=
  ∃ vs result c, args.mapM value = some vs ∧ Source.Scalar.invoke text ds i args = some result ∧
    completion result = some c ∧ Applies p i vs c

def Function (p : Program) (text : List Nat) (ds : List Decl) (i : Nat) : Prop :=
  ∃ ps k, signatureOf text ds i = some (ps, k) ∧
    ∀ args, Inputs ps args → Mirrors p text ds i args

def Guard (p : Program) (text : List Nat) (ds : List Decl) (i : Nat) : Prop :=
  ∃ pred, Source.predicate text ds i = some pred ∧
    ∀ v : Value, v.Valid → accepts pred.domain v.tag →
      Applies p i [v] (.ok (.bool (Primitive.eval v.tag pred.body)))

def FollowsTask (p : Program) (text : List Nat) (ds : List Decl) : Task → Prop
  | .pair i j => Function p text ds i ∧ Function p text ds j
  | .guard i => Guard p text ds i

def Follows (p : Program) (text : List Nat) (ds : List Decl) : List Task → Prop
  | [] => True
  | t :: ts => FollowsTask p text ds t ∧ Follows p text ds ts

def Names (p : Program) (ds : List Decl) : Prop :=
  (ds.map Decl.id = List.range p.length) ∧
  (ds.map fun d => (d.name, d.parameters)) = p.map fun f => (f.name, f.params)

instance (p : Program) (ds : List Decl) : Decidable (Names p ds) := by
  unfold Names
  infer_instance

structure Matches (p : Program) (text : List Nat) (ds : List Decl) : Prop where
  source : Source.declarationsOf text = some ds
  names : Names p ds
  follows : Follows p text ds (Source.tasks ds)

variable {p : Program} {text : List Nat} {ds : List Decl} {i j : Nat}
  {args : List Datum} {vs : List Value} {c : Completion} {ps : List Kind} {k : Kind}

theorem Applies.unique (a : Applies p i vs c) (b : Applies p i vs d) : c = d := by
  obtain ⟨_, ha, _, ra⟩ := a
  obtain ⟨_, hb, _, rb⟩ := b
  obtain rfl := Option.some.inj (ha.symm.trans hb)
  exact ra.unique rb

theorem mirrors {result : Except Fault Datum}
    (parsed : Source.Scalar.invoke text ds i args = some result)
    (inputs : args.mapM value = some vs) (output : completion result = some c)
    (run : Applies p i vs c) : Mirrors p text ds i args :=
  ⟨_, _, _, inputs, parsed, output, run⟩

/- A generated term may use observe only with a proof of Allowed.
   This excludes verification failures outside the JS semantics. -/
def Allowed {α : Type} : Except Fault α → Prop
  | .ok _ => True
  | .error f => RangeFault f

def observe {α : Type} (wrap : α → Value) : Except Fault α → Completion
  | .ok x => .ok (wrap x)
  | .error _ => .error .rangeError

theorem observe_toBig (x : JSNumber) :
    Allowed (Term.toBig (Term.ret x)).execute ∧
    native .bigInt [.num x] = some (observe Value.big (Term.toBig (Term.ret x)).execute) := by
  cases h : x.isInteger <;> simp [Term.execute, Outcome.observe, Allowed, observe, h]

theorem mirrors_observed {α : Type} {box : α → Datum} {wrap : α → Value} {r : Except Fault α}
    (parsed : Source.Scalar.invoke text ds i args = some (r.map box))
    (inputs : args.mapM value = some vs)
    (projects : ∀ x, value (box x) = some (wrap x))
    (safe : Allowed r) (run : Applies p i vs (observe wrap r)) : Mirrors p text ds i args := by
  apply mirrors parsed inputs _ run
  cases r with
  | ok x => simp only [Except.map, completion, projects, Option.map_some, observe]
  | error f => exact completion_fault.mpr ⟨safe, rfl⟩

theorem function (sig : signatureOf text ds i = some (ps, k))
    (proof : All ps (Mirrors p text ds i)) : Function p text ds i :=
  ⟨ps, k, sig, (all_iff _ _).mp proof⟩

theorem guard {pred : Predicate} (parsed : Source.predicate text ds i = some pred)
    (proof : ∀ v : Value, v.Valid → accepts pred.domain v.tag →
      Applies p i [v] (.ok (.bool (Primitive.eval v.tag pred.body)))) : Guard p text ds i :=
  ⟨pred, parsed, proof⟩

theorem Function.inputs (h : Function p text ds i) (sig : signatureOf text ds i = some (ps, k))
    (valid : Inputs ps args) : Mirrors p text ds i args := by
  obtain ⟨_, _, same, proof⟩ := h
  cases same.symm.trans sig
  exact proof args valid

theorem follows_iff {ts : List Task} :
    Follows p text ds ts ↔ ∀ t ∈ ts, FollowsTask p text ds t := by
  induction ts with
  | nil => simp [Follows]
  | cons _ _ ih => simp [Follows, ih]

theorem Matches.pair (h : Matches p text ds) (member : Task.pair i j ∈ Source.tasks ds) :
    Function p text ds i ∧ Function p text ds j := follows_iff.mp h.follows _ member

theorem Matches.guard (h : Matches p text ds) (member : Task.guard i ∈ Source.tasks ds) :
    Guard p text ds i := follows_iff.mp h.follows _ member

theorem Names.identify {f : Proc} (h : Names p ds) (found : p[i]? = some f) :
    ∃ d, ds[i]? = some d ∧ d.id = i ∧ d.name = f.name ∧ d.parameters = f.params := by
  have shape := congrArg (fun l => l[i]?) h.2
  simp only [List.getElem?_map, found, Option.map_some] at shape
  obtain ⟨d, hd, same⟩ := Option.map_eq_some_iff.mp shape
  have slot := congrArg (fun l => l[i]?) h.1
  have bound := List.getElem?_eq_some_iff.mp found
  simp [hd, bound.1] at slot
  exact ⟨d, hd, slot, Prod.mk.inj same⟩

theorem Applies.named (run : Applies p i vs c) (names : Names p ds) :
    ∃ d f, ds[i]? = some d ∧ p[i]? = some f ∧ d.id = i ∧
      d.name = f.name ∧ d.parameters = f.params ∧ Invokes p f.file d.name vs c := by
  obtain ⟨f, found, named, steps⟩ := run
  obtain ⟨d, hd, id, eq, params⟩ := names.identify found
  exact ⟨d, f, hd, found, id, eq, params, f, by rwa [eq], steps⟩

theorem Applies.exported {f : Proc} (run : Applies p i vs c) (found : p[i]? = some f)
    (visible : f.exported = true) : Exports p f.file f.name vs c := by
  obtain ⟨_, same, named, steps⟩ := run
  obtain rfl := Option.some.inj (same.symm.trans found)
  exact ⟨_, named, visible, steps⟩

theorem Mirrors.success {v : Datum} (matchRun : Mirrors p text ds i args)
    (run : Source.Scalar.invoke text ds i args = some (.ok v)) :
    ∃ vs x, args.mapM value = some vs ∧ value v = some x ∧ Applies p i vs (.ok x) := by
  obtain ⟨vs, _, c, params, result, out, js⟩ := matchRun
  cases result.symm.trans run
  obtain ⟨x, converted, rfl⟩ := Option.map_eq_some_iff.mp out
  exact ⟨vs, x, params, converted, js⟩

theorem Mirrors.failure {fault : Fault} (matchRun : Mirrors p text ds i args)
    (run : Source.Scalar.invoke text ds i args = some (.error fault)) :
    RangeFault fault ∧ ∃ vs, args.mapM value = some vs ∧ Applies p i vs (.error .rangeError) := by
  obtain ⟨vs, _, c, params, result, out, js⟩ := matchRun
  cases result.symm.trans run
  obtain ⟨cause, rfl⟩ := completion_fault.mp out
  exact ⟨cause, vs, params, js⟩

private theorem convert_append {v : Datum} {x : Value} (hs : args.mapM value = some vs)
    (hv : value v = some x) : (args ++ [v]).mapM value = some (vs ++ [x]) := by
  simp [List.mapM_append, hs, hv]

/- The following task laws use the source to recover the domain, result
   type and asserted type predicate. Both executable calls in Returns
   and the boolean tested in CorrectGuard belong to the JS semantics. -/
def Returns (p : Program) (i j : Nat) (args : List Datum) (v : Datum) : Prop :=
  ∃ vs x, args.mapM value = some vs ∧ value v = some x ∧
    Applies p i vs (.ok x) ∧ Applies p j (vs ++ [x]) (.ok (.bool true))

def CorrectPair (p : Program) (text : List Nat) (ds : List Decl) (i j : Nat) : Prop :=
  ∃ ps k, signatureOf text ds i = some (ps, k) ∧
    signatureOf text ds j = some (ps ++ [k], .bool) ∧ (∃ args, Inputs ps args) ∧
    ∀ args, Inputs ps args → ∃ v, Inputs [k] [v] ∧ Returns p i j args v

def CorrectGuard (p : Program) (text : List Nat) (ds : List Decl) (i : Nat) : Prop :=
  ∃ pred, Source.predicate text ds i = some pred ∧
    ∀ v : Value, v.Valid → accepts pred.domain v.tag →
      ∃ b, Applies p i [v] (.ok (.bool b)) ∧ (b = true ↔ accepts pred.target v.tag)

def Law (p : Program) (text : List Nat) (ds : List Decl) : Task → Prop
  | .pair i j => CorrectPair p text ds i j
  | .guard i => CorrectGuard p text ds i

structure TypedProgram (p : Program) (text : List Nat) (ds : List Decl) : Prop where
  source : Source.declarationsOf text = some ds
  names : Names p ds
  covered : Covered ds (Source.tasks ds)
  laws : ∀ t ∈ Source.tasks ds, Law p text ds t

theorem Matches.returns {v : Datum} (h : Matches p text ds)
    (member : Task.pair i j ∈ Source.tasks ds)
    (body : signatureOf text ds i = some (ps, k))
    (post : signatureOf text ds j = some (ps ++ [k], .bool))
    (valid : Inputs ps args) (range : Inputs [k] [v])
    (proof : Source.Scalar.Returns text ds i j args v) : Returns p i j args v := by
  obtain ⟨left, right⟩ := h.pair member
  obtain ⟨vs, x, hs, hv, js⟩ := (left.inputs body valid).success proof.1
  obtain ⟨ws, b, params, result, jsPost⟩ := (right.inputs post (valid.append range)).success proof.2
  obtain rfl := Option.some.inj (params.symm.trans (convert_append hs hv))
  cases result
  exact ⟨vs, x, hs, hv, js, jsPost⟩

theorem Matches.results (h : Matches p text ds) (ok : Source.TypedProgram text)
    (member : Task.pair i j ∈ Source.tasks ds) :
    ∃ ps k, signatureOf text ds i = some (ps, k) ∧
      signatureOf text ds j = some (ps ++ [k], .bool) ∧ (∃ args, Inputs ps args) ∧
      ∀ args, Inputs ps args → ∃ v, Inputs [k] [v] ∧
        Source.Scalar.Returns text ds i j args v ∧ Returns p i j args v := by
  obtain ⟨ps, k, body, post, inhabited, proof⟩ := ok.results h.source member
  refine ⟨ps, k, body, post, inhabited, ?_⟩
  intro args valid
  obtain ⟨v, result, range, _⟩ := proof args valid
  exact ⟨v, range, result, h.returns member body post valid range result⟩

theorem Matches.typed (h : Matches p text ds) (ok : Source.TypedProgram text) :
    TypedProgram p text ds := by
  obtain ⟨_, read, covered, laws⟩ := ok.1
  obtain rfl := Option.some.inj (read.symm.trans h.source)
  refine ⟨h.source, h.names, covered, ?_⟩
  intro t member
  cases t with
  | pair i j =>
    obtain ⟨ps, k, body, post, inhabited, proof⟩ := h.results ok member
    refine ⟨ps, k, body, post, inhabited, ?_⟩
    intro args valid
    obtain ⟨v, range, _, run⟩ := proof args valid
    exact ⟨v, range, run⟩
  | guard i =>
    obtain ⟨pred, parsed, run⟩ := h.guard member
    have correct := (Source.guard_correct parsed).mpr (laws _ member)
    exact ⟨pred, parsed, fun v valid allowed =>
      ⟨_, run v valid allowed, correct v allowed⟩⟩

-- Every JS declaration, even a private specification function, has one
-- and only one task. The global slot, spelling and parameters are fixed.
theorem TypedProgram.each {f : Proc} (ok : TypedProgram p text ds)
    (found : p[i]? = some f) :
    ∃ d t, ds[i]? = some d ∧ d.id = i ∧ d.name = f.name ∧ d.parameters = f.params ∧
      t ∈ Source.tasks ds ∧ i ∈ slots t ∧ Law p text ds t ∧
      ∀ u ∈ Source.tasks ds, i ∈ slots u → t = u := by
  obtain ⟨d, hd, id, name, params⟩ := ok.names.identify found
  obtain ⟨t, mem, slot⟩ := List.mem_flatMap.mp
    ((exact_ids ok.covered i).mpr ⟨d, List.mem_of_getElem? hd, id⟩)
  exact ⟨d, t, hd, id, name, params, mem, slot, ok.laws t mem,
    fun _ hm hs => task_unique ok.covered.2.2.2.1 mem hm slot hs⟩

-- Distinguish a throw in the implementation, a throw in the check, and
-- a false boolean. JS errors here are witnessed by Red, never inferred
-- from an absent result or insufficient evaluator fuel.
def Failure (p : Program) (i j : Nat) (vs : List Value) : Verdict → Prop
  | .accepted => False
  | .implementation f => RangeFault f ∧ Applies p i vs (.error .rangeError)
  | .contract f => RangeFault f ∧ ∃ x, Applies p i vs (.ok x) ∧
      Applies p j (vs ++ [x]) (.error .rangeError)
  | .rejected => ∃ x, Applies p i vs (.ok x) ∧ Applies p j (vs ++ [x]) (.ok (.bool false))

def Counterexample (p : Program) (text : List Nat) (ds : List Decl) (i j : Nat)
    (args : List Datum) (verdict : Verdict) : Prop :=
  ∃ ps k vs, signatureOf text ds i = some (ps, k) ∧
    signatureOf text ds j = some (ps ++ [k], .bool) ∧ Inputs ps args ∧
    args.mapM value = some vs ∧ Failure p i j vs verdict

variable {verdict : Verdict}

theorem Function.counterexample (left : Function p text ds i) (right : Function p text ds j)
    (bad : Source.Scalar.Counterexample text ds i j args verdict) :
    Counterexample p text ds i j args verdict := by
  obtain ⟨⟨ps, k, body, post, valid, produces⟩, wrong, desc⟩ := bad
  have machine := left.inputs body valid
  cases verdict with
  | accepted => exact (wrong rfl).elim
  | implementation f =>
    obtain ⟨cause, vs, hs, failed⟩ := machine.failure desc
    exact ⟨ps, k, vs, body, post, valid, hs, cause, failed⟩
  | contract f =>
    obtain ⟨v, run, stopped⟩ := desc
    obtain ⟨vs, x, hs, hv, js⟩ := machine.success run
    obtain ⟨cause, ws, hw, failed⟩ :=
      (right.inputs post (valid.append (produces v run))).failure stopped
    obtain rfl := Option.some.inj (hw.symm.trans (convert_append hs hv))
    exact ⟨ps, k, vs, body, post, valid, hs, cause, x, js, failed⟩
  | rejected =>
    obtain ⟨v, run, stopped⟩ := desc
    obtain ⟨vs, x, hs, hv, js⟩ := machine.success run
    obtain ⟨ws, _, hw, out, failed⟩ :=
      (right.inputs post (valid.append (produces v run))).success stopped
    obtain rfl := Option.some.inj (hw.symm.trans (convert_append hs hv))
    cases out
    exact ⟨ps, k, vs, body, post, valid, hs, x, js, failed⟩

theorem Matches.counterexample (h : Matches p text ds) (member : Task.pair i j ∈ Source.tasks ds)
    (bad : Source.Scalar.Counterexample text ds i j args verdict) :
    Counterexample p text ds i j args verdict :=
  (h.pair member).1.counterexample (h.pair member).2 bad

theorem Failure.excludes {v : Datum} (fault : Failure p i j vs verdict)
    (converted : args.mapM value = some vs) : ¬ Returns p i j args v := by
  rintro ⟨ws, x, hw, _, js, post⟩
  obtain rfl := Option.some.inj (hw.symm.trans converted)
  cases verdict with
  | accepted => exact fault
  | implementation => cases js.unique fault.2
  | contract =>
    obtain ⟨_, _, run, stop⟩ := fault
    cases js.unique run
    cases post.unique stop
  | rejected =>
    obtain ⟨_, run, stop⟩ := fault
    cases js.unique run
    cases post.unique stop

theorem Counterexample.refutes (bad : Counterexample p text ds i j args verdict)
    (member : Task.pair i j ∈ Source.tasks ds) : ¬ TypedProgram p text ds := by
  intro correct
  obtain ⟨_, _, _, body, _, valid, converted, failed⟩ := bad
  obtain ⟨_, _, same, _, _, law⟩ := correct.laws _ member
  cases body.symm.trans same
  obtain ⟨_, _, run⟩ := law _ valid
  exact failed.excludes converted run

def GuardCounterexample (p : Program) (text : List Nat) (ds : List Decl) (i : Nat)
    (tag : Atom) (b : Bool) : Prop :=
  ∃ pred v, Source.predicate text ds i = some pred ∧ Value.Valid v ∧ v.tag = tag ∧
    accepts pred.domain v.tag ∧ Applies p i [v] (.ok (.bool b)) ∧
    ¬ (b = true ↔ accepts pred.target v.tag)

theorem Guard.counterexample (h : Guard p text ds i)
    (bad : Source.GuardCounterexample text ds i tag b) :
    GuardCounterexample p text ds i tag b := by
  obtain ⟨pred, parsed, run⟩ := h
  obtain ⟨_, v, same, valid, name, allowed, result, wrong⟩ := bad.realized
  cases parsed.symm.trans same
  have proof := run v valid allowed
  rw [callGuard, Outcome.run_ret] at result
  rw [Option.some.inj result] at proof
  exact ⟨pred, v, parsed, valid, name, allowed, proof, wrong⟩

theorem Matches.guard_counterexample (h : Matches p text ds)
    (member : Task.guard i ∈ Source.tasks ds)
    (bad : Source.GuardCounterexample text ds i tag b) :
    GuardCounterexample p text ds i tag b :=
  (h.guard member).counterexample bad

theorem GuardCounterexample.refutes (bad : GuardCounterexample p text ds i tag b)
    (member : Task.guard i ∈ Source.tasks ds) : ¬ TypedProgram p text ds := by
  intro correct
  obtain ⟨_, v, parsed, valid, _, allowed, result, wrong⟩ := bad
  obtain ⟨_, same, law⟩ := correct.laws _ member
  cases parsed.symm.trans same
  obtain ⟨_, run, spec⟩ := law v valid allowed
  cases run.unique result
  exact wrong spec

end ECMA
