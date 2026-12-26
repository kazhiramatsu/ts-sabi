import EffectContract
import EffectRead

/- Source and output are decoded separately. Both readings must recover
   every binding and body, including the checks and the initial state. -/
namespace ECMA.Effect
open Primitive

def Script.initial (m : Script) : Store :=
  fun x => (m.globals.lookup x).getD 0

def Corresponds (ts js : List Nat) (m : Script) : Prop :=
  readTS ts = some m ∧ readJS js = some m

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ m, Corresponds ts js m ∧ Correct m

-- A reading of a file can be observed through every declared operation.
-- Source and target observations include the *ordered* successful writes.
def Runs (reading : Option Script) (x : Ident) (s : Store) (args : List Int)
    (out : Finish) : Prop :=
  ∃ m, reading = some m ∧ ∃ d ∈ m.decls, d.name = x ∧
    args.length = d.params.length ∧ Invoked m.names d s args out

variable {ts js : List Nat} {m other : Script} {t : Task} {s : Store}
    {args : List Int} {out : Finish} {d : Decl} {ns : List Ident}

theorem Corresponds.unique (h : Corresponds ts js m) (k : Corresponds ts js other) :
    m = other := Option.some.inj (h.1.symm.trans k.1)

theorem Corresponds.scoped (h : Corresponds ts js m) : WellScoped m :=
  readJS_scoped h.2

theorem Corresponds.runs (h : Corresponds ts js m) (x : Ident) (s : Store)
    (args : List Int) (out : Finish) :
    Runs (readTS ts) x s args out ↔ Runs (readJS js) x s args out := by
  rw [h.1, h.2]

theorem Corresponds.correct (h : Corresponds ts js m) :
    ProgramCorrect ts js ↔ Correct m := by
  constructor
  · rintro ⟨m', k, done⟩
    exact k.unique h ▸ done
  · exact fun correct => ⟨m, h, correct⟩

theorem Task.Valid.readOnly (ok : Task.Valid ns t)
    (ask : request ns t s args out = some (d, vs)) :
    d ∈ t.parts ∧ d.body.writes = [] := by
  unfold request at ask
  split at ask
  · cases ask
    exact ⟨by simp [Task.parts], ok.2.2.1⟩
  · obtain ⟨f, member, eq⟩ := Option.map_eq_some_iff.mp ask
    cases eq
    exact ⟨by simp [Task.parts, member], (ok.2.2.2.2 d (by simp [member])).2.1⟩
  · contradiction

theorem Accepted.checked (h : Accepted ns t s args out) (ok : Task.Valid ns t) :
    ∃ f ∈ t.parts, ∃ vs, request ns t s args out = some (f, vs) ∧
      Invoked ns f out.store vs (stop out.store (.ok (.bool true))) := by
  obtain ⟨f, vs, ask, ⟨final, value, events⟩, run, answer⟩ := h
  obtain ⟨mem, pure⟩ := ok.readOnly ask
  obtain ⟨unchanged, silent⟩ := Exec.pure run pure
  change final = out.store at unchanged
  change events = [] at silent
  change value = .ok (.bool true) at answer
  subst final value events
  exact ⟨f, mem, vs, ask, run⟩

theorem Accepted.outcome (h : Accepted ns t s args out) :
    (∃ v, out.result = .ok (.big v)) ∨
      (out.result = .error .rangeError ∧ t.onError ≠ none) := by
  obtain ⟨_, _, ask, _⟩ := h
  unfold request at ask
  split at ask
  · exact .inl ⟨_, by assumption⟩
  · exact .inr ⟨by assumption, fun absent => by simp [absent] at ask⟩
  · contradiction

theorem Invoked.frame (scope : WellScoped m) (hd : d ∈ m.decls)
    (run : Invoked m.names d s args out) (x : Ident) (external : x ∉ m.names) :
    out.store x = s x :=
  Exec.frame run x (fun hw => external (scope.writes hd x hw))

theorem Corresponds.call (h : Corresponds ts js m) (ok : Correct m)
    (member : t ∈ m.tasks) (s : Store) (arity : args.length = t.fn.params.length) :
    ∃ out, Runs (readTS ts) t.fn.name s args out ∧ Runs (readJS js) t.fn.name s args out ∧
      Accepted m.names t s args out ∧ out.store = replay s out.writes ∧
      ∀ x ∉ m.names, out.store x = s x := by
  obtain ⟨result, ran, accepted⟩ := ok.2 t member s args arity
  have hd : t.fn ∈ m.decls := Script.member member List.mem_cons_self
  have jsRan : Runs (readJS js) t.fn.name s args result :=
    ⟨m, h.2, t.fn, hd, rfl, arity, ran⟩
  exact ⟨result, (h.runs ..).mpr jsRan, jsRan, accepted, Exec.replay ran,
    Invoked.frame h.scoped hd ran⟩

theorem Corresponds.refuted (h : Corresponds ts js m) (member : t ∈ m.tasks)
    (violates : ¬ Law m.names t) : ¬ ProgramCorrect ts js :=
  fun ok => violates ((h.correct.mp ok).2 t member)

end ECMA.Effect
