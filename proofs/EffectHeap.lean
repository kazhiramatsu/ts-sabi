import EffectProgram

/- Existing writable own data properties with bigint values. Object
   identities are stable during a block. Receivers are resolved before
   execution, and each GetValue reads the current contents. The model
   excludes creation, accessors, prototypes, proxies and computed keys
   with effects.

   The reference and assignment stages follow JSCert's JsSyntax.ref and
   JsPrettyRules.red_expr_assign_1_compound through
   red_expr_assign_4_put_value, restricted to the data-object case of
   red_spec_object_put_3_data_object. -/
namespace ECMA.Effect.Heap
open Primitive

abbrev Location := Nat
abbrev Receivers := List (Ident × Location)

structure Ref where
  base : Location
  field : Ident
  deriving DecidableEq, Repr

def resolve (env : Receivers) (receiver field : Ident) : Option Ref :=
  (env.lookup receiver).map fun loc => ⟨loc, field⟩

theorem same_target {env : Receivers} {x y : Ident} {a b : Location}
    (hx : env.lookup x = some a) (hy : env.lookup y = some b) (f g : Ident) :
    resolve env x f = resolve env y g ↔ a = b ∧ f = g := by
  simp only [resolve, hx, hy, Option.map_some, Option.some.injEq, Ref.mk.injEq]

-- The domain is fixed. Values outside it are unobservable to the block.
structure Memory where
  own : List Ref
  data : Ref → Int

def Memory.read (h : Memory) (r : Ref) : Option Int :=
  if r ∈ h.own then some (h.data r) else none

-- Raw update for a resolved target. Public writes and block execution
-- both check membership before applying this operation.
def Memory.replace (h : Memory) (r : Ref) (n : Int) : Memory :=
  { h with data := fun t => if t = r then n else h.data t }

def Memory.write (h : Memory) (r : Ref) (n : Int) : Option Memory :=
  if r ∈ h.own then some (h.replace r n) else none

variable {h h' : Memory} {r t : Ref} {n : Int}

theorem write_iff :
    h.write r n = some h' ↔ r ∈ h.own ∧ h' = h.replace r n := by
  simp [Memory.write, eq_comm]

theorem read_written (hit : h.write r n = some h') :
    h'.read r = some n := by
  obtain ⟨mem, rfl⟩ := write_iff.mp hit
  simp [Memory.read, Memory.replace, mem]

theorem read_other (hit : h.write r n = some h') (other : t ≠ r) :
    h'.read t = h.read t := by
  obtain ⟨_, rfl⟩ := write_iff.mp hit
  simp [Memory.read, Memory.replace, other]

theorem read_after_write (hit : h.write r n = some h') (other : Ref) :
    h'.read other = if other = r then some n else h.read other := by
  split
  · subst other; exact read_written hit
  · exact read_other hit (by assumption)

theorem data_written (h : Memory) (r : Ref) (n : Int) : (h.replace r n).data r = n := by
  simp [Memory.replace]

theorem data_other (h : Memory) (n : Int) (other : t ≠ r) :
    (h.replace r n).data t = h.data t := by
  simp [Memory.replace, other]

theorem write_back (h : Memory) (r : Ref) (n : Int) :
    (h.replace r n).replace r (h.data r) = h := by
  cases h
  simp only [Memory.replace, Memory.mk.injEq, true_and]
  funext k
  split <;> simp_all

-- The first digit separates property addresses from lexical names.
-- A location takes exactly one slot, so encoding never loses boundaries.
def Ref.key (r : Ref) : Ident := 0 :: r.base :: r.field
def localKey (x : Ident) : Ident := 1 :: x

theorem key_eq (x y : Ref) : x.key = y.key ↔ x = y := by
  cases x; cases y; simp [Ref.key]

theorem local_separate (x : Ident) (r : Ref) : localKey x ≠ r.key := by
  simp [localKey, Ref.key]

def Memory.names (h : Memory) : List Ident := h.own.map Ref.key

def Memory.store (h : Memory) : Store
  | 0 :: loc :: field => h.data ⟨loc, field⟩
  | _ => 0

theorem store_read (h : Memory) (r : Ref) : h.store r.key = h.data r := rfl

theorem store_replace (h : Memory) (r : Ref) (n : Int) :
    (h.replace r n).store = put h.store r.key n := by
  funext k
  match k with
  | [] | [_] | (_ + 1) :: _ :: _ => simp [Memory.store, put, Ref.key]
  | 0 :: loc :: field =>
    change (if (⟨loc,field⟩ : Ref) = r then n else h.data ⟨loc,field⟩) =
      if (⟨loc,field⟩ : Ref).key = r.key then n else h.data ⟨loc,field⟩
    simp only [key_eq]

abbrev Log := List (Ref × Int)

def encode (xs : Log) : Trace := xs.map fun (ref, v) => (ref.key, v)

def replay (h : Memory) : Log → Option Memory
  | [] => some h
  | (r, v) :: xs => (h.write r v).bind fun next => replay next xs

theorem replay_store {xs : Log} (ran : replay h xs = some h') :
    h'.own = h.own ∧ h'.store = Effect.replay h.store (encode xs) := by
  induction xs generalizing h with
  | nil => cases ran; exact ⟨rfl, rfl⟩
  | cons step rest ih =>
    obtain ⟨k, v⟩ := step
    obtain ⟨next, hit, tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_, rfl⟩ := write_iff.mp hit
    obtain ⟨domain, values⟩ := ih tail
    rw [store_replace] at values
    exact ⟨domain, values⟩

-- Only the leaves differ from ordinary scalar expressions. Property
-- loads use the current store, even when two parameters name one slot.
inductive Term where
  | undef
  | big (n : Int)
  | bool (v : Bool)
  | arg (name : Ident)
  | read (ref : Ref)
  | una (op : Unary) (e : Term)
  | bin (op : Source.Scalar.Binary) (a b : Term)
  | cond (test yes no : Term)

def Term.lower : Term → Expr
  | .undef => .lit .undef
  | .big n => .lit (.big n)
  | .bool b => .lit (.bool b)
  | .arg x => .var (localKey x)
  | .read r => .var r.key
  | .una op e => .una op e.lower
  | .bin op a b => .bin op a.lower b.lower
  | .cond c y n => .cond c.lower y.lower n.lower

def Term.reads : Term → List Ref
  | .undef | .big _ | .bool _ | .arg _ => []
  | .read r => [r]
  | .una _ e => e.reads
  | .bin _ a b => a.reads ++ b.reads
  | .cond c y n => c.reads ++ y.reads ++ n.reads

def bindings (vars : Locals) := vars.map fun (x, v) => (localKey x, v)

-- Scalar evaluation of a lowered term. The block rules below require
-- Term.Supported before using a result, including for a thrown error.
def Term.eval (h : Memory) (vars : Locals) (e : Term) : Option Completion :=
  evaluate h.names (bindings vars) h.store e.lower

private theorem lookup_store (s : Store) (keys : List Ident) (k : Ident) (present : k ∈ keys) :
    (keys.map fun p => (p, Value.big (s p))).lookup k = some (.big (s k)) := by
  induction keys with
  | nil => cases present
  | cons x xs ih =>
    by_cases same : k = x
    · subst k; exact List.lookup_cons_self
    · rw [List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr same]
      exact ih ((List.mem_cons.mp present).resolve_left same)

theorem eval_read (vars : Locals) (present : r ∈ h.own) :
    Term.eval h vars (.read r) = some (.ok (.big (h.data r))) := by
  have outside : (bindings vars).lookup r.key = none := by
    apply List.lookup_eq_none_iff.mpr
    intro p hp
    obtain ⟨⟨x, v⟩, _, rfl⟩ := List.mem_map.mp hp
    exact bne_iff_ne.mpr (Ne.symm (local_separate x r))
  have inside : r.key ∈ h.names := List.mem_map_of_mem present
  simp only [Term.eval, evaluate, Eval.expr, Term.lower, environment, List.lookup_append,
    outside, lookup_store _ _ _ inside, Option.none_or, store_read]

theorem eval_arg {vars : Locals} {x : Ident} {v : Value} (h : Memory)
    (given : vars.lookup x = some v) : Term.eval h vars (.arg x) = some (.ok v) := by
  have same : (bindings vars).lookup (localKey x) = some v := by
    induction vars with
    | nil => cases given
    | cons p vs ih =>
      obtain ⟨name, value⟩ := p
      by_cases eq : x = name
      · subst name; rw [List.lookup_cons_self] at given; cases given; exact List.lookup_cons_self
      · have ne : localKey x ≠ localKey name := by simp [localKey, eq]
        rw [List.lookup_cons, beq_eq_false_iff_ne.mpr eq] at given
        simp only [bindings, List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr ne]
        exact ih given
  simp only [Term.eval, evaluate, Term.lower, Eval.expr, environment,
    List.lookup_append, same, Option.some_or]

theorem eval_bin (h : Memory) (vars : Locals) (op : Source.Scalar.Binary) (x y : Term) :
    Term.eval h vars (.bin op x y) = Eval.seq (Term.eval h vars x) fun v =>
      Eval.right op v (Term.eval h vars y) := by rfl'

theorem eval_big (h : Memory) (vars : Locals) (n : Int) :
    Term.eval h vars (.big n) = some (.ok (.big n)) := by rfl'

def Term.Supported (h : Memory) (e : Term) := ∀ r ∈ e.reads, r ∈ h.own

instance (h : Memory) (e : Term) : Decidable (Term.Supported h e) := by
  unfold Term.Supported
  infer_instance

inductive Block where
  | ret (e : Term)
  | write (target : Ref) (rhs : Term) (tail : Block)

def Block.compound (r : Ref) (op : Source.Scalar.Binary) (rhs : Term) (next : Block) :=
  Block.write r (.bin op (.read r) rhs) next

-- A reader may discharge this stricter static domain check once,
-- including references in any unreachable suffix of the block.
def Block.accesses : Block → List Ref
  | .ret e => e.reads
  | .write r e next => r :: (e.reads ++ next.accesses)

def Block.targets : Block → List Ref
  | .ret _ => []
  | .write r _ rest => r :: rest.targets

def Block.lower : Block → Stmt
  | .ret e => .ret e.lower
  | .write r e next => .write r.key e.lower next.lower

structure Outcome where
  heap : Memory
  result : Completion
  writes : Log

def halt (h : Memory) (c : Completion) : Outcome := ⟨h, c, []⟩
def commit (r : Ref) (n : Int) (out : Outcome) : Outcome :=
  { out with writes := (r, n) :: out.writes }

def Outcome.lower (out : Outcome) : Finish :=
  ⟨out.heap.store, out.result, encode out.writes⟩

-- The new value is committed only after the right operand and the
-- arithmetic have completed. A throw discards the remaining block.
inductive Runs (vars : Locals) : Memory → Block → Outcome → Prop where
  | ret (supported : Term.Supported state rhs)
      (value : Evaluates state.names (bindings vars) state.store rhs.lower answer) :
      Runs vars state (.ret rhs) (halt state answer)
  | write (target : address ∈ state.own) (supported : Term.Supported state rhs)
      (value : Evaluates state.names (bindings vars) state.store rhs.lower (.ok (.big z)))
      (rest : Runs vars (state.replace address z) tail out) :
      Runs vars state (.write address rhs tail) (commit address z out)
  | failed (target : address ∈ state.own) (supported : Term.Supported state rhs)
      (value : Evaluates state.names (bindings vars) state.store rhs.lower (.error err)) :
      Runs vars state (.write address rhs tail) (halt state (.error err))

-- An absent, inherited or otherwise unsupported slot has no execution
-- here. RangeError from a supported division is a defined completion.
def run (vars : Locals) (h : Memory) : Block → Option Outcome
  | .ret rhs =>
    if Term.Supported h rhs then (Term.eval h vars rhs).map (halt h) else none
  | .write r rhs next => do
    if r ∈ h.own ∧ Term.Supported h rhs then
      match ← Term.eval h vars rhs with
      | .ok (.big v) => (run vars (h.replace r v) next).map (commit r v)
      | .error err => some (halt h (.error err))
      | _ => none
    else none

variable {vars : Locals} {body : Block} {out : Outcome}

theorem run_sound (ran : run vars h body = some out) : Runs vars h body out := by
  induction body generalizing h out with
  | ret rhs =>
    rw [run] at ran
    split at ran
    · obtain ⟨_, value, rfl⟩ := Option.map_eq_some_iff.mp ran
      exact .ret (by assumption) (evaluate_sound value)
    · contradiction
  | write addr rhs next ih =>
    rw [run] at ran
    split at ran
    · rename_i allowed
      obtain ⟨c, value, ran⟩ := Option.bind_eq_some_iff.mp ran
      cases c with
      | error => cases ran; exact .failed allowed.1 allowed.2 (evaluate_sound value)
      | ok v =>
        cases v <;> try contradiction
        obtain ⟨_, rest, rfl⟩ := Option.map_eq_some_iff.mp ran
        exact .write allowed.1 allowed.2 (evaluate_sound value) (ih rest)
    · contradiction

-- Lowering preserves the exact scalar interpreter result, including
-- store and trace. Every address, even an alias, uses the same key.
theorem run_lower (ran : run vars h body = some out) :
    execute h.names (bindings vars) h.store body.lower = some out.lower := by
  induction body generalizing h out with
  | ret rhs =>
    rw [run] at ran
    split at ran
    · obtain ⟨_, value, rfl⟩ := Option.map_eq_some_iff.mp ran
      unfold Term.eval at value
      rw [Block.lower, execute, value]
      rfl
    · contradiction
  | write addr rhs next ih =>
    rw [run] at ran
    split at ran
    · obtain ⟨c, value, ran⟩ := Option.bind_eq_some_iff.mp ran
      unfold Term.eval at value
      rw [Block.lower, execute, value]
      cases c with
      | error => cases ran; rfl
      | ok v =>
        cases v <;> try contradiction
        obtain ⟨_, rest, rfl⟩ := Option.map_eq_some_iff.mp ran
        simp only [Option.bind_eq_bind, Option.bind_some]
        rw [← store_replace]
        exact congrArg (Option.map (record addr.key _)) (ih rest)
    · contradiction

theorem Runs.exec (ran : Runs vars h body out) :
    Exec h.names (bindings vars) h.store body.lower out.lower := by
  induction ran with
  | ret _ value => exact .ret value
  | failed _ _ value => exact .writeError value
  | write _ _ value _ ih =>
    rw [store_replace] at ih
    exact .write value ih

theorem Runs.replay (ran : Runs vars h body out) :
    Heap.replay h out.writes = some out.heap := by
  induction ran with
  | ret | failed => rfl
  | write target _ _ _ ih =>
    simp only [commit, Heap.replay, Memory.write, target, ↓reduceIte, Option.bind_some]
    exact ih

theorem Runs.written (ran : Runs vars h body out) :
    ∀ w ∈ out.writes, w.1 ∈ h.own ∧ w.1 ∈ body.targets := by
  induction ran with
  | ret | failed => simp [halt]
  | write target _ _ _ ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | later
    · exact ⟨target, List.mem_cons_self⟩
    · exact ⟨(ih _ later).1, List.mem_cons_of_mem _ (ih _ later).2⟩

theorem Runs.unique {other : Outcome} (ran : Runs vars h body out)
    (also : Runs vars h body other) : out = other := by
  induction ran generalizing other <;> cases also <;> grind [Evaluates.unique]

theorem Runs.domain (ran : Runs vars h body out) : out.heap.own = h.own :=
  (replay_store ran.replay).1

theorem Runs.untouched (ran : Runs vars h body out) (r : Ref)
    (outside : ∀ w ∈ out.writes, w.1 ≠ r) : out.heap.read r = h.read r := by
  have fix : out.heap.data r = h.data r := by
    rw [← store_read, ← store_read, (replay_store ran.replay).2]
    apply replay_frame
    intro ev mem
    obtain ⟨⟨ref, v⟩, member, rfl⟩ := List.mem_map.mp mem
    exact fun eq => outside _ member ((key_eq ..).mp eq)
  simp only [Memory.read, ran.domain, fix]

theorem Runs.frame (ran : Runs vars h body out) (r : Ref) (outside : r ∉ body.targets) :
    out.heap.read r = h.read r :=
  ran.untouched r (fun _ member eq => outside (eq ▸ (ran.written _ member).2))

theorem Runs.other_object (ran : Runs vars h body out) (loc : Location)
    (outside : ∀ r ∈ body.targets, r.base ≠ loc) (field : Ident) :
    out.heap.read ⟨loc, field⟩ = h.read ⟨loc, field⟩ :=
  ran.frame _ (fun mem => outside _ mem rfl)

variable {rhs : Term} {tail : Block} {answer : Completion} {err : Error}

theorem run_return (support : Term.Supported h rhs) (value : Term.eval h vars rhs = some answer) :
    run vars h (.ret rhs) = some (halt h answer) := by
  simp only [run, support, ↓reduceIte, value, Option.map_some]

theorem run_write (target : r ∈ h.own) (support : Term.Supported h rhs)
    (value : Term.eval h vars rhs = some (.ok (.big n)))
    (rest : run vars (h.replace r n) tail = some out) :
    run vars h (.write r rhs tail) = some (commit r n out) := by
  simp only [run, target, support, and_self, ↓reduceIte, value, Option.bind_eq_bind,
    Option.bind_some, rest, Option.map_some]

theorem run_failed (target : r ∈ h.own) (support : Term.Supported h rhs)
    (fail : Term.eval h vars rhs = some (.error err)) (tail : Block) :
    run vars h (.write r rhs tail) = some (halt h (.error err)) := by
  simp only [run, target, support, and_self, ↓reduceIte, fail, Option.bind_eq_bind, Option.bind_some]

-- The earlier write is retained even when the second target aliases it.
theorem partial_commit {first second : Term} (left : r ∈ h.own) (right : t ∈ h.own)
    (reads : Term.Supported h first) (more : Term.Supported (h.replace r n) second)
    (success : Term.eval h vars first = some (.ok (.big n)))
    (fail : Term.eval (h.replace r n) vars second = some (.error err)) (tail : Block) :
    run vars h (.write r first (.write t second tail)) =
      some ⟨h.replace r n, .error err, [(r,n)]⟩ :=
  run_write left reads success (run_failed (h := h.replace r n) right more fail tail)

-- On statically checked blocks lowering also reflects execution. In
-- particular a scalar result with aliases is realized by one heap run.
theorem run_complete {result : Finish}
    (checked : ∀ p ∈ body.accesses, p ∈ h.own)
    (done : execute h.names (bindings vars) h.store body.lower = some result) :
    ∃ out, run vars h body = some out ∧ out.lower = result := by
  induction body generalizing h result with
  | ret rhs =>
    obtain ⟨_, value, rfl⟩ := Option.map_eq_some_iff.mp done
    exact ⟨_, run_return checked value, rfl⟩
  | write addr rhs next ih =>
    have target := checked addr List.mem_cons_self
    have reads : Term.Supported h rhs := fun p hp =>
      checked p (List.mem_cons_of_mem _ (List.mem_append_left _ hp))
    have rest : ∀ p ∈ next.accesses, p ∈ h.own := fun p hp =>
      checked p (List.mem_cons_of_mem _ (List.mem_append_right _ hp))
    rw [Block.lower, execute] at done
    obtain ⟨v, value, tail⟩ := Option.bind_eq_some_iff.mp done
    cases v with
    | error => cases tail; exact ⟨_, run_failed target reads value next, rfl⟩
    | ok v =>
      cases v <;> try contradiction
      obtain ⟨f, later, rfl⟩ := Option.map_eq_some_iff.mp tail
      rw [← store_replace] at later
      obtain ⟨out, hit, rfl⟩ := ih (h := h.replace addr _) rest later
      exact ⟨_, run_write target reads value hit, rfl⟩

theorem lower_iff {result : Finish} (checked : ∀ p ∈ body.accesses, p ∈ h.own) :
    execute h.names (bindings vars) h.store body.lower = some result ↔
      ∃ out, run vars h body = some out ∧ out.lower = result := by
  refine ⟨run_complete checked, ?_⟩
  rintro ⟨_, ran, rfl⟩
  exact run_lower ran

end ECMA.Effect.Heap
