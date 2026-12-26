import ObjectGraphFilter

/- Capture the reference of an assignment's left-hand side before its
   right-hand side. For Object.assign, evaluate all argument paths
   before letting the first source modify the target. -/
namespace ECMA.Objects.Graph
open Script (Linear number)

def capture (vars : Vars Val) : List Path → Action (List Val)
  | [] => ret []
  | p :: rest => do
    let v ← p.eval vars
    let tail ← capture vars rest
    ret (v :: tail)

theorem capture_at {s : Store} {env : Symbols} {paths : List Path} {refs : List Ref}
    (ok : paths.mapM (Path.address s env) = some refs) (x : Int) :
    capture (concrete x env) paths (heap s x) = some ⟨heap s x, .ok (refs.map Val.ref), []⟩ := by
  induction paths generalizing refs with
  | nil => cases ok; rfl
  | cons p rest ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨r, h, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨rs, tail, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact bind_ok (ys := []) (Path.ref_at h x)
      (bind_ok (ys := []) (ih tail) rfl)


inductive Stmt where
  | recordSource (path : Path) (addr : Ref)
  | bind (id : Nat) (rhs : Term)
  | spread (id : Nat) (dst : Ref) (mode : Spread) (source : Path)
  | merge (id : Nat) (dst : Ref) (spec : Merge)
  | mutate (receiver : Ref) (length : Nat) (op : ArrayOps.Mutation)
  | copyArray (src dst : Ref) (length : Nat) (op : ArrayOps.Copy)
  | patchArray (src dst : Ref) (length : Nat) (op : ArrayOps.Patch)
  | foldArray (id : Nat) (src : Ref) (length : Nat) (op : ArrayOps.Fold)
  | forEach (src : Ref) (length : Nat) (op : ArrayOps.Each)
  | mapArray (src dst : Ref) (length : Nat) (op : ArrayOps.Mapper)
  | filterArray (src dst : Ref) (length : Nat) (op : ArrayOps.Predicate)
  | joinArray (src dst : Ref) (op : ArrayOps.Join)
  | init (dst : Ref) (spec : Merge)
  | set (target : Path) (k : Key) (rhs : Term)
  | assignResult (app : Application)
  | assign (target : Path) (sources : List Path)
  deriving DecidableEq, Repr

def Application.reduce (s : Store) (env : Symbols) (a : Application) : Option Frame := do
  let dst ← a.target.base.address s env
  let refs ← a.args.mapM (Path.address s env)
  if a.target.ready s env a.args refs then
    return ⟨← a.target.plan s dst refs, bindVar env a.id (.ref dst)⟩
  else none

def Application.exec (vars : Vars Val) (a : Application) : Action (Vars Val) := do
  let dst ← a.target.base.receiver vars
  let values ← capture vars a.args
  let result ← objectAssign a.target.methods dst values
  ret (bindVar vars a.id result)

private theorem Application.finish {s : Store} {env : Symbols} {a : Application}
    {dst : Ref} {refs : List Ref} {d : Delta}
    (target : a.target.base.address s env = some dst)
    (sources : a.args.mapM (Path.address s env) = some refs)
    (x : Int) (copied : objectAssign a.target.methods dst (refs.map Val.ref) (heap s x) =
      some (d.out x (.ref dst))) :
    a.exec (concrete x env) (heap s x) =
      some (d.out x (concrete x (bindVar env a.id (.ref dst)))) := by
  apply bind_ok (ys := d.events x) (Path.address_at target x)
  apply bind_ok (ys := d.events x) (capture_at sources x)
  simp only [concrete_bind, Point.eval]
  have h := bind_ok (next := fun v => ret (bindVar (concrete x env) a.id v))
    (r := .ok (bindVar (concrete x env) a.id (.ref dst)))
    (ys := []) (u := heap d.store x) copied rfl
  simp only [List.append_nil] at h
  exact h

theorem Application.exact {s : Store} {env : Symbols} {a : Application} {d : Frame}
    (ok : a.reduce s env = some d) :
    Layout s d.delta.store ∧ ∀ x, a.exec (concrete x env) (heap s x) = some (d.out x) := by
  obtain ⟨dst, target, more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨refs, sources, rest⟩ := Option.bind_eq_some_iff.mp more
  split at rest
  · obtain ⟨delta, applied, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨layout, ran⟩ := Target.exact applied
    exact ⟨layout, fun x => Application.finish target sources x (ran x)⟩
  · contradiction

-- Evaluate the full call again with an empty target, including every
-- source expression and the binding of the returned reference.
theorem Application.from_empty {s : Store} {env : Symbols} {a : Application} {d : Frame}
    {dst : Ref} (ok : a.reduce s env = some d) (new : a.target = .fresh dst) :
    d.vars a.id = some (.ref dst) ∧ ∀ x,
      a.exec (concrete x env) (put (heap s x) dst {proto := some 0}) = some (d.out x) := by
  obtain ⟨addr, target, more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨refs, _, rest⟩ := Option.bind_eq_some_iff.mp more
  rw [new] at target
  cases target
  split at rest
  · rename_i ready
    obtain ⟨delta, applied, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rw [new] at applied ready
    have sources := beq_iff_eq.mp ready
    refine ⟨by simp [bindVar], fun x => ?_⟩
    rw [← Fresh.allocated_empty]
    apply Application.finish (a := a) (d := delta) (by rw [new]; rfl) sources x
    rw [Fresh.allocated_empty, new]
    exact ((Fresh.exact applied).2 x).2
  · contradiction

def Stmt.reduce (s : Store) (env : Symbols) : Stmt → Option Frame
  | .recordSource p addr =>
    if p.address s env = some addr then some ⟨.keep s, env⟩ else none
  | .bind id rhs => (Update.bind id rhs).reduce s env
  | .spread id dst mode source => do
    let src ← source.address s env
    return ⟨← mode.reduce s dst src, bindVar env id (.ref dst)⟩
  | .merge id dst m => do
    return ⟨← m.reduce s env dst, bindVar env id (.ref dst)⟩
  | .mutate dst n op => do
    return ⟨← op.reduce s env dst n, env⟩
  | .copyArray src dst n op => do
    return ⟨← op.reduce s env src dst n, env⟩
  | .patchArray src dst n op => do
    return ⟨← op.reduce s env src dst n, env⟩
  | .foldArray id src n op => op.bind s env src n id
  | .forEach src n op => op.reduce s env src n
  | .mapArray src dst n op => do
    return ⟨← op.reduce s env src dst n, env⟩
  | .filterArray src dst n op => do
    return ⟨← op.filter s env src dst n, env⟩
  | .joinArray src dst op => do
    return ⟨← op.reduce s env src dst, env⟩
  | .init dst m => do
    return ⟨← m.reduce s env dst, env⟩
  | .set target k rhs => (Update.set target k rhs).reduce s env
  | .assignResult a => a.reduce s env
  | .assign target sources => do
    let r ← target.address s env
    let refs ← sources.mapM (Path.address s env)
    return ⟨← Graph.assign r s refs, env⟩

def Stmt.exec (x : Int) (vars : Vars Val) : Stmt → Action (Vars Val)
  | .recordSource p addr => do
    let actual ← p.receiver vars
    if actual = addr then ret vars else unsupported
  | .bind id rhs => (Update.bind id rhs).exec x vars
  | .spread id dst mode source => do
    let src ← source.receiver vars
    mode.exec dst src
    ret (bindVar vars id (.ref dst))
  | .merge id dst m => do
    m.exec x vars dst
    ret (bindVar vars id (.ref dst))
  | .mutate dst n op => do
    let _ ← op.exec x vars dst n
    ret vars
  | .copyArray src dst n op => do
    let _ ← op.exec x vars src dst n
    ret vars
  | .patchArray src dst n op => do
    let _ ← op.exec x vars src dst n
    ret vars
  | .foldArray id src n op => op.assign x vars src n id
  | .forEach src n op => op.exec x vars src n
  | .mapArray src dst n op => do
    let _ ← op.exec x vars src dst n
    ret vars
  | .filterArray src dst n op => do
    let _ ← op.exec x vars src dst n
    ret vars
  | .joinArray src dst op => do
    let _ ← op.exec x vars src dst
    ret vars
  | .init dst m => do
    m.exec x vars dst
    ret vars
  | .set target k rhs => (Update.set target k rhs).exec x vars
  | .assignResult a => a.exec vars
  | .assign target sources => do
    let r ← target.receiver vars
    let values ← capture vars sources
    let _ ← objectAssign dispatch r values
    ret vars

-- Destructuring assignment captures an object once. Later writes can
-- redirect its source path. The same reference is used to obtain each
-- subsequent property or iterator element from the current heap.
theorem Stmt.source_once {s : Store} {env : Symbols} {p : Path} {r : Ref}
    (hit : p.address s env = some r) (x : Int) (next : Ref → Action α) :
    (p.receiver (concrete x env) >>= next) (heap s x) =
    ((Stmt.recordSource p r).exec x (concrete x env) >>= fun _ => next r) (heap s x) := by
  have read := Path.address_at hit x
  have issued : (Stmt.recordSource p r).exec x (concrete x env) (heap s x) =
      some ⟨heap s x, .ok (concrete x env), []⟩ :=
    bind_ok (ys := []) read (by simp [ret])
  change bindAction (p.receiver (concrete x env)) next (heap s x) =
    bindAction ((Stmt.recordSource p r).exec x (concrete x env)) _ (heap s x)
  simp [bindAction, read, issued]

-- Capturing an object copies its reference exactly. A lexical update
-- has no write event, no heap effect and no effect on other slots.
theorem Stmt.binding {s : Store} {env : Symbols} {rhs : Term} {v : Point Linear}
    (ready : rhs.reduce s env = some v) (id : Nat) (x : Int) :
    (Stmt.bind id rhs).exec x (concrete x env) (heap s x) =
      some ⟨heap s x, .ok (bindVar (concrete x env) id (v.eval (number x))), []⟩ :=
  bind_ok (ys := []) (Term.at_input ready x) rfl

theorem Stmt.captures {s : Store} {env : Symbols} {p : Path} {r : Ref}
    (points : p.address s env = some r) (id : Nat) (x : Int) :
    (Stmt.bind id (.path p)).exec x (concrete x env) (heap s x) =
      some ⟨heap s x, .ok (bindVar (concrete x env) id (.ref r)), []⟩ :=
  bind_ok (ys := []) (Path.ref_at points x) rfl

theorem binding_frame {vars : Vars α} {id other : Nat} {v : α} (ne : other ≠ id) :
    bindVar vars id v other = vars other := by simp [bindVar, ne]

def steps (s : Store) (env : Symbols) : List Stmt → Option Frame
  | [] => some ⟨Delta.keep s, env⟩
  | stmt :: rest => do
    let a ← stmt.reduce s env
    let b ← steps a.delta.store a.vars rest
    return ⟨a.delta.thenDo b.delta, b.vars⟩

def run (x : Int) (vars : Vars Val) : List Stmt → Action (Vars Val)
  | [] => ret vars
  | stmt :: rest => do
    let next ← stmt.exec x vars
    run x next rest

theorem Stmt.exact {s : Store} {env : Symbols} {stmt : Stmt} {d : Frame}
    (ok : stmt.reduce s env = some d) :
    Layout s d.delta.store ∧ ∀ x, stmt.exec x (concrete x env) (heap s x) = some (d.out x) := by
  cases stmt with
  | recordSource p addr =>
    simp only [Stmt.reduce] at ok
    split at ok
    · rename_i hit
      cases ok
      refine ⟨Layout.refl _, fun x => ?_⟩
      exact bind_ok (ys := []) (Path.address_at hit x) (by simp [ret, Delta.keep])
    · contradiction
  | bind id rhs => exact Update.exact (update := .bind id rhs) ok
  | spread id dst mode source =>
    obtain ⟨src, path, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨delta, copied, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨layout, ran⟩ := Spread.exact copied
    refine ⟨layout, fun x => ?_⟩
    apply bind_ok (ys := delta.events x) (Path.address_at path x)
    have committed := continue_env (ran x) (bindVar env id (.ref dst))
    simp only [concrete_bind, Point.eval] at committed ⊢
    exact committed
  | merge id dst m =>
    obtain ⟨delta, copied, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨layout, ran⟩ := Merge.exact copied
    refine ⟨layout, fun x => ?_⟩
    have committed := continue_env (ran x) (bindVar env id (.ref dst))
    simp only [Frame.out, concrete_bind, Point.eval] at committed ⊢
    exact committed
  | mutate dst n op =>
    obtain ⟨delta, applied, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨layout, ran⟩ := ArrayOps.Mutation.exact applied
    exact ⟨layout, fun x => continue_env (ran x) env⟩
  | copyArray src dst n op =>
    obtain ⟨delta, applied, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨layout, ran⟩ := ArrayOps.Copy.exact applied
    exact ⟨layout, fun x => continue_env (ran x) env⟩
  | patchArray src dst n op =>
    obtain ⟨delta, applied, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨layout, ran⟩ := ArrayOps.Patch.exact applied
    exact ⟨layout, fun x => continue_env (ran x) env⟩
  | foldArray _ _ _ _ => exact ArrayOps.Fold.bind_exact ok
  | forEach _ _ _ => exact ArrayOps.Each.exact ok
  | mapArray src dst n op =>
    obtain ⟨delta, applied, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨layout, ran⟩ := ArrayOps.Mapper.exact applied
    exact ⟨layout, fun x => continue_env (ran x) env⟩
  | filterArray src dst n op =>
    obtain ⟨delta, applied, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨layout, ran⟩ := ArrayOps.Predicate.exact applied
    exact ⟨layout, fun x => continue_env (ran x) env⟩
  | joinArray src dst op =>
    obtain ⟨delta, applied, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨layout, ran⟩ := ArrayOps.Join.exact applied
    exact ⟨layout, fun x => continue_env (ran x) env⟩
  | init dst m =>
    obtain ⟨delta, copied, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨layout, ran⟩ := Merge.exact copied
    exact ⟨layout, fun x => continue_env (ran x) env⟩
  | set target k rhs => exact Update.exact (update := .set target k rhs) ok
  | assignResult => exact Application.exact ok
  | assign target sources =>
    obtain ⟨r, lhs, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨refs, all, more⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨delta, assigned, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨layout, ran⟩ := assign_exact assigned
    refine ⟨layout, fun x => ?_⟩
    apply bind_ok (ys := delta.events x) (Path.address_at lhs x)
    apply bind_ok (ys := delta.events x) (capture_at all x)
    exact continue_env (ran x) env

theorem steps_exact {s : Store} {env : Symbols} {stmts : List Stmt} {d : Frame}
    (ok : steps s env stmts = some d) :
    Layout s d.delta.store ∧ ∀ x, run x (concrete x env) stmts (heap s x) = some (d.out x) := by
  induction stmts generalizing s env d with
  | nil => cases ok; exact ⟨Layout.refl _, fun _ => rfl⟩
  | cons stmt rest ih =>
    obtain ⟨a, first, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, later, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨u, head⟩ := Stmt.exact first
    obtain ⟨v, tail⟩ := ih later
    exact ⟨u.trans v, fun x => bind_ok (head x) (tail x)⟩

-- Lowering nested aggregates initializes only private destinations
-- before the outer binding is introduced. No source alias is rebound
-- and every cell below the first private address is preserved.
def Initializers (first : Ref) (stmts : List Stmt) :=
  ∀ stmt ∈ stmts, ∃ dst m, stmt = .init dst m ∧ first ≤ dst

theorem Initializers.frame {s : Store} {env : Symbols} {stmts : List Stmt} {d : Frame}
    {first : Ref} (init : Initializers first stmts) (ok : steps s env stmts = some d) :
    d.vars = env ∧ ∀ r, r < first → d.delta.store r = s r := by
  induction stmts generalizing s env d with
  | nil => cases ok; exact ⟨rfl, fun _ _ => rfl⟩
  | cons stmt rest ih =>
    obtain ⟨dst, m, rfl, fresh⟩ := init stmt (by simp)
    obtain ⟨a, head, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨step, reduced, eq⟩ := Option.bind_eq_some_iff.mp head
    cases eq
    obtain ⟨g, got, _⟩ := Option.bind_eq_some_iff.mp reduced
    obtain ⟨b, later, last⟩ := Option.bind_eq_some_iff.mp more
    cases last
    obtain ⟨kept, unchanged⟩ := ih (fun st mem => init st (List.mem_cons_of_mem _ mem)) later
    refine ⟨kept, fun r lt => (unchanged r lt).trans ?_⟩
    exact (Merge.shallow reduced got).2 r (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt fresh))

theorem Initializers.execute {s : Store} {env : Symbols} {stmts : List Stmt} {d : Frame}
    {first : Ref} (init : Initializers first stmts) (ok : steps s env stmts = some d) (x : Int) :
    run x (concrete x env) stmts (heap s x) = some (d.delta.out x (concrete x env)) ∧
    ∀ r, r < first → heap d.delta.store x r = heap s x r := by
  obtain ⟨kept, unchanged⟩ := init.frame ok
  refine ⟨?_, fun r h => ?_⟩
  · simpa only [Frame.out, kept] using (steps_exact ok).2 x
  · simp only [heap, unchanged r h]

structure Program where
  cells : List (Cell Locals.Expr)
  stmts : List Stmt
  result : Term
  deriving DecidableEq

structure Summary where
  final : Delta
  value : Linear

def Summary.out (summary : Summary) (x : Int) :=
  summary.final.out x (number x summary.value)

def Program.summary (p : Program) : Option Summary := do
  let d ← steps (start p.cells) empty p.stmts
  let point ← p.result.reduce d.delta.store d.vars
  let n ← point.scalar
  return ⟨d.delta, n⟩

def Program.invoke (p : Program) (x : Int) : Action Int := do
  let vars ← run x empty p.stmts
  Script.requireBig (← p.result.eval x vars)

def Program.execute (p : Program) (x : Int) := p.invoke x (allocate p.cells x)

theorem Program.exact {p : Program} {m : Summary} (ok : p.summary = some m) :
    Layout (start p.cells) m.final.store ∧ ∀ x, p.execute x = some (m.out x) := by
  obtain ⟨d, all, result⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨point, value, rest⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨n, scalar, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases point with
  | ref => contradiction
  | value v =>
    cases scalar
    cases eq
    obtain ⟨layout, ran⟩ := steps_exact all
    refine ⟨layout, fun x => ?_⟩
    rw [execute, allocated]
    have finish := bind_ok (next := Script.requireBig) (u := heap d.delta.store x)
      (r := .ok (number x n)) (ys := []) (Term.at_input value x) rfl
    have step := bind_ok (next := fun vars => p.result.eval x vars >>= Script.requireBig)
      (ran x) finish
    simp only [List.append_nil] at step
    exact step

theorem Program.preserved {p : Program} {m : Summary} (ok : p.summary = some m) (x : Int) (r : Ref) :
    ((m.out x).heap r).ownKeys = (allocate p.cells x r).ownKeys ∧
    ((m.out x).heap r).proto = (allocate p.cells x r).proto ∧
    (m.final.store r).size = (start p.cells r).size := by
  rw [allocated]
  have layout := (Program.exact ok).1
  exact ⟨layout.keys_eq r x x, (layout r).2.1, (layout r).1⟩

private theorem indexed {fields : Fields Linear} {items : List (Point Linear)} {n : Nat}
    (same : fields.map Prod.fst =
      ((items.zipIdx n).map (fun (v, i) => (Key.index i, v))).map Prod.fst) :
    (fields.map Prod.snd).length = items.length ∧ fields =
      ((fields.map Prod.snd).zipIdx n).map (fun (v, i) => (Key.index i, v)) := by
  induction items generalizing fields n with
  | nil =>
    simp at same
    subst fields
    simp
  | cons item items ih =>
    cases fields with
    | nil => simp at same
    | cons pair rest =>
      obtain ⟨j, v⟩ := pair
      simp only [List.zipIdx_cons, List.map_cons, List.cons.injEq] at same
      obtain ⟨len, entries⟩ := ih same.2
      simp only [List.map_cons, List.length_cons, List.zipIdx_cons, len, same.1, entries.symm,
        and_self]

theorem Layout.dense {s t : Store} {r : Ref} {items : List (Point Linear)}
    (layout : Layout s t) (atStart : s r = array items) :
    ∃ after, after.length = items.length ∧ t r = array after := by
  obtain ⟨size, proto, fields⟩ := layout r
  rw [atStart] at size proto fields
  obtain ⟨len, slots⟩ := indexed (n := 0) (items := items) fields
  refine ⟨(t r).fields.map Prod.snd, len, ?_⟩
  rw [array, len]
  conv => lhs; rw [show t r = Cell.mk (t r).proto (t r).fields (t r).size from rfl]
  conv => lhs; rw [proto, slots, size]
  rfl

theorem array_linear (items : List (Point Locals.Expr)) :
    (array items).linear = array (items.map Point.linear) := by
  simp [Cell.linear, array, List.map_map, List.zipIdx_map, Function.comp_def]

theorem Program.dense {p : Program} {m : Summary} (ok : p.summary = some m)
    {i : Nat} {items : List (Point Locals.Expr)}
    (atStart : p.cells[i]? = some (array items)) (x : Int) :
    ∃ values : List Val, values.length = items.length ∧
      (m.out x).heap (i+2) = Dense.arrayObject (some 1) values ∧
      ((m.out x).heap (i+2)).own Dense.lengthKey = some (lengthDesc items.length) := by
  have shape : start p.cells (i+2) = array (items.map Point.linear) := by
    simp [start, init, atStart, array_linear]
  obtain ⟨after, len, cell⟩ := (Program.exact ok).1.dense shape
  rw [List.length_map] at len
  refine ⟨after.map (Point.eval (number x)), by simp [len], ?_⟩
  simp only [Summary.out, Delta.out, heap, cell, array_layout]
  rw [Dense.array_length]
  simp [len, lengthDesc]


-- Run the concrete allocation of an empty Object.assign destination
-- before evaluating the call. The symbolic execution uses the checked
-- layout, and is equivalent even when later statements retain aliases.
def Stmt.direct (x : Int) (vars : Vars Val) (stmt : Stmt) : Action (Vars Val) :=
  match stmt with
  | .assignResult a => fun s =>
    match a.target with
    | .fresh dst => a.exec vars (put s dst {proto := some 0})
    | .existing _ => a.exec vars s
  | _ => stmt.exec x vars

def runDirect (x : Int) (vars : Vars Val) : List Stmt → Action (Vars Val)
  | [] => ret vars
  | stmt :: rest => do
    let next ← stmt.direct x vars
    runDirect x next rest

theorem Stmt.direct_exact {s : Store} {env : Symbols} {stmt : Stmt} {d : Frame}
    (ok : stmt.reduce s env = some d) (x : Int) :
    stmt.direct x (concrete x env) (heap s x) = some (d.out x) := by
  have regular := (Stmt.exact ok).2 x
  cases stmt with
  | assignResult a =>
    obtain ⟨id, target, args⟩ := a
    cases target with
    | existing => exact regular
    | fresh r => exact (Application.from_empty (a := ⟨id, .fresh r, args⟩) ok rfl).2 x
  | _ => exact regular

theorem direct_exact {s : Store} {env : Symbols} {stmts : List Stmt} {d : Frame}
    (ok : steps s env stmts = some d) (x : Int) :
    runDirect x (concrete x env) stmts (heap s x) = some (d.out x) := by
  induction stmts generalizing s env d with
  | nil => cases ok; rfl
  | cons stmt rest ih =>
    obtain ⟨a, first, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, later, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    exact bind_ok (Stmt.direct_exact first x) (ih later)

def Program.executeDirect (p : Program) (x : Int) :=
  (runDirect x empty p.stmts >>= fun vars =>
    p.result.eval x vars >>= Script.requireBig) (allocate p.cells x)

theorem Program.direct_same {p : Program} {m : Summary} (ok : p.summary = some m) (x : Int) :
    p.executeDirect x = p.execute x := by
  obtain ⟨d, all, _⟩ := Option.bind_eq_some_iff.mp ok
  have eq : runDirect x empty p.stmts (allocate p.cells x) =
      run x empty p.stmts (allocate p.cells x) := by
    rw [allocated]
    exact (direct_exact all x).trans ((steps_exact all).2 x).symm
  simp only [executeDirect, execute, invoke, Bind.bind, bindAction, eq]

end ECMA.Objects.Graph
