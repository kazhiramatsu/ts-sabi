import ObjectAssignRead

/- Universal equality contracts for Object.assign over two or three
   Cell arguments. A comparison may use reference identity or the
   post-call value of either field on any argument or the result.
   Branches can depend on identity. Nullish and repeated sources are
   preserved in the call. The proof permits every alias relation. -/
namespace ECMA.Objects.Assign.Spec
open Source

inductive Role where
  | dst | src | other | result
  deriving DecidableEq

inductive Axis where
  | x | y
  deriving DecidableEq

def Axis.read (v : Values) : Axis → Int
  | .x => v.1
  | .y => v.2

structure Field where
  role : Role
  axis : Axis
  deriving DecidableEq

structure Identity where
  left : Role
  right : Role
  equal : Bool
  deriving DecidableEq

inductive Predicate where
  | identity (test : Identity)
  | fields (left right : Field)
  | both (left right : Predicate)
  | either (left right : Predicate)
  | branch (guard : Identity) (yes no : Predicate)
  deriving DecidableEq

structure Observation where
  dst : Ref
  src : Ref
  other : Ref
  result : Ref
  before : Values
  source : Values
  extra : Values
  after : Values
  deriving DecidableEq, Repr

def Observation.ref (o : Observation) : Role → Ref
  | .dst => o.dst
  | .src => o.src
  | .other => o.other
  | .result => o.result

-- Aliases of the overwritten target observe the same two new fields.
def Observation.values (o : Observation) : Role → Values
  | .dst | .result => o.after
  | .src => if o.src = o.dst then o.after else o.source
  | .other => if o.other = o.dst then o.after else o.extra

def Observation.field (o : Observation) (k : Field) := k.axis.read (o.values k.role)

def Identity.eval (o : Observation) (i : Identity) :=
  ((o.ref i.left == o.ref i.right) == i.equal)

def Predicate.eval (o : Observation) : Predicate → Bool
  | .identity test => test.eval o
  | .fields l r => o.field l == o.field r
  | .both l r => l.eval o && r.eval o
  | .either l r => l.eval o || r.eval o
  | .branch cond l r => if cond.eval o then l.eval o else r.eval o

inductive Operand where
  | param (role : Role)
  | null | undef
  deriving DecidableEq

structure File where
  name : Ident
  target : Ident
  first : Ident
  third : Option Ident
  sources : List Operand
  post : Predicate
  distinct : first ≠ target
  separate : ∀ n, third = some n → n ≠ target ∧ n ≠ first
  deriving DecidableEq

def File.ident (f : File) : Role → Ident
  | .dst | .result => f.target
  | .src => f.first
  | .other => f.third.getD f.target

def Operand.input (f : File) : Operand → Input
  | .param role => .param (f.ident role)
  | .null => .null
  | .undef => .undef

def File.program (f : File) : Assign.File :=
  ⟨f.name, f.target, f.target :: f.first :: f.third.toList, f.sources.map (Operand.input f)⟩

structure Args where
  dst : Ref
  src : Ref
  other : Ref
  deriving DecidableEq

def Args.ref (a : Args) : Role → Ref
  | .dst | .result => a.dst
  | .src => a.src
  | .other => a.other

def File.args (f : File) (env : Env) : Args :=
  ⟨env f.target, env f.first, env (f.third.getD f.target)⟩

theorem File.arg (f : File) (env : Env) (i : Role) :
    env (f.ident i) = (f.args env).ref i := by cases i <;> rfl

def Args.external (a : Args) : Operand → Option Role
  | .param i => if a.ref i = a.dst then none else some i
  | _ => none

def Args.last (a : Args) (sources : List Operand) : Role :=
  ((sources.filterMap a.external).getLast?).getD .dst

def File.observe (f : File) (a : Args) (initial : Ref → Values) : Observation :=
  ⟨a.dst, a.src, a.other, a.dst, initial a.dst, initial a.src, initial a.other,
    initial (a.ref (a.last f.sources))⟩

def File.holds (f : File) (o : Observation) := f.post.eval o

private theorem externals (f : File) (env : Env) (inputs : List Operand) :
    ((inputs.map (Operand.input f)).filterMap (Input.elsewhere env (env f.target))) =
      (inputs.filterMap (f.args env).external).map (f.args env).ref := by
  induction inputs with
  | nil => rfl
  | cons head rest ih =>
    cases head with
    | null | undef => exact ih
    | param i =>
      simp only [List.map_cons, List.filterMap_cons, Operand.input, Input.elsewhere,
        Args.external, File.arg, ih]
      have target : env f.target = (f.args env).dst := rfl
      by_cases eq : (f.args env).ref i = (f.args env).dst <;> simp [target, eq]

theorem File.last_values (f : File) (env : Env) (initial : Ref → Values) :
    lastValues env initial (env f.target) (initial (env f.target)) f.program.sources =
      (f.observe (f.args env) initial).after := by
  simp only [lastValues, program, externals, List.getLast?_map, observe, Args.last]
  cases (f.sources.filterMap (f.args env).external).getLast? <;> rfl

-- Enumerate equivalence classes of references, not values. Using two
-- arguments identifies the unused third slot with the destination.
def Args.canonical (a : Args) : Args :=
  ⟨0, if a.src = a.dst then 0 else 1,
    if a.other = a.dst then 0 else if a.other = a.src then 1 else 2⟩

def File.aliases (f : File) : List Args :=
  if f.third.isSome then [⟨0,0,0⟩, ⟨0,0,2⟩, ⟨0,1,0⟩, ⟨0,1,1⟩, ⟨0,1,2⟩]
  else [⟨0,0,0⟩, ⟨0,1,0⟩]

theorem File.covered (f : File) (env : Env) :
    (f.args env).canonical ∈ f.aliases := by
  cases h : f.third <;> simp [aliases, args, Args.canonical, h] <;> grind

theorem Args.eq_iff (a : Args) (i j : Role) :
    a.canonical.ref i = a.canonical.ref j ↔ a.ref i = a.ref j := by
  cases i <;> cases j <;> simp [canonical, ref] <;> grind

theorem Args.last_eq (a : Args) (sources : List Operand) :
    a.canonical.last sources = a.last sources := by
  have eq : a.canonical.external = a.external := by
    funext op
    cases op with
    | null | undef => rfl
    | param i =>
      have := a.eq_iff i .dst
      change a.canonical.ref i = a.canonical.dst ↔ a.ref i = a.dst at this
      simp [external, this]
  rw [last, last, eq]

-- Distinct values for each initial location and axis. If two field
-- expressions agree under these labels, they refer to the same initial
-- field and therefore agree for arbitrary bigint values.
def tags (r : Ref) : Values := (2 * Int.ofNat r, 2 * Int.ofNat r + 1)

private theorem tag_eq {a b : Ref} {i j : Axis}
    (same : i.read (tags a) = j.read (tags b)) : a = b ∧ i = j := by
  unfold Ref at *
  cases i <;> cases j <;> simp [tags, Axis.read] at * <;> omega

def Args.origin (a : Args) (sources : List Operand) (i : Role) :=
  if a.ref i = a.dst then a.last sources else i

theorem Args.origin_eq (a : Args) (sources : List Operand) (i : Role) :
    a.canonical.origin sources i = a.origin sources i := by
  have eq := a.eq_iff i .dst
  change a.canonical.ref i = a.canonical.dst ↔ a.ref i = a.dst at eq
  simp [origin, eq, last_eq]

theorem File.ref (f : File) (a : Args) (initial : Ref → Values) (i : Role) :
    (f.observe a initial).ref i = a.ref i := by cases i <;> rfl

theorem File.value (f : File) (a : Args) (initial : Ref → Values) (i : Role) :
    (f.observe a initial).values i = initial (a.ref (a.origin f.sources i)) := by
  by_cases one : a.src = a.dst <;> by_cases two : a.other = a.dst <;>
    cases i <;> simp [observe, Observation.values, Args.origin, Args.ref, one, two]

private theorem same_identity (f : File) (a : Args) (initial : Ref → Values) (test : Identity) :
    test.eval (f.observe a.canonical tags) = test.eval (f.observe a initial) := by
  have eq : (a.canonical.ref test.left == a.canonical.ref test.right) =
      (a.ref test.left == a.ref test.right) := by
    apply Bool.eq_iff_iff.mpr
    simp [Args.eq_iff]
  simp [Identity.eval, File.ref, eq]

private theorem same_field (f : File) (a : Args) (initial : Ref → Values) (l r : Field)
    (equal : (f.observe a.canonical tags).field l = (f.observe a.canonical tags).field r) :
    (f.observe a initial).field l = (f.observe a initial).field r := by
  simp only [Observation.field, File.value, Args.origin_eq] at *
  obtain ⟨slot, axis⟩ := tag_eq equal
  rw [(a.eq_iff _ _).mp slot, axis]

theorem Predicate.lift (claim : Predicate) (f : File) (a : Args) (initial : Ref → Values)
    (ok : claim.eval (f.observe a.canonical tags) = true) :
    claim.eval (f.observe a initial) = true := by
  induction claim with
  | identity test => simpa only [eval, same_identity f a initial] using ok
  | fields l r =>
    simp only [eval, beq_iff_eq] at *
    exact same_field f a initial l r ok
  | both _ _ ih jh =>
    simp only [eval, Bool.and_eq_true] at *
    exact ⟨ih ok.1, jh ok.2⟩
  | either _ _ ih jh =>
    simp only [eval, Bool.or_eq_true] at *
    exact ok.imp ih jh
  | branch test _ _ ih jh =>
    simp only [eval, same_identity f a initial] at *
    split at ok <;> simp_all

def File.env (f : File) (a : Args) : Env := fun id =>
  if id = f.target then a.dst else if id = f.first then a.src else a.other

theorem File.realized (f : File) {a : Args} (mem : a ∈ f.aliases) :
    f.args (f.env a) = a := by
  cases third : f.third with
  | none =>
    simp [aliases, third] at mem
    rcases mem with rfl | rfl <;> simp [args, env, third, f.distinct]
  | some id =>
    have separate := f.separate id third
    simp [args, env, third, f.distinct, separate.1, separate.2]

def File.bad (f : File) (a : Args) := !(f.holds (f.observe a tags))
def File.verify (f : File) := (f.aliases.find? f.bad).isNone
def File.counterexample (f : File) :=
  (f.aliases.find? f.bad).map fun a => f.observe a tags

theorem File.verify_iff (f : File) :
    f.verify = true ↔ ∀ env initial, f.holds (f.observe (f.args env) initial) = true := by
  simp only [verify, Option.isNone_iff_eq_none, List.find?_eq_none, bad, Bool.not_eq_true',
    Bool.not_eq_false]
  constructor
  · intro valid env initial
    exact f.post.lift f (f.args env) initial (valid _ (f.covered env))
  · intro valid a mem
    have h := valid (f.env a) tags
    rw [f.realized mem] at h
    exact h

def Observation.args (o : Observation) : Args := ⟨o.dst, o.src, o.other⟩

theorem File.counterexample_correct {f : File} {o : Observation}
    (hit : f.counterexample = some o) :
    o = f.observe (f.args (f.env o.args)) tags ∧ f.holds o = false := by
  obtain ⟨a, found, rfl⟩ := Option.map_eq_some_iff.mp hit
  constructor
  · change _ = f.observe (f.args (f.env a)) tags
    rw [f.realized (List.mem_of_find?_eq_some found)]
  · simpa [bad] using List.find?_some found

-- Every actual argument is a Cell, even if not selected as a source.
-- Additional heap locations are unconstrained.
def Admitted (f : File) (env : Env) (shape : Ref → Layout)
    (initial : Ref → Values) (s : Heap) :=
  ∀ i, let r := env (f.ident i); s r = (shape r).cell (initial r)

variable {f : File} {env : Env} {shape : Ref → Layout} {initial : Ref → Values} {s : Heap}

theorem Admitted.operation (ok : Admitted f env shape initial s) :
    Assign.Admitted f.program env shape initial s := by
  refine ⟨ok .dst, ?_⟩
  intro name mem _
  obtain ⟨op, _, eq⟩ := List.mem_map.mp mem
  cases op with
  | null | undef => contradiction
  | param role =>
    cases eq
    exact ok role

def readValues (o : Obj) : Option Values := do
  let some ⟨.data (.prim (.big a)) _, _, _⟩ := o.own x | none
  let some ⟨.data (.prim (.big b)) _, _, _⟩ := o.own y | none
  return (a, b)

theorem cell_values (l : Layout) (v : Values) : readValues (l.cell v) = some v := by
  rw [readValues, Layout.x, Layout.y]
  rfl

def extract (f : File) (env : Env) (s : Heap) (out : Finish Val) : Option Observation := do
  let .ok (.ref result) := out.result | none
  let a := f.args env
  return ⟨a.dst, a.src, a.other, result, ← readValues (s a.dst), ← readValues (s a.src),
    ← readValues (s a.other), ← readValues (out.heap a.dst)⟩

theorem File.extracted (ok : Admitted f env shape initial s) :
    extract f env s (f.program.outcome env shape initial s) =
      some (f.observe (f.args env) initial) := by
  have dest : s (f.args env).dst = (shape (f.args env).dst).cell (initial (f.args env).dst) := ok .dst
  have src : s (f.args env).src = (shape (f.args env).src).cell (initial (f.args env).src) := ok .src
  have other : s (f.args env).other = (shape (f.args env).other).cell (initial (f.args env).other) :=
    ok .other
  have target : env f.program.target = (f.args env).dst := rfl
  have last := f.last_values env initial
  change lastValues env initial (f.args env).dst (initial (f.args env).dst) f.program.sources = _
    at last
  simp only [extract, Assign.File.outcome, target, put_here, last, dest, src, other, cell_values]
  rfl

-- Read the actual post-state at every argument, including aliased
-- sources. The other references still have their initial values.
theorem File.fields (ok : Admitted f env shape initial s) (i : Role) :
    readValues ((f.program.outcome env shape initial s).heap (env (f.ident i))) =
      some ((f.observe (f.args env) initial).values i) := by
  have target : env f.program.target = (f.args env).dst := rfl
  have last := f.last_values env initial
  change lastValues env initial (f.args env).dst (initial (f.args env).dst) f.program.sources = _
    at last
  simp only [value, Assign.File.outcome, target, last, File.arg]
  unfold Args.origin
  split
  · rename_i same
    rw [same, put_here, cell_values]
    rfl
  · rename_i ne
    rw [put_other _ _ ne, ← File.arg, ok i, cell_values]

def witnessShape : Ref → Layout := fun _ => {}
def heap : Heap := fun i => (witnessShape i).cell (tags i)

theorem admitted (f : File) (env : Env) : Admitted f env witnessShape tags heap := fun _ => rfl

end ECMA.Objects.Assign.Spec
