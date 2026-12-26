import GenericFunction

/- Acyclic, argument-preserving return calls between unary generics.
   Runtime dispatch uses the binding in the full module, including later
   declarations. Verification follows actual bodies through every call.
   The callee's written return type is never an evaluation rule. -/
namespace ECMA.GenericCalls
open ECMA.Assertions (Input Domain)
open ECMA.GenericFunctions (Within Refinement)
open ECMA.Overloads (Body)

abbrev Witness := GenericFunctions.Witness
abbrev Function := GenericFunctions.Function

inductive Code where
  | direct (body : Body)
  | call (target : List Nat)
  deriving DecidableEq

structure Script where
  name : List Nat
  input : List Nat
  code : Code
  deriving DecidableEq

def Script.withBody (s : Script) (b : Body) : Overloads.Script := ⟨s.name, s.input, b⟩

def Script.delegates (s : Script) :=
  match s.code with
  | .direct _ => false
  | .call _ => true

def lookup (scripts : List Script) (name : List Nat) :=
  scripts.find? fun s => s.name == name

-- The linker's limit counts declarations in a path, including its leaf.
-- Any path that fails to reach a leaf within the module is rejected.
def leaf (scripts : List Script) : Nat → Script → Option Body
  | 0, _ => none
  | fuel + 1, s => match s.code with
    | .direct body => some body
    | .call name => do
      _root_.guard (name != s.input)
      leaf scripts fuel (← lookup scripts name)

-- The term interpreter evaluates calls by lookup and passes the argument
-- unchanged. It makes no use of an upper bound or inferred type argument.
def dispatch (scripts : List Script) : Nat → Script → Input → Option Input
  | 0, _, _ => none
  | fuel + 1, s, x => match s.code with
    | .direct body => some ((s.withBody body).execute x)
    | .call name => do
      _root_.guard (name != s.input)
      dispatch scripts fuel (← lookup scripts name) x

def invoke (scripts : List Script) (name : List Nat) (x : Input) : Option Input := do
  dispatch scripts scripts.length (← lookup scripts name) x

variable {code : List Script} {s : Script} {depth : Nat} {body : Body} {v : Input}

theorem leaf_executes (hit : leaf code depth s = some body) (x : Input) :
    dispatch code depth s x = some ((s.withBody body).execute x) := by
  induction depth generalizing s with
  | zero => contradiction
  | succ fuel ih =>
    rw [leaf] at hit
    rw [dispatch]
    cases h : s.code with
    | direct b =>
      rw [h] at hit
      cases hit
      rfl
    | call name =>
      rw [h] at hit
      obtain ⟨u, fresh, rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨callee, found, done⟩ := Option.bind_eq_some_iff.mp rest
      simp only [fresh, found, Option.bind_eq_bind, Option.bind_some]
      exact ih done

theorem leaf_stable (hit : leaf code depth s = some body) {more : Nat} (enough : more ≥ depth) :
    leaf code more s = some body := by
  induction depth generalizing s more with
  | zero => contradiction
  | succ fuel ih =>
    cases more with
    | zero => contradiction
    | succ n =>
      rw [leaf] at hit ⊢
      cases h : s.code with
      | direct b => rwa [h] at hit
      | call name =>
        rw [h] at hit
        obtain ⟨u, fresh, rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨callee, found, done⟩ := Option.bind_eq_some_iff.mp rest
        simp only [fresh, found, Option.bind_eq_bind, Option.bind_some]
        exact ih done (Nat.le_of_succ_le_succ enough)

-- Erase a type variable to its upper bound in a positive argument type.
-- This is the exact union of the domains of all its instantiations.
def possible (upper : Domain) : GenericFunctions.Ty → Domain
  | .param => upper
  | .concrete d => d
  | .union l r => .union (possible upper l) (possible upper r)
  | .inter l r => .inter (possible upper l) (possible upper r)

theorem possible_exact (upper : Domain) (arg : GenericFunctions.Ty) (x : Input) :
    (possible upper arg).Accepts x ↔ arg.Accepts upper.Accepts x := by
  induction arg <;> simp_all [possible, Assertions.Domain.Accepts, GenericFunctions.Ty.Accepts]

theorem possible_iff (upper : Domain) (arg : GenericFunctions.Ty) (x : Input) :
    (possible upper arg).Accepts x ↔ ∃ t, Within upper t ∧ arg.Accepts t x := by
  rw [possible_exact]
  exact ⟨fun typed => ⟨upper.Accepts, fun _ h => h, typed⟩,
    fun ⟨_, bound, typed⟩ => arg.monotone bound x typed⟩

structure Declaration where
  script : Script
  parameter : List Nat
  upper : Domain
  argument : GenericFunctions.Ty
  result : GenericFunctions.Ty
  deriving DecidableEq

def Declaration.typed (d : Declaration) (t : Refinement) (x : Input) :=
  Within d.upper t ∧ d.argument.Accepts t x

def Declaration.domain (d : Declaration) := possible d.upper d.argument

def signature (ds : List Declaration) (name : List Nat) :=
  ds.find? fun d => d.script.name == name

def Declaration.safe (ds : List Declaration) (d : Declaration) : Bool :=
  match d.script.code with
  | .direct _ => true
  | .call name => (signature ds name).any fun target => d.domain.subset target.domain

-- Every forwarded argument is admissible at an actual instantiation of
-- the target. Return checking below is independent of this existence fact.
theorem compatible {ds : List Declaration} {d : Declaration} {name : List Nat}
    (safe : d.safe ds = true) (calls : d.script.code = .call name)
    {t : Refinement} (typed : d.typed t v) :
    ∃ target, signature ds name = some target ∧
      lookup (ds.map Declaration.script) name = some target.script ∧
      ∃ q, target.typed q v := by
  rw [Declaration.safe, calls] at safe
  obtain ⟨target, found, subset⟩ := (Option.any_eq_true ..).mp safe
  have inside : d.domain.Accepts v := (possible_iff ..).mpr ⟨t, typed⟩
  have admits := (d.domain.subset_iff target.domain).mp subset v inside
  refine ⟨target, found, ?_, (possible_iff ..).mp admits⟩
  unfold signature at found
  simp only [lookup, List.find?_map, _root_.Function.comp_def, found, Option.map_some]

def Declaration.expand (scripts : List Script) (d : Declaration) : Option Function := do
  let b ← leaf scripts scripts.length d.script
  return ⟨d.script.withBody b, d.parameter, d.upper, d.argument, d.result⟩

theorem Declaration.expanded {d : Declaration} {fn : Function} (ok : d.expand code = some fn) :
    fn.body.name = d.script.name ∧ fn.body.input = d.script.input ∧
    leaf code code.length d.script = some fn.body.body ∧
    fn.parameter = d.parameter ∧ fn.upper = d.upper ∧ fn.argument = d.argument ∧ fn.result = d.result := by
  obtain ⟨_, hit, built⟩ := Option.bind_eq_some_iff.mp ok
  cases built
  exact ⟨rfl, rfl, hit, rfl, rfl, rfl, rfl⟩

-- A successful expansion can always be followed to its target, with the
-- same leaf even when the target is used as a fresh entry point.
theorem leaf_callee {name : List Nat} (done : leaf code depth s = some body)
    (call : s.code = .call name) :
    name ≠ s.input ∧ ∃ target, lookup code name = some target ∧
      leaf code depth target = some body := by
  cases depth with
  | zero => contradiction
  | succ n =>
    rw [leaf, call] at done
    obtain ⟨_, fresh, rest⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨target, found, result⟩ := Option.bind_eq_some_iff.mp rest
    have outside : name ≠ s.input := by
      intro eq
      simp [_root_.guard, eq] at fresh
    exact ⟨outside, target, found, leaf_stable result (Nat.le_succ n)⟩

structure File where
  declarations : List Declaration
  expanded : GenericFunctions.File
  deriving DecidableEq

def File.scripts (f : File) := f.declarations.map Declaration.script
def File.functions (f : File) := f.expanded.functions
def File.names (f : File) := f.expanded.names
def File.count (f : File) := f.expanded.count
def File.verdicts (f : File) := f.expanded.verdicts
def File.verify (f : File) := f.expanded.verify
def File.Valid (f : File) := f.expanded.Valid

theorem File.count_eq (f : File) : f.verdicts.length = f.count ∧ f.names.length = f.count :=
  f.expanded.count_eq

theorem File.name_at {f : File} {i : Nat} {fn : Function} (pos : f.functions[i]? = some fn) :
    f.names[i]? = some fn.body.name := GenericFunctions.File.name_at pos

theorem File.verdict_at {f : File} {i : Nat} {ans : Option Witness} :
    f.verdicts[i]? = some ans ↔ ∃ fn, f.functions[i]? = some fn ∧ fn.verdict = ans :=
  GenericFunctions.File.verdict_at

theorem File.verify_iff (f : File) : f.verify = true ↔ f.Valid := f.expanded.verify_iff

def Linked (f : File) :=
  f.declarations.mapM (Declaration.expand f.scripts) = some f.functions

private theorem zip {ds : List Declaration} {functions : List Function}
    (ok : ds.mapM (Declaration.expand code) = some functions) :
    ds.length = functions.length ∧
    ds.map (fun d => d.script.name) = functions.map (fun f => f.body.name) ∧
    ∀ i : Nat, ds[i]?.bind (Declaration.expand code) = functions[i]? := by
  induction ds generalizing functions with
  | nil => cases ok; simp
  | cons d ds ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨fn, first, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨fs, next, done⟩ := Option.bind_eq_some_iff.mp rest
    cases done
    obtain ⟨length, names, each⟩ := ih next
    refine ⟨by simp [length], by simp [names, (Declaration.expanded first).1], ?_⟩
    rintro (_ | i)
    · exact first
    · exact each i

variable {f : File} {fn : Function} {i : Nat}

theorem Linked.count (h : Linked f) : f.declarations.length = f.count := (zip h).1

theorem Linked.names (h : Linked f) : f.scripts.map Script.name = f.names := by
  simpa only [File.functions, File.names, File.scripts, GenericFunctions.File.names, GenericFunctions.File.scripts,
    List.map_map, _root_.Function.comp_def] using (zip h).2.1

theorem Linked.slot (h : Linked f) (pos : f.functions[i]? = some fn) :
    ∃ d, f.declarations[i]? = some d ∧ d.expand f.scripts = some fn :=
  Option.bind_eq_some_iff.mp (((zip h).2.2 i).trans pos)

theorem Linked.entry (h : Linked f) (pos : f.functions[i]? = some fn) :
    ∃ s, f.scripts[i]? = some s ∧ fn.body.name = s.name ∧ fn.body.input = s.input ∧
      leaf f.scripts f.scripts.length s = some fn.body.body := by
  obtain ⟨d, slot, expanded⟩ := h.slot pos
  obtain ⟨name, input, leaf, _⟩ := Declaration.expanded expanded
  exact ⟨d.script, by simp [File.scripts, slot], name, input, leaf⟩

end ECMA.GenericCalls
