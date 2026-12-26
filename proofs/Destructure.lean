import AsyncCode

/- Binding initialization for closed, immutable data literals. Array
   patterns consume ordinary dense arrays using the built-in iterator.
   Object properties are own enumerable data fields with static names.
   Only selection, arithmetic, rest and spread are observable. There are
   no identity tests, calls, mutable aliases or user-defined prototypes.

   The interpreter runs on concrete integers or on expressions over the
   caller's input. Mapping each expression to its value commutes with
   evaluation, including nested patterns and lazily chosen defaults. -/
namespace ECMA.Destructure
open AsyncFunctions

inductive Op where
  | add | sub | mul
  deriving DecidableEq

structure Algebra (α : Type) where
  lit : Int → α
  neg : α → α
  binary : Op → α → α → α

def terms : Algebra Arithmetic where
  lit := .big
  neg := .neg
  binary
    | .add => .add
    | .sub => .sub
    | .mul => .mul

def concrete : Algebra Int where
  lit := id
  neg := (-·)
  binary
    | .add => (· + ·)
    | .sub => (· - ·)
    | .mul => (· * ·)

-- Array elements are stored in iterator order. Record entries are
-- newest first, so the last assignment of a duplicate key wins.
inductive Value (α : Type) where
  | big (number : α)
  | undef
  | array
  | cons (item tail : Value α)
  | obj
  | field (name : Ident) (value fields : Value α)

namespace Value

def map (f : α → β) : Value α → Value β
  | .big n => .big (f n)
  | .undef => .undef
  | .array => .array
  | .cons x xs => .cons (x.map f) (xs.map f)
  | .obj => .obj
  | .field k v rest => .field k (v.map f) (rest.map f)

def number : Value α → Option α
  | .big n => some n
  | _ => none

def index : Value α → Nat → Option (Value α)
  | .array, _ => some .undef
  | .cons item _, 0 => some item
  | .cons _ tail, n+1 => tail.index n
  | _, _ => none

def get (k : Ident) : Value α → Option (Value α)
  | .obj => some .undef
  | .field name item rest => if k = name then some item else rest.get k
  | _ => none

def append : Value α → Value α → Option (Value α)
  | .array, later => some later
  | .cons head tail, later => (tail.append later).map (.cons head)
  | _, _ => none

def spread : Value α → Value α → Option (Value α)
  | .obj, prior | .undef, prior => some prior
  | .field k v rest, prior => (rest.spread prior).map (.field k v)
  | _, _ => none

-- Dropping every occurrence prevents an overwritten key from resurfacing
-- in the rest object when the visible property has been excluded.
def except (excluded : List Ident) : Value α → Option (Value α)
  | .obj => some .obj
  | .field k v rest =>
    let tail := rest.except excluded
    if excluded.contains k then tail else tail.map (.field k v)
  | _ => none

theorem map_number (f : α → β) (v : Value α) :
    (v.map f).number = v.number.map f := by cases v <;> rfl

theorem map_index (f : α → β) (v : Value α) (n : Nat) :
    (v.map f).index n = (v.index n).map (map f) := by
  induction v generalizing n with
  | cons _ _ _ ih => cases n with
    | zero => rfl
    | succ => exact ih _
  | _ => rfl

theorem map_get (f : α → β) (v : Value α) (k : Ident) :
    (v.map f).get k = (v.get k).map (map f) := by
  induction v with
  | field _ _ _ _ ih => simp only [map, get]; split <;> simp [ih]
  | _ => rfl

theorem map_append (f : α → β) (v later : Value α) :
    (v.map f).append (later.map f) = (v.append later).map (map f) := by
  induction v with
  | cons _ rest _ ih =>
    simp only [map, append, ih]
    cases rest.append later <;> rfl
  | _ => rfl

theorem map_spread (f : α → β) (v prior : Value α) :
    (v.map f).spread (prior.map f) = (v.spread prior).map (map f) := by
  induction v with
  | field _ _ rest _ ih =>
    simp only [map, spread, ih]
    cases rest.spread prior <;> rfl
  | _ => rfl

theorem map_except (f : α → β) (v : Value α) (keys : List Ident) :
    (v.map f).except keys = (v.except keys).map (map f) := by
  induction v with
  | field _ _ rest _ ih =>
    simp only [map, except, ih]
    split
    · rfl
    · cases rest.except keys <;> rfl
  | _ => rfl

end Value

abbrev Locals (α : Type) := Ident → Option (Value α)

def localMap (f : α → β) (locals : Locals α) : Locals β :=
  fun name => (locals name).map (Value.map f)

def withInput (name : Ident) (v : α) : Locals α :=
  fun id => if id = name then some (.big v) else none

def introduce (locals : Locals α) (name : Ident) (v : Value α) : Option (Locals α) :=
  if (locals name).isSome then none else some (fun id => if id = name then some v else locals id)

theorem map_input (f : α → β) (name : Ident) (v : α) :
    localMap f (withInput name v) = withInput name (f v) := by
  funext i
  simp only [localMap, withInput]
  split <;> rfl

theorem map_introduce (f : α → β) (locals : Locals α) (name : Ident) (v : Value α) :
    introduce (localMap f locals) name (v.map f) =
      (introduce locals name v).map (localMap f) := by
  unfold introduce
  simp only [localMap, Option.isSome_map]
  split
  · rfl
  · apply congrArg some
    funext i
    simp only [localMap]
    split <;> rfl

private theorem commute {u : Option α} {f : α → β} {g : γ → δ}
    {before : α → Option γ} {after : β → Option δ}
    (step : ∀ x, after (f x) = (before x).map g) :
    (u.map f).bind after = (u.bind before).map g := by
  cases u with
  | none => rfl
  | some => exact step _

inductive Unary where
  | neg
  | get (key : Ident)
  | atIndex (position : Nat)
  deriving DecidableEq

inductive Binary where
  | op (kind : Op)
  | item
  | arraySpread
  | field (key : Ident)
  | objectSpread
  deriving DecidableEq

def Unary.eval (a : Algebra α) (v : Value α) : Unary → Option (Value α)
  | .neg => v.number.map (fun n => .big (a.neg n))
  | .get k => v.get k
  | .atIndex n => v.index n

def Binary.eval (a : Algebra α) (l r : Value α) : Binary → Option (Value α)
  | .op kind => do return .big (a.binary kind (← l.number) (← r.number))
  | .item => some (.cons l r)
  | .arraySpread => l.append r
  | .field k => some (.field k r l)
  | .objectSpread => r.spread l

inductive Term where
  | var (name : Ident)
  | big (n : Int)
  | undef
  | array
  | obj
  | unary (op : Unary) (arg : Term)
  | binary (op : Binary) (left right : Term)
  deriving DecidableEq

def Term.eval (a : Algebra α) (locals : Locals α) : Term → Option (Value α)
  | .var name => locals name
  | .big n => some (.big (a.lit n))
  | .undef => some .undef
  | .array => some .array
  | .obj => some .obj
  | .unary op arg => do op.eval a (← arg.eval a locals)
  | .binary op l r => do op.eval a (← l.eval a locals) (← r.eval a locals)

variable (s : Effect.Store) (locals : Locals Arithmetic)

theorem Unary.specialize (op : Unary) (v : Value Arithmetic) :
    op.eval concrete (v.map (Arithmetic.eval s)) =
      (op.eval terms v).map (Value.map (Arithmetic.eval s)) := by
  cases op with
  | neg => cases v <;> rfl
  | get => exact Value.map_get ..
  | atIndex => exact Value.map_index ..

theorem Binary.specialize (op : Binary) (l r : Value Arithmetic) :
    op.eval concrete (l.map (Arithmetic.eval s)) (r.map (Arithmetic.eval s)) =
      (op.eval terms l r).map (Value.map (Arithmetic.eval s)) := by
  cases op with
  | item | field => rfl
  | arraySpread => exact Value.map_append ..
  | objectSpread => exact Value.map_spread ..
  | op kind =>
    simp only [eval, Value.map_number]
    cases l.number <;> cases r.number <;> cases kind <;> rfl

theorem Term.specialize (e : Term) :
    e.eval concrete (localMap (Arithmetic.eval s) locals) =
      (e.eval terms locals).map (Value.map (Arithmetic.eval s)) := by
  induction e with
  | var | big | undef | array | obj => rfl
  | unary op _ ih =>
    simp only [eval, ih, Option.bind_eq_bind]
    apply commute
    intro v
    exact op.specialize s v
  | binary op _ _ l r =>
    simp only [eval, l, r, Option.bind_eq_bind]
    apply commute
    intro x
    apply commute
    intro y
    exact op.specialize s x y

def Value.tail : Value α → Option (Value α)
  | .array => some .array
  | .cons _ more => some more
  | _ => none

theorem Value.map_tail (f : α → β) (v : Value α) :
    (v.map f).tail = v.tail.map (Value.map f) := by cases v <;> rfl

def choose (a : Algebra α) (env : Locals α) (fallback : Term) : Value α → Option (Value α)
  | .undef => fallback.eval a env
  | present => some present

theorem choose_specialize (fallback : Term) (v : Value Arithmetic) :
    choose concrete (localMap (Arithmetic.eval s) locals) fallback (v.map (Arithmetic.eval s)) =
      (choose terms locals fallback v).map (Value.map (Arithmetic.eval s)) := by
  cases v with
  | undef => exact fallback.specialize s locals
  | _ => rfl

inductive Pattern where
  | ignore
  | bind (name : Ident)
  | defaulted (target : Pattern) (fallback : Term)
  | arrayEnd
  | arrayMore (item tail : Pattern)
  | arrayRest (name : Ident)
  | objectEnd
  | objectMore (key : Ident) (item tail : Pattern)
  | objectRest (name : Ident)
  deriving DecidableEq

-- Array elisions consume a position. A nested object pattern starts
-- with a fresh exclusion set. Each earlier binding is visible in later
-- defaults, while the right hand side is evaluated before any binding.
def Pattern.assign (a : Algebra α) :
    Pattern → Locals α → Value α → List Ident → Option (Locals α)
  | .ignore, env, _, _ => some env
  | .bind name, env, v, _ => introduce env name v
  | .defaulted target fallback, env, v, _ => do
    let selected ← choose a env fallback v
    target.assign a env selected []
  | .arrayEnd, env, v, _ => do
    let _ ← v.tail
    some env
  | .arrayMore head rest, env, v, _ => do
    let item ← v.index 0
    let later ← v.tail
    let bound ← head.assign a env item []
    rest.assign a bound later []
  | .arrayRest name, env, v, _ => do
    let _ ← v.tail
    introduce env name v
  | .objectEnd, env, v, _ => do
    let _ ← v.except []
    some env
  | .objectMore key target rest, env, v, excluded => do
    let selected ← v.get key
    let bound ← target.assign a env selected []
    rest.assign a bound v (key :: excluded)
  | .objectRest name, env, v, excluded => do
    let remaining ← v.except excluded
    introduce env name remaining

theorem Pattern.specialize (pat : Pattern) (v : Value Arithmetic) (excluded : List Ident) :
    pat.assign concrete (localMap (Arithmetic.eval s) locals) (v.map (Arithmetic.eval s)) excluded =
      (pat.assign terms locals v excluded).map (localMap (Arithmetic.eval s)) := by
  induction pat generalizing locals v excluded with
  | ignore => rfl
  | bind name => exact map_introduce _ _ _ _
  | defaulted _ _ ih =>
    simp only [assign, choose_specialize, Option.bind_eq_bind]
    exact commute (fun _ => ih _ _ _)
  | arrayEnd | objectEnd =>
    simp only [assign, Value.map_tail, Value.map_except, Option.bind_eq_bind]
    exact commute (fun _ => rfl)
  | arrayMore _ _ first later =>
    simp only [assign, Value.map_index, Value.map_tail, Option.bind_eq_bind]
    apply commute
    intro head
    apply commute
    intro tail
    rw [first]
    exact commute (fun _ => later _ _ _)
  | arrayRest =>
    simp only [assign, Value.map_tail, Option.bind_eq_bind]
    exact commute (fun _ => map_introduce _ _ _ _)
  | objectMore _ _ _ first later =>
    simp only [assign, Value.map_get, Option.bind_eq_bind]
    apply commute
    intro item
    rw [first]
    exact commute (fun _ => later _ _ _)
  | objectRest =>
    simp only [assign, Value.map_except, Option.bind_eq_bind]
    exact commute (fun _ => map_introduce _ _ _ _)

inductive Code where
  | ret (value : Term)
  | bind (target : Pattern) (init : Term) (tail : Code)
  deriving DecidableEq

def Code.eval (a : Algebra α) (env : Locals α) : Code → Option α
  | .ret term => do (← term.eval a env).number
  | .bind pat init tail => do
    let value ← init.eval a env
    let bound ← pat.assign a env value []
    tail.eval a bound

theorem Code.specialize (code : Code) :
    code.eval concrete (localMap (Arithmetic.eval s) locals) =
      (code.eval terms locals).map (Arithmetic.eval s) := by
  induction code generalizing locals with
  | ret =>
    simp only [eval, Term.specialize, Option.bind_eq_bind]
    exact commute (fun _ => Value.map_number _ _)
  | bind pat _ _ ih =>
    simp only [eval, Term.specialize, Option.bind_eq_bind]
    apply commute
    intro item
    rw [Pattern.specialize]
    exact commute (fun _ => ih _)

def Code.compile (code : Code) (param : Ident) :=
  code.eval terms (withInput param (.var param))

def Code.run (code : Code) (param : Ident) (x : Int) :=
  code.eval concrete (withInput param x)

theorem Code.agrees {code : Code} {param : Ident} {e : Arithmetic}
    (closed : code.compile param = some e) (x : Int) :
    code.run param x = some (e.eval (Effect.put (fun _ => 0) param x)) := by
  have result := code.specialize (Effect.put (fun _ => 0) param x) (withInput param (.var param))
  unfold compile at closed
  simpa only [run, map_input, closed, Option.map_some, Arithmetic.eval, Effect.put, ↓reduceIte]
    using result

end ECMA.Destructure
