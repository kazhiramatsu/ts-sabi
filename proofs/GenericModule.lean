import GenericPair

/- A single module can contain unary generic functions and two-input
   selectors in any order. Each declaration retains its own signature,
   instantiation and counterexample. The caller resolves one public name.
   Typed calls have the declared arity. The untyped dispatch also models
   omitted arguments as undefined and ignores surplus values. -/
namespace ECMA.GenericModules
open ECMA.Assertions (Input)
open ECMA.GenericFunctions (Refinement Within)

inductive Script where
  | unary (script : Overloads.Script)
  | pair (script : GenericPairs.Script)
  deriving DecidableEq

def Script.name : Script → List Nat
  | .unary s => s.name
  | .pair s => s.name

def Script.arity : Script → Nat
  | .unary _ => 1
  | .pair _ => 2

def Script.execute (args : List Input) : Script → Input
  | .unary s => s.execute (args.headD (.prim .undef))
  | .pair s => s.execute (args.headD (.prim .undef)) (args.tail.headD (.prim .undef))

inductive Function where
  | unary (fn : GenericFunctions.Function)
  | pair (fn : GenericPairs.Function)
  deriving DecidableEq

def Function.body : Function → Script
  | .unary f => .unary f.body
  | .pair f => .pair f.body

-- The second instantiation plays no role at a unary call.
def Function.Accepts (p q : Refinement) (args : List Input) : Function → Prop
  | .unary f => match args with
    | [x] => Within f.upper p ∧ f.argument.Accepts p x
    | _ => False
  | .pair f => match args with
    | [x, y] => f.first.Accepts p x ∧ f.second.Accepts q y
    | _ => False

def Function.Returns (p q : Refinement) (out : Input) : Function → Prop
  | .unary f => f.result.Accepts p out
  | .pair f => f.result.Accepts p q out

def Function.Valid (f : Function) :=
  ∀ p q : Refinement, ∀ args, f.Accepts p q args → f.Returns p q (f.body.execute args)

theorem Function.arity {f : Function} {p q : Refinement} {args : List Input}
    (typed : f.Accepts p q args) : args.length = f.body.arity := by
  match f, args with
  | .unary _, [_] | .pair _, [_, _] => rfl
  | .unary _, [] | .unary _, _ :: _ :: _ | .pair _, [] | .pair _, [_]
  | .pair _, _ :: _ :: _ :: _ => contradiction

inductive Witness where
  | unary (issue : GenericFunctions.Witness)
  | pair (issue : GenericPairs.Witness)
  deriving DecidableEq, Repr

def Witness.inputs : Witness → List Input
  | .unary w => [w.value]
  | .pair w => [w.first.value, w.second.value]

def Witness.left : Witness → Refinement
  | .unary w => w.inst
  | .pair w => w.first.inst

def Witness.right : Witness → Refinement
  | .unary _ => fun _ => False
  | .pair w => w.second.inst

def Witness.output : Witness → Input
  | .unary w => w.returned.value w.value
  | .pair w => w.output

def Function.verdict : Function → Option Witness
  | .unary f => f.verdict.map .unary
  | .pair f => f.verdict.map .pair

theorem Function.verdict_iff (f : Function) : f.verdict = none ↔ f.Valid := by
  cases f with
  | unary fn =>
    rw [verdict, Option.map_eq_none_iff, fn.verdict_iff]
    constructor
    · intro valid p q args
      match args with
      | [x] =>
        intro typed
        exact valid p typed.1 x typed.2
      | [] | _ :: _ :: _ => exact False.elim
    · intro valid p within x typed
      exact valid p (fun _ => False) [x] ⟨within, typed⟩
  | pair fn =>
    rw [verdict, Option.map_eq_none_iff, fn.verdict_iff]
    constructor
    · intro valid p q args
      match args with
      | [x, y] =>
        intro typed
        exact valid p q x y typed.1 typed.2
      | [] | [_] | _ :: _ :: _ :: _ => exact False.elim
    · intro valid p q x y a b
      exact valid p q [x, y] ⟨a, b⟩

def Function.Reproduces (fn : Function) (w : Witness) :=
  fn.Accepts w.left w.right w.inputs ∧ fn.body.execute w.inputs = w.output ∧
    ¬fn.Returns w.left w.right w.output

theorem Function.reproduces {f : Function} {w : Witness} (hit : f.verdict = some w) :
    f.Reproduces w := by
  cases f with
  | unary fn =>
    obtain ⟨issue, seen, rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨within, typed, _, returned, bad⟩ := GenericFunctions.Function.reproduces seen
    exact ⟨⟨within, typed⟩, returned, bad⟩
  | pair fn =>
    obtain ⟨issue, seen, rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨a, b, _, returned, bad⟩ := GenericPairs.Function.reproduces seen
    exact ⟨⟨a, b⟩, returned, bad⟩

theorem Function.Reproduces.refutes {f : Function} {w : Witness} (bad : f.Reproduces w) :
    ¬ f.Valid := by
  intro valid
  obtain ⟨typed, returned, wrong⟩ := bad
  exact wrong (returned ▸ valid _ _ _ typed)

structure File where
  functions : List Function
  deriving DecidableEq

def File.scripts (f : File) := f.functions.map Function.body
def File.names (f : File) := f.scripts.map Script.name
def File.arities (f : File) := f.scripts.map Script.arity
def File.count (f : File) := f.functions.length
def File.verdicts (f : File) := f.functions.map Function.verdict
def File.verify (f : File) := f.verdicts.all Option.isNone
def File.Valid (f : File) := ∀ fn ∈ f.functions, fn.Valid

theorem File.count_eq (f : File) :
    f.verdicts.length = f.count ∧ f.names.length = f.count ∧ f.arities.length = f.count := by
  simp [verdicts, count, names, scripts, arities]

theorem File.name_at {f : File} {i : Nat} {fn : Function} (pos : f.functions[i]? = some fn) :
    f.names[i]? = some fn.body.name := by simp [names, scripts, pos]

theorem File.arity_at {f : File} {i : Nat} {fn : Function} (pos : f.functions[i]? = some fn) :
    f.arities[i]? = some fn.body.arity := by simp [arities, scripts, pos]

theorem File.verdict_at {f : File} {i : Nat} {ans : Option Witness} :
    f.verdicts[i]? = some ans ↔ ∃ fn, f.functions[i]? = some fn ∧ fn.verdict = ans := by
  rw [verdicts, List.getElem?_map, Option.map_eq_some_iff]

theorem File.verify_iff (f : File) : f.verify = true ↔ f.Valid := by
  simp [verify, verdicts, List.all_eq_true, Function.verdict_iff, Valid]

def Function.HasInput (f : Function) :=
  ∃ (p q : Refinement) (args : List Input), f.Accepts p q args

def Function.hasInput : Function → Bool
  | .unary f => f.hasInput
  | .pair f => f.hasInput

theorem Function.hasInput_iff (f : Function) : f.hasInput = true ↔ f.HasInput := by
  cases f with
  | unary fn =>
    rw [hasInput,fn.hasInput_iff]
    constructor
    · rintro ⟨p,x,ok⟩
      exact ⟨p,p,[x],ok⟩
    · rintro ⟨p,q,args,ok⟩
      match args with
      | [x] => exact ⟨p,x,ok⟩
      | [] | _ :: _ :: _ => contradiction
  | pair fn =>
    rw [hasInput,fn.hasInput_iff]
    constructor
    · rintro ⟨p,q,x,y,ok⟩
      exact ⟨p,q,[x,y],ok⟩
    · rintro ⟨p,q,args,ok⟩
      match args with
      | [x,y] => exact ⟨p,q,x,y,ok⟩
      | [] | [_] | _ :: _ :: _ :: _ => contradiction

theorem Function.empty_valid {f : Function} (empty : ¬f.HasInput) : f.Valid :=
  fun p q args admitted => False.elim (empty ⟨p,q,args,admitted⟩)

end ECMA.GenericModules
