import JsxText
import ObjectLocalSpec

/- Classic JSX with a private, pure factory. The receiver of reduce is the
   fresh, dense rest array. BigInt, Object.prototype and Array.prototype
   are pristine. JSX text and language attributes contain UTF-16 units.
   Spreads are fresh ordinary object literals with data properties only.
   Calls record ordered argument evaluations and the resulting prop writes,
   including overwritten writes. No other state escapes the factory. -/
namespace ECMA.JSX

abbrev Formula := Objects.Locals.Expr

inductive Tag where
  | intrinsic (name : Ident)
  | fragment
  deriving DecidableEq

def Tag.string : Tag → Ident
  | .intrinsic name => name
  | .fragment => Source.letters "fragment"

inductive Field (α : Type) where
  | value (v : α)
  | language (s : Text.Units)
  deriving DecidableEq

def Field.eval (x : Int) : Field Formula → Field Int
  | .value e => .value (e.eval x 0)
  | .language s => .language s

structure Props (α : Type) where
  value : Option α := none
  language : Option Text.Units := none
  deriving DecidableEq

def Props.write (p : Props α) : Field α → Props α
  | .value v => { p with value := some v }
  | .language s => { p with language := some s }

theorem Props.overwrite (p : Props α) (a b : α) :
    (p.write (.value a)).write (.value b) = p.write (.value b) := rfl

def Props.collect (fields : Option (List (Field α))) : Props α :=
  fields.getD [] |>.foldl Props.write {}

def Props.start (p : Props Int) : Int :=
  p.value.getD 0 + Int.ofNat (p.language.getD []).length

inductive Attribute where
  | direct (field : Field Formula)
  | spread (fields : List (Field Formula))
  deriving DecidableEq

abbrev Attributes := List Attribute
abbrev Argument := Option (List (Field Formula))
abbrev Writes := Option (List (Field Int))

-- Source evaluation visits a spread's property values at the site of
-- the spread, before evaluating the next attribute. A missing props
-- argument becomes null. An explicit empty spread builds an object.
def writes (x : Int) : Attributes → List (Field Int)
  | [] => []
  | .direct a :: tail => a.eval x :: writes x tail
  | .spread fs :: tail => fs.map (Field.eval x) ++ writes x tail

def attributes (x : Int) (as : Attributes) : Writes :=
  if as.isEmpty then none else some (writes x as)

def properties (x : Int) (p : Argument) : Writes :=
  p.map (List.map (Field.eval x))

def Attribute.expand : Attribute → List (Field Formula)
  | .direct a => [a]
  | .spread fs => fs

def lower (as : Attributes) : Argument :=
  if as.isEmpty then none else some (as.flatMap Attribute.expand)

theorem writes_lower (x : Int) (as : Attributes) :
    writes x as = (as.flatMap Attribute.expand).map (Field.eval x) := by
  induction as with
  | nil => rfl
  | cons a _ ih => cases a <;> simp [writes, Attribute.expand, ih]

theorem attributes_lower (x : Int) (as : Attributes) :
    attributes x as = properties x (lower as) := by
  unfold attributes lower properties
  split <;> simp [writes_lower]

inductive Child where
  | big (v : Int)
  | text (s : Text.Units)
  deriving DecidableEq

def Child.number : Child → Int
  | .big v => v
  | .text s => Int.ofNat s.length

structure Call where
  tag : Ident
  props : Writes
  children : List Child
  deriving DecidableEq

def Call.reduce (a : Int) (b : Child) : Int := a * 2 + b.number

def Call.result (c : Call) : Int :=
  c.children.foldl reduce (Props.collect c.props).start

theorem Call.order (a b : Child) (start : Int) :
    [a,b].foldl Call.reduce start = [b,a].foldl Call.reduce start ↔
      a.number = b.number := by
  simp only [List.foldl_cons, List.foldl_nil, Call.reduce]
  omega

structure Evaluation where
  value : Child
  calls : List Call
  deriving DecidableEq

structure Arguments where
  values : List Child
  calls : List Call
  deriving DecidableEq

def Arguments.invoke (args : Arguments) (tag : Tag) (props : Writes) : Evaluation :=
  let c : Call := ⟨tag.string, props, args.values⟩
  ⟨.big c.result, args.calls ++ [c]⟩

mutual
  inductive Tree (α : Type) where
    | expr (term : Formula)
    | text (s : Text.Units)
    | node (tag : Tag) (props : α) (children : Forest α)
    deriving DecidableEq
  inductive Forest (α : Type) where
    | nil
    | cons (child : Tree α) (rest : Forest α)
    deriving DecidableEq
end

mutual
  def Tree.lowered : Tree Attributes → Tree Argument
    | .expr e => .expr e
    | .text s => .text s
    | .node t attrs cs => .node t (lower attrs) cs.lowered
  def Forest.lowered : Forest Attributes → Forest Argument
    | .nil => .nil
    | .cons c cs => .cons c.lowered cs.lowered
end

mutual
  def Tree.run (props : Int → α → Writes) (x : Int) : Tree α → Evaluation
    | .expr e => ⟨.big (e.eval x 0), []⟩
    | .text s => ⟨.text s, []⟩
    | .node t attrs cs => (cs.run props x).invoke t (props x attrs)
  def Forest.run (props : Int → α → Writes) (x : Int) : Forest α → Arguments
    | .nil => ⟨[], []⟩
    | .cons c cs =>
      let arg := c.run props x
      let rest := cs.run props x
      ⟨arg.value :: rest.values, arg.calls ++ rest.calls⟩
end

mutual
  theorem Tree.preserves (x : Int) (t : Tree Attributes) :
      t.run attributes x = t.lowered.run properties x := by
    cases t with
    | expr | text => rfl
    | node tag as cs =>
      simp only [Tree.run, Tree.lowered, Forest.preserves x cs, attributes_lower]
  theorem Forest.preserves (x : Int) (ts : Forest Attributes) :
      ts.run attributes x = ts.lowered.run properties x := by
    cases ts with
    | nil => rfl
    | cons c cs => simp only [Forest.run, Forest.lowered, Tree.preserves x c, Forest.preserves x cs]
end

-- Symbolic reduction to the shared affine contract checker.
def Props.formula (p : Props Formula) : Formula :=
  .add (p.value.getD (.lit 0)) (.lit (Int.ofNat (p.language.getD []).length))

def Props.eval (x : Int) (p : Props Formula) : Props Int :=
  ⟨p.value.map (fun e => e.eval x 0), p.language⟩

private theorem Props.fold (x : Int) (fields : List (Field Formula)) (p : Props Formula) :
    Props.eval x (fields.foldl Props.write p) =
      (fields.map (Field.eval x)).foldl Props.write (p.eval x) := by
  induction fields generalizing p with
  | nil => rfl
  | cons field fields ih =>
    simp only [List.foldl_cons, List.map_cons, ih]
    cases field <;> rfl

theorem Props.exact (x : Int) (p : Argument) :
    (Props.collect p).formula.eval x 0 = (Props.collect (properties x p)).start := by
  have same : Props.eval x (Props.collect p) = Props.collect (properties x p) := by
    cases p with
    | none => rfl
    | some fields => exact Props.fold x fields {}
  rw [← same]
  unfold Props.start Props.eval Props.formula
  cases (Props.collect p).value <;> rfl

mutual
  def Tree.formula : Tree Argument → Formula
    | .expr e => e
    | .text s => .lit (Int.ofNat s.length)
    | .node _ p cs => cs.fold (Props.collect p).formula
  def Forest.fold (acc : Formula) : Forest Argument → Formula
    | .nil => acc
    | .cons c cs => cs.fold (.add (.scale 2 acc) c.formula)
end

mutual
  theorem Tree.exact (x : Int) (t : Tree Argument) :
      t.formula.eval x 0 = (t.run properties x).value.number := by
    cases t with
    | expr | text => rfl
    | node tag p cs =>
      simp only [Tree.formula, Tree.run, Arguments.invoke, Child.number, Call.result,
        Forest.exact x cs, Props.exact]
  theorem Forest.exact (x : Int) (ts : Forest Argument) (a : Formula) :
      (ts.fold a).eval x 0 = (ts.run properties x).values.foldl Call.reduce (a.eval x 0) := by
    cases ts with
    | nil => rfl
    | cons c cs =>
      simp only [Forest.fold, Forest.run, Forest.exact x cs, List.foldl_cons, Call.reduce,
        Objects.Locals.Expr.eval, Tree.exact x c, Int.mul_comm 2]
end

structure Render (α : Type) where
  name : Ident
  input : Ident
  tag : Tag
  props : α
  children : Forest α
  clauses : List Objects.Locals.Clause
  deriving DecidableEq

abbrev File := Render Attributes
abbrev Emitted := Render Argument
abbrev Observation := Objects.Locals.Observation

def Render.root (p : Render α) : Tree α := .node p.tag p.props p.children

def File.lowered (f : File) : Emitted :=
  ⟨f.name, f.input, f.tag, lower f.props, f.children.lowered, f.clauses⟩

def File.execute (f : File) (x : Int) := f.root.run attributes x
def Emitted.execute (f : Emitted) (x : Int) := f.root.run properties x

theorem File.compile (f : File) (x : Int) :
    f.execute x = f.lowered.execute x := f.root.preserves x

def File.decision (f : File) : Objects.Locals.File :=
  ⟨f.name, some f.input, .ordinary (.literal none f.lowered.root.formula), f.clauses⟩

def File.observe (f : File) (x : Int) := f.decision.observe x
def File.holds (f : File) (o : Observation) := f.clauses.all (Objects.Locals.Clause.eval o)
def File.counterexample (f : File) := f.decision.counterexample
def File.verify (f : File) := f.decision.verify

theorem File.executed (f : File) (x : Int) :
    (f.execute x).value = .big (f.observe x).result := by
  rw [f.compile]
  change (f.lowered.root.run properties x).value = .big (f.lowered.root.formula.eval x 0)
  rw [Tree.exact]
  rfl

theorem File.verify_iff (f : File) :
    f.verify = true ↔ ∀ x, f.holds (f.observe x) = true := f.decision.verify_iff

theorem File.counterexample_correct {f : File} {o : Observation}
    (hit : f.counterexample = some o) :
    o = f.observe o.input ∧ f.holds o = false :=
  Objects.Locals.File.counterexample_correct hit

end ECMA.JSX
