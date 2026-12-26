import JsxText
import JsxFactory

/- Classic JSX with a private, pure factory. The receiver of reduce is the
   fresh, dense rest array. Dense child spreads use the original array
   iterator. BigInt, Object.prototype and Array.prototype
   are pristine. JSX text and language attributes contain UTF-16 units.
   Spreads are fresh ordinary object literals with data properties only.
   Calls record ordered argument evaluations and the resulting prop writes,
   including overwritten writes. No other state escapes the factory. -/
namespace ECMA.JSX

inductive Field (α : Type) where
  | value (v : α)
  | language (s : Text.Units)
  | active (enabled : Bool)
  deriving DecidableEq

def Field.eval (x : Int) : Field Formula → Field Int
  | .value e => .value (e.eval x 0)
  | .language s => .language s
  | .active b => .active b

structure Props (α : Type) where
  value : Option α := none
  language : Option Text.Units := none
  active : Option Bool := none
  deriving DecidableEq

def Props.write (p : Props α) : Field α → Props α
  | .value v => { p with value := some v }
  | .language s => { p with language := some s }
  | .active b => { p with active := some b }

theorem Props.overwrite (p : Props α) (a b : α) :
    (p.write (.value a)).write (.value b) = p.write (.value b) := rfl

def Props.collect (fields : Option (List (Field α))) : Props α :=
  fields.getD [] |>.foldl Props.write {}

def Props.offset (p : Props α) (enabled : Bool) : Int :=
  Int.ofNat (p.language.getD []).length + if p.active == some true && enabled then 1 else 0

def Props.start (p : Props Int) (enabled : Bool) : Int :=
  p.value.getD 0 + p.offset enabled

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
  tag : Tag
  props : Writes
  children : List Child
  deriving DecidableEq

def Call.reduce (weight a : Int) (b : Child) : Int := a * weight + b.number

def Factory.seed (factory : Factory) (ws : Writes) : Int :=
  if ws.isNone then factory.absent else (Props.collect ws).start factory.hasFlag

def Call.total (c : Call) : Int :=
  c.children.foldl (reduce c.tag.factory.weight) (c.tag.factory.seed c.props)

def Call.result (c : Call) : Int := c.tag.finish c.total

theorem Call.order (a b : Child) (start weight : Int) :
    [a,b].foldl (Call.reduce weight) start = [b,a].foldl (Call.reduce weight) start ↔
      weight = 1 ∨ a.number = b.number := by
  have diff : (a.number - b.number) * (weight - 1) = 0 ↔
      weight = 1 ∨ a.number = b.number := by
    rw [Int.mul_eq_zero, Int.sub_eq_zero, Int.sub_eq_zero, or_comm]
  rw [← diff, Int.mul_sub, Int.mul_one, Int.sub_mul]
  simp only [List.foldl_cons, List.foldl_nil, Call.reduce, Int.add_mul]
  omega

theorem Call.seed_delta (children : List Child) (weight a b : Int) :
    children.foldl (Call.reduce weight) a - children.foldl (Call.reduce weight) b =
      (a - b) * weight ^ children.length := by
  induction children generalizing a b with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.length_cons, ih, Call.reduce,
      Int.add_sub_add_right, ← Int.sub_mul, Int.pow_succ', Int.mul_assoc]

-- Null props and the empty object stay distinguishable, including
-- through every subsequent iteration of the reducer.
theorem Call.missing_delta (name : Ident) (factory : Factory) (cs : List Child) :
    (Call.mk ⟨factory,.intrinsic name⟩ none cs).result -
      (Call.mk ⟨factory,.intrinsic name⟩ (some []) cs).result =
        factory.absent * factory.weight ^ cs.length := by
  change cs.foldl (Call.reduce factory.weight) factory.absent -
      cs.foldl (Call.reduce factory.weight) 0 = _
  rw [seed_delta, Int.sub_zero]

theorem Call.active (w : Int) (name : Ident) (cs : List Child) :
    (Call.mk ⟨.flag w,.intrinsic name⟩ (some [.active true]) cs).result -
      (Call.mk ⟨.flag w,.intrinsic name⟩ (some [.active false]) cs).result =
        w ^ cs.length := by
  change cs.foldl (Call.reduce w) 1 - cs.foldl (Call.reduce w) 0 = _
  rw [seed_delta, Int.sub_zero, Int.one_mul]

structure Evaluation where
  value : Child
  calls : List Call
  deriving DecidableEq

structure Arguments where
  values : List Child
  calls : List Call
  deriving DecidableEq

def Arguments.invoke (args : Arguments) (tag : Tag) (props : Writes) : Evaluation :=
  let c : Call := ⟨tag, props, args.values⟩
  ⟨.big c.result, args.calls ++ [c]⟩

-- A JSX-valued attribute is evaluated before the children. This case
-- has one attribute, the own data property value.
def Evaluation.asProp (v : Evaluation) (tag : Tag) (args : Arguments) : Evaluation :=
  let called := args.invoke tag (some [.value v.value.number])
  ⟨called.value, v.calls ++ called.calls⟩

def Arguments.append (a b : Arguments) : Arguments :=
  ⟨a.values ++ b.values, a.calls ++ b.calls⟩

mutual
  inductive Tree (α : Type) where
    | expr (term : Formula)
    | text (s : Text.Units)
    | node (tag : Tag) (props : α) (children : Forest α)
    | nested (tag : Tag) (argument : Tree α) (children : Forest α)
    deriving DecidableEq
  inductive Forest (α : Type) where
    | nil
    | cons (child : Tree α) (rest : Forest α)
    | spread (items rest : Forest α)
    deriving DecidableEq
end

mutual
  def Tree.lowered : Tree Attributes → Tree Argument
    | .expr e => .expr e
    | .text s => .text s
    | .node t attrs cs => .node t (lower attrs) cs.lowered
    | .nested t attr cs => .nested t attr.lowered cs.lowered
  def Forest.lowered : Forest Attributes → Forest Argument
    | .nil => .nil
    | .cons c cs => .cons c.lowered cs.lowered
    | .spread ds cs => .spread ds.lowered cs.lowered
end

mutual
  def Tree.run (props : Int → α → Writes) (x : Int) : Tree α → Evaluation
    | .expr e => ⟨.big (e.eval x 0), []⟩
    | .text s => ⟨.text s, []⟩
    | .node t attrs cs => (cs.run props x).invoke t (props x attrs)
    | .nested t attr cs => (attr.run props x).asProp t (cs.run props x)
  def Forest.run (props : Int → α → Writes) (x : Int) : Forest α → Arguments
    | .nil => ⟨[], []⟩
    | .spread ds cs => (ds.run props x).append (cs.run props x)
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
    | nested _ attr cs =>
      simp only [Tree.run, Tree.lowered, Tree.preserves x attr, Forest.preserves x cs]
  theorem Forest.preserves (x : Int) (ts : Forest Attributes) :
      ts.run attributes x = ts.lowered.run properties x := by
    cases ts with
    | nil => rfl
    | cons c cs => simp only [Forest.run, Forest.lowered, Tree.preserves x c, Forest.preserves x cs]
    | spread ds cs =>
      simp only [Forest.run, Forest.lowered, Forest.preserves x ds, Forest.preserves x cs]
end

-- Symbolic reduction to the shared affine contract checker.
def Props.formula (p : Props Formula) (enabled : Bool) : Formula :=
  .add (p.value.getD (.lit 0)) (.lit (p.offset enabled))

def Props.eval (x : Int) (p : Props Formula) : Props Int :=
  ⟨p.value.map (fun e => e.eval x 0), p.language, p.active⟩

private theorem Props.fold (x : Int) (fields : List (Field Formula)) (p : Props Formula) :
    Props.eval x (fields.foldl Props.write p) =
      (fields.map (Field.eval x)).foldl Props.write (p.eval x) := by
  induction fields generalizing p with
  | nil => rfl
  | cons field fields ih =>
    simp only [List.foldl_cons, List.map_cons, ih]
    cases field <;> rfl

theorem Props.exact (x : Int) (p : Argument) (enabled : Bool) :
    ((Props.collect p).formula enabled).eval x 0 =
      (Props.collect (properties x p)).start enabled := by
  have same : Props.eval x (Props.collect p) = Props.collect (properties x p) := by
    cases p with
    | none => rfl
    | some fields => exact Props.fold x fields {}
  rw [← same]
  unfold Props.start Props.eval Props.formula
  cases (Props.collect p).value <;> rfl

def Factory.formula (factory : Factory) (p : Argument) : Formula :=
  if p.isNone then .lit factory.absent else (Props.collect p).formula factory.hasFlag

theorem Factory.exact (factory : Factory) (p : Argument) (x : Int) :
    (factory.formula p).eval x 0 = factory.seed (properties x p) := by
  cases p with
  | none => rfl
  | some fs => exact Props.exact x (some fs) factory.hasFlag

mutual
  def Tree.formula : Tree Argument → Formula
    | .expr e => e
    | .text s => .lit (Int.ofNat s.length)
    | .node tag p cs => tag.summary (cs.fold tag.factory.weight (tag.factory.formula p))
    | .nested tag attr cs => tag.summary (cs.fold tag.factory.weight attr.formula)
  def Forest.fold (weight : Int) (acc : Formula) : Forest Argument → Formula
    | .nil => acc
    | .cons c cs => cs.fold weight (.add (.scale weight acc) c.formula)
    | .spread ds cs => cs.fold weight (ds.fold weight acc)
end

mutual
  theorem Tree.exact (x : Int) (t : Tree Argument) :
      t.formula.eval x 0 = (t.run properties x).value.number := by
    cases t with
    | expr | text => rfl
    | node tag p cs =>
      simp only [Tree.formula, Tree.run, Arguments.invoke, Child.number, Call.result, Call.total,
        Tag.exact, Forest.exact x cs, Factory.exact]
    | nested tag attr cs =>
      have same (v : Int) : tag.factory.seed (some [.value v]) = v := by
        simp [Factory.seed, Props.collect, Props.start, Props.offset, Props.write]
      simp only [Tree.formula, Tree.run, Evaluation.asProp, Arguments.invoke, Child.number,
        Call.result, Call.total, Tag.exact, Forest.exact x cs, Tree.exact x attr, same]
  theorem Forest.exact (x : Int) (ts : Forest Argument) (weight : Int) (a : Formula) :
      (ts.fold weight a).eval x 0 =
        (ts.run properties x).values.foldl (Call.reduce weight) (a.eval x 0) := by
    cases ts with
    | nil => rfl
    | spread ds cs =>
      simp only [Forest.fold, Forest.run, Arguments.append, Forest.exact x cs, Forest.exact x ds,
        List.foldl_append]
    | cons c cs =>
      simp only [Forest.fold, Forest.run, Forest.exact x cs, List.foldl_cons, Call.reduce,
        Objects.Locals.Expr.eval, Tree.exact x c, Int.mul_comm weight]
end

structure Render (α : Type) where
  name : Ident
  input : Ident
  components : List Component
  members : List Ident
  tag : Tag
  props : α
  nested : Option (Tree α)
  children : Forest α
  clauses : List Objects.Locals.Clause
  deriving DecidableEq

abbrev File := Render Attributes
abbrev Emitted := Render Argument
abbrev Observation := Objects.Locals.Observation

def Render.root (p : Render α) : Tree α :=
  match p.nested with
  | none => .node p.tag p.props p.children
  | some v => .nested p.tag v p.children

def File.lowered (f : File) : Emitted :=
  ⟨f.name, f.input, f.components, f.members, f.tag, lower f.props, f.nested.map Tree.lowered,
    f.children.lowered, f.clauses⟩

theorem File.root_lowered (f : File) : f.lowered.root = f.root.lowered := by
  simp only [lowered, Render.root]
  cases f.nested <;> rfl

def File.execute (f : File) (x : Int) := f.root.run attributes x
def Emitted.execute (f : Emitted) (x : Int) := f.root.run properties x

theorem File.compile (f : File) (x : Int) :
    f.execute x = f.lowered.execute x := by
  unfold Emitted.execute
  rw [f.root_lowered]
  exact f.root.preserves x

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
  unfold Render.root
  cases f.lowered.nested <;> rfl

theorem File.verify_iff (f : File) :
    f.verify = true ↔ ∀ x, f.holds (f.observe x) = true := f.decision.verify_iff

theorem File.counterexample_correct {f : File} {o : Observation}
    (hit : f.counterexample = some o) :
    o = f.observe o.input ∧ f.holds o = false :=
  Objects.Locals.File.counterexample_correct hit

end ECMA.JSX
