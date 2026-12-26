import TypedErasureSyntax

set_option backward.match.sparseCases false

/-!
Type erasure for a closed fragment of pure bigint functions.
The TS functions are evaluated by a lexical environment and a recursive
expression evaluator. The simulation below uses the independent M1 machine,
including its order of argument evaluation and internal calls.
-/

namespace TypedErasure

open JsProof (Program Path Step Exec State Stack History Value)

inductive Outcome where
  | returned (x : Int)
  | rangeError
  deriving Repr

def Outcome.completion : Outcome → JsProof.Completion
  | .returned x => .ret (.big x)
  | .rangeError => .rangeError

/-- Internal calls are recorded newest first, in the common interchange format. -/
structure Answer where
  out : Outcome
  calls : History

def value (x : Int) : Answer := ⟨.returned x, []⟩

def Answer.bind (a : Answer) (next : Int → Answer) : Answer :=
  match a.out with
  | .rangeError => a
  | .returned x =>
    let b := next x
    ⟨b.out, b.calls ++ a.calls⟩

def Answer.record (a : Answer) (name : String) (x : Int) : Answer :=
  ⟨a.out, a.calls ++ [⟨name, [.big x]⟩]⟩

def divide (x y : Int) : Answer :=
  if y = 0 then ⟨.rangeError, []⟩ else value (Int.tdiv x y)

abbrev Environment := String → Int → Answer

def Expr.eval (ρ : Environment) (x : Int) : Expr → Answer
  | .arg => value x
  | .big n => value (.ofNat n)
  | .quotient a b =>
    (a.eval ρ x).bind fun left => (b.eval ρ x).bind (divide left)
  | .shortAnd a b =>
    (a.eval ρ x).bind fun left => if left = 0 then value 0 else b.eval ρ x
  | .call name actual =>
    (actual.eval ρ x).bind fun v => (ρ name v).record name v

def extend (ρ : Environment) (d : Decl) : Environment :=
  fun name => if name = d.name then fun x => d.body.eval ρ x else ρ name

/-- Each body closes over prior declarations. The simulation holds for *every*
    initial environment, since alignment checks all calls before evaluation. -/
def interpret (ds : List Decl) (initial : Environment) : Environment :=
  ds.foldl extend initial

def evaluate (ds : List Decl) : Environment := interpret ds (fun _ => value)

private def finish (k : Stack) (tr : History) (a : Answer) : State :=
  .resume a.out.completion k (a.calls ++ tr)

private theorem append {p : Program} {s t u : State}
    (left : Path p s t) (right : Path p t u) : Path p s u := by
  induction left with
  | refl => exact right
  | more step _ ih => exact .more step (ih right)

-- Propagate an abrupt completion across the pending frame; otherwise continue
-- with the BigInt value of the evaluated expression and its accumulated trace.
private theorem sequence {p : Program} {s : State} {r : Answer} {next : Int → Answer}
    {k : Stack} {tr : History} {frame : JsProof.Frame}
    (a : Path p s (finish (frame :: k) tr r))
    (b : ∀ x history, Path p (.resume (.ret (.big x)) (frame :: k) history)
      (finish k history (next x))) :
    Path p s (finish k tr (r.bind next)) := by
  cases r with
  | mk out calls =>
    cases out with
    | rangeError => exact append a (.more .abrupt .refl)
    | returned x =>
      simpa only [finish, Answer.bind, List.append_assoc] using append a (b x (calls ++ tr))

private def Represents (p : Program) (name : String) (body : Int → Answer) : Prop :=
  ∃ f, JsProof.lookup p name = some f ∧ f.name = name ∧ f.domain = [.bigint] ∧
    ∀ (x : Int) (k : Stack) (history : History),
      Path p (.eval (f.params.zip [.big x]) f.body k history) (finish k history (body x))

private def Ready (p : Program) (known : List String) (ρ : Environment) : Prop :=
  ∀ name ∈ known, Represents p name (ρ name)

-- These two short inductions avoid the stronger extensionality assumptions
-- of some convenience lemmas in the standard library.
private theorem name_mem {g : JsProof.Function} {fs : Program} (h : g ∈ fs) :
    g.name ∈ fs.map (·.name) := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

private theorem called {name : String} {keys : List String}
    (h : (keys.any fun key => decide (name = key)) = true) : name ∈ keys := by
  induction keys with
  | nil => contradiction
  | cons first rest ih =>
    by_cases e : name = first
    · subst first; exact .head _
    · apply List.Mem.tail
      apply ih
      simpa only [List.any_cons, e, decide_false, Bool.false_or] using h

private theorem expression_path {p : Program} {known : List String} {ρ : Environment}
    {param : String} {term : Expr} {e : JsProof.Expr}
    (ready : Ready p known ρ) (h : term.agrees known param e = true) :
    ∀ (x : Int) (k : Stack) (tr : History),
      Path p (.eval [(param, .big x)] e k tr) (finish k tr (term.eval ρ x)) := by
  induction term generalizing e with
  | arg =>
    cases e <;> try contradiction
    rename_i name pos
    have same : name = param := of_decide_eq_true h
    subst name
    intro x k tr
    refine .more (.var ?_) .refl
    simp [List.lookup, BEq.beq]
  | big n =>
    cases e <;> try contradiction
    rename_i v
    cases v <;> try contradiction
    rename_i i
    cases i <;> try contradiction
    rename_i m
    have same : m = n := of_decide_eq_true h
    subst m
    intro x k tr
    exact .more .lit .refl
  | quotient a b left right =>
    cases e <;> try contradiction
    rename_i op l r
    cases op <;> try contradiction
    simp only [Expr.agrees, Bool.and_eq_true] at h
    obtain ⟨hl, hr⟩ := h
    intro x k tr
    refine .more .bin ?_
    refine sequence (left hl x _ tr) ?_
    intro v t
    refine .more (.strict rfl) ?_
    refine sequence (right hr x _ t) ?_
    intro w u
    by_cases zero : w = 0
    · subst w
      exact .more (.apply .zero) .refl
    · simp only [divide, zero, ↓reduceIte]
      exact .more (.apply (.div zero ((JsProof.truncated_iff zero).mpr rfl))) .refl
  | shortAnd a b left right =>
    cases e <;> try contradiction
    rename_i op l r
    cases op <;> try contradiction
    simp only [Expr.agrees, Bool.and_eq_true] at h
    obtain ⟨hl, hr⟩ := h
    intro x k tr
    refine .more .bin ?_
    refine sequence (left hl x _ tr) ?_
    intro v t
    by_cases zero : v = 0
    · subst v
      exact .more (.andSkip rfl) .refl
    · simp only [zero, ↓reduceIte]
      exact .more (.andNext (decide_eq_true zero)) (right hr x k t)
  | call name input ih =>
    cases e <;> try contradiction
    rename_i g pos args
    cases args <;> try contradiction
    rename_i actual rest
    cases rest <;> try contradiction
    simp only [Expr.agrees, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨same, defined⟩, hx⟩ := h
    subst g
    have linked : name ∈ known := called defined
    obtain ⟨f, found, named, _, execute⟩ := ready name linked
    intro x k tr
    refine .more (.firstArg found) ?_
    refine sequence (ih hx x _ tr) ?_
    intro v t
    refine .more .enterBody ?_
    simpa [finish, JsProof.enter, Answer.record, List.append_assoc, named] using
      execute v k (⟨name, [.big v]⟩ :: t)

private theorem unary {ks} (h : unaryBigint ks = true) : ks = [.bigint] := by
  cases ks <;> try contradiction
  rename_i k rest
  cases k <;> try contradiction
  cases rest <;> first | rfl | contradiction

private theorem table {p fs : Program} {ds : List Decl} {known : List String}
    {ρ : Environment} (ready : Ready p known ρ)
    (found : ∀ f ∈ fs, JsProof.lookup p f.name = some f)
    (aligned : align known ds fs = true) :
    ∀ name, name ∈ known ∨ name ∈ fs.map (·.name) →
      Represents p name (interpret ds ρ name) := by
  induction ds generalizing known fs ρ with
  | nil =>
    cases fs <;> try contradiction
    intro name mem
    exact ready name (by simpa using mem)
  | cons d ds ih =>
    cases fs <;> try contradiction
    rename_i f fs
    simp only [align, Bool.and_eq_true, decide_eq_true_eq] at aligned
    obtain ⟨⟨⟨⟨⟨named, _⟩, params⟩, domain⟩, body⟩, rest⟩ := aligned
    have extended : Ready p (d.name :: known) (extend ρ d) := by
      intro s mem
      by_cases eq : s = d.name
      · subst s
        refine ⟨f, named.symm ▸ found f (.head _), named.symm, unary domain, ?_⟩
        intro x k tr
        simpa [extend, params] using expression_path ready body x k tr
      · have old := ready s ((List.mem_cons.mp mem).resolve_left eq)
        simpa [extend, eq] using old
    intro name mem
    refine ih extended (fun g hg => found g (.tail _ hg)) rest name ?_
    simp only [List.map_cons, List.mem_cons, named] at mem ⊢
    exact mem.elim (fun h => .inl (.inr h))
      (fun h => h.elim (fun a => .inl (.inl a)) .inr)

private theorem names {file js spec : String} {p : Program}
    (bound : JsProof.Bound file js spec p) : (p.map (·.name)).Nodup := by
  obtain ⟨ds, es, _, _, projected, _, _, _, same⟩ := bound
  subst ds
  simpa [List.map_map, Function.comp_def] using same.1

private theorem foundFirst (a : JsProof.Function) (as : Program) :
    JsProof.lookup (a :: as) a.name = some a := by
  unfold JsProof.lookup
  apply List.find?_cons_of_pos
  exact decide_eq_true (show a.name = a.name from rfl)

private theorem foundLater (a : JsProof.Function) (as : Program) (name : String)
    (ne : a.name ≠ name) : JsProof.lookup (a :: as) name = JsProof.lookup as name := by
  unfold JsProof.lookup
  apply List.find?_cons_of_neg
  exact fun h => ne (of_decide_eq_true h)

private theorem lookup_at {p : Program} (unique : (p.map (·.name)).Nodup) :
    ∀ f ∈ p, JsProof.lookup p f.name = some f := by
  induction p with
  | nil => intro f mem; cases mem
  | cons a as ih =>
    have distinct := List.nodup_cons.mp unique
    intro f mem
    rcases List.mem_cons.mp mem with eq | tail
    · subst f
      exact foundFirst a as
    · have ne : a.name ≠ f.name := by
        intro eq
        apply distinct.1
        change a.name ∈ as.map (·.name)
        rw [eq]
        exact name_mem tail
      exact (foundLater a as f.name ne).trans (ih distinct.2 f tail)

variable {ts file js spec : String} {p : Program} {f : JsProof.Function} {ds : List Decl}

private theorem linked (aligned : align [] ds p = true)
    (bound : JsProof.Bound file js spec p) (mem : f ∈ p) (initial : Environment) :
    f.domain = [.bigint] ∧ ∀ x,
      Exec p (JsProof.start f [.big x]) (interpret ds initial f.name x).out.completion
        (interpret ds initial f.name x).calls := by
  have ok : Ready p [] initial := by intro _ absent; cases absent
  have find := lookup_at (names bound)
  obtain ⟨g, atName, _, domain, run⟩ :=
    table ok find aligned f.name (.inr (name_mem mem))
  cases Option.some.inj ((find f mem).symm.trans atName)
  refine ⟨domain, fun x => ?_⟩
  have path := run x [] []
  unfold finish at path
  rw [List.append_nil] at path
  exact path

/-- Every binding executes with exactly the TS completion and internal trace,
    independently of the supplied outer environment. -/
theorem equivalent (pair : Corresponds ts p) (bound : JsProof.Bound file js spec p)
    (parsed : read ts = some ds) (mem : f ∈ p) (initial : Environment)
    (x : Int) (out : JsProof.Completion) (calls : History) :
    Exec p (JsProof.start f [.big x]) out calls ↔
      out = (interpret ds initial f.name x).out.completion ∧
      calls = (interpret ds initial f.name x).calls := by
  obtain ⟨other, src, aligned⟩ := corresponds_iff.mp pair
  cases Option.some.inj (parsed.symm.trans src)
  have path := (linked aligned bound mem initial).2 x
  exact ⟨fun h => JsProof.deterministic h path, fun ⟨a, b⟩ => a.symm ▸ b.symm ▸ path⟩

-- Contract conditions use M1's independent specification language only.
-- Neither Satisfies nor Correct consults the JS evaluation machine.
def Satisfies (decls : List Decl) (program : Program) (target : JsProof.Function) : Prop :=
  JsProof.Total target ∧ ∀ x : Int, JsProof.Admits target [.big x] →
    let answer := evaluate decls target.name x
    JsProof.expected target [.big x] = some answer.out.completion ∧
    ∀ c ∈ answer.calls, JsProof.Allowed program c

/-- Compare the complete list of declarations and contract signatures, with no
    reference to the JS body or its evaluator. -/
def Covers (decls : List Decl) (contracts : Program) : Prop :=
  decls.map (fun d => (d.name, d.exported, [d.param], [JsProof.Kind.bigint])) =
  contracts.map (fun f => (f.name, f.exported, f.params, f.domain))

private theorem covers {known} (ok : align known ds p = true) : Covers ds p := by
  unfold Covers
  induction ds generalizing known p with
  | nil => cases p <;> first | rfl | contradiction
  | cons d ds ih =>
    cases p <;> try contradiction
    rename_i f fs
    simp only [align, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨name, exported⟩, param⟩, domain⟩, _⟩, rest⟩ := ok
    simp only [List.map_cons]
    rw [name, exported, param, unary domain, ih rest]

def Correct (source : String) (contracts : Program) : Prop :=
  ∃ decls, read source = some decls ∧ Covers decls contracts ∧
    ∀ target ∈ contracts, Satisfies decls contracts target

/-- A standalone counterexample must identify a declaration of this module.
    This also rules out queries to unrelated entries of the outer environment. -/
def Declared (decls : List Decl) (target : JsProof.Function) : Prop :=
  (target.name, target.exported, target.params, target.domain) ∈
    decls.map (fun d => (d.name, d.exported, [d.param], [JsProof.Kind.bigint]))

private theorem declared {target : JsProof.Function} (covered : Covers ds p)
    (mem : target ∈ p) : Declared ds target := by
  unfold Covers at covered
  unfold Declared
  rw [covered]
  clear covered
  induction mem with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

def Counterexample (source : String) (target : JsProof.Function) (x : Int)
    (actual : JsProof.Completion) : Prop :=
  ∃ decls, read source = some decls ∧ Declared decls target ∧
    JsProof.Admits target [.big x] ∧
    (evaluate decls target.name x).out.completion = actual ∧
    JsProof.expected target [.big x] ≠ some actual

private theorem single {vs : JsProof.Args} (h : vs.map Value.kind = [.bigint]) :
    ∃ x, vs = [.big x] := by
  cases vs <;> try contradiction
  rename_i v rest
  cases rest with
  | cons _ _ => cases v <;> cases h
  | nil =>
    cases v with
    | big x => exact ⟨x, rfl⟩
    | boolean b => cases h

private theorem allowedList {tr : History} (h : ∀ c ∈ tr, JsProof.Allowed p c) :
    JsProof.AllAllowed p tr := by
  induction tr with
  | nil => trivial
  | cons a t ih => exact ⟨h a (.head _), ih fun c mem => h c (.tail _ mem)⟩

theorem satisfies_iff (aligned : align [] ds p = true) (bound : JsProof.Bound file js spec p)
    (mem : f ∈ p) : Satisfies ds p f ↔ JsProof.Valid p f := by
  obtain ⟨domain, behavior⟩ := linked aligned bound mem (fun _ => value)
  constructor
  · intro sat
    refine ⟨sat.1, fun vs admit => ?_⟩
    obtain ⟨x, rfl⟩ := single (admit.1.trans domain)
    obtain ⟨post, calls⟩ := sat.2 x admit
    have path := behavior x
    exact ⟨JsProof.respect_prefixes path (allowedList calls), _, _, post, path,
      fun _ host w => JsProof.reproduce path host w⟩
  · intro valid
    refine ⟨valid.1, fun x pre => ?_⟩
    obtain ⟨ok, result, tr, post, exec, _⟩ := valid.2 _ pre
    have path := behavior x
    exact ⟨post.trans (congrArg some (JsProof.deterministic exec path).1), ok _ path⟩

private theorem bound_unique {other : Program} (a : JsProof.Bound file js spec p)
    (b : JsProof.Bound file js spec other) : p = other := by
  obtain ⟨src, entries, readSrc, readSpec, _, bind, _⟩ := a
  obtain ⟨src', entries', readSrc', readSpec', _, bind', _⟩ := b
  have s := Except.ok.inj (readSrc'.symm.trans readSrc)
  have c := Except.ok.inj (readSpec'.symm.trans readSpec)
  rw [s, c] at bind'
  exact Except.ok.inj (bind.symm.trans bind')

/-- In the presence of checked erasure and M1's full source/contract binding,
    the independent TS judgment is equivalent to the JS file judgment. -/
theorem bridge (pair : Corresponds ts p) (bound : JsProof.Bound file js spec p) :
    Correct ts p ↔ JsProof.Verified file js spec := by
  obtain ⟨decls, parsed, aligned⟩ := corresponds_iff.mp pair
  constructor
  · rintro ⟨decls', parsed', _, sat⟩
    cases Option.some.inj (parsed.symm.trans parsed')
    exact ⟨p, bound, fun g mem => (satisfies_iff aligned bound mem).mp (sat g mem)⟩
  · rintro ⟨q, other, valid⟩
    cases bound_unique bound other
    exact ⟨decls, parsed, covers aligned, fun g mem => (satisfies_iff aligned bound mem).mpr (valid g mem)⟩

variable {tickets : List JsProof.Ticket}

theorem fromClaims (pair : Corresponds ts p) (bound : JsProof.Bound file js spec p)
    (claims : JsProof.FromSource file js spec tickets) :
    Correct ts p ↔ JsProof.allProved tickets = true :=
  (bridge pair bound).trans (JsProof.file_iff claims)

theorem exposes (pair : Corresponds ts p) (bound : JsProof.Bound file js spec p)
    (mem : f ∈ p) {x : Int} {actual : JsProof.Completion}
    (bad : JsProof.Counterexample p f [.big x] actual) : Counterexample ts f x actual := by
  obtain ⟨decls, parsed, aligned⟩ := corresponds_iff.mp pair
  obtain ⟨admit, ⟨tr, path⟩, mismatch⟩ := bad
  have typed := (linked aligned bound mem (fun _ => value)).2 x
  exact ⟨decls, parsed, declared (covers aligned) mem, admit,
    (JsProof.deterministic typed path).1, mismatch⟩


private theorem inventoryAt {fs : Program} {ticket : JsProof.Ticket}
    (inventory : JsProof.Inventory p fs tickets)
    {i : Nat} (hit : JsProof.atIndex tickets i = some ticket) :
    ∃ f, JsProof.atIndex fs i = some f ∧ f ∈ fs ∧ JsProof.Claim p f ticket := by
  induction inventory generalizing i with
  | nil => cases i <;> contradiction
  | @cons f t fs ts claim _ ih =>
    cases i with
    | zero =>
      have same : t = ticket := Option.some.inj hit
      cases same
      exact ⟨f, rfl, .head _, claim⟩
    | succ j =>
      have next : JsProof.atIndex ts j = some ticket := hit
      obtain ⟨g, atIndex, mem, h⟩ := ih next
      exact ⟨g, atIndex, .tail _ mem, h⟩

/-- Extract a checked TS counterexample, preserving zero-based source order,
    name, argument and exact completion, from the file's own M1 ticket list. -/
theorem counterexampleAt (pair : Corresponds ts p) (bound : JsProof.Bound file js spec p)
    (claims : JsProof.FromSource file js spec tickets) {i : Nat} {ticket : JsProof.Ticket}
    (hit : JsProof.atIndex tickets i = some ticket) {x : Int} (sample : ticket.sample = [.big x])
    {actual : JsProof.Completion} (verdict : ticket.answer = .refuted actual) :
    ∃ f, JsProof.atIndex p i = some f ∧ f.name = ticket.name ∧ Counterexample ts f x actual := by
  obtain ⟨q, other, inv⟩ := claims
  cases bound_unique bound other
  obtain ⟨g, idx, mem, claim⟩ := inventoryAt inv hit
  have result := claim.2.2.2
  rw [verdict] at result
  have bad : JsProof.Counterexample p g ticket.sample actual := result.1
  rw [sample] at bad
  exact ⟨g, idx, claim.1.1, exposes pair bound mem bad⟩

theorem Counterexample.refutes {x actual} (bad : Counterexample ts f x actual)
    (mem : f ∈ p) : ¬ Correct ts p := by
  rintro ⟨decls, parsed, _, valid⟩
  obtain ⟨decls', parsed', _, pre, output, differs⟩ := bad
  cases Option.some.inj (parsed.symm.trans parsed')
  exact differs (((valid f mem).2 x pre).1.trans (congrArg some output))

end TypedErasure
