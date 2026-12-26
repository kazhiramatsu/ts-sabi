import Equivalence
import ExactPipeline

/- A single matching call chain works for all initial values. Reordering
   declarations may change code indices but must preserve each call's
   function name, argument position and fixed arguments. -/
namespace Source.Comparison
open Coverage Scalar

def Matches (a b : Version) : List Stage → List Stage → Prop
  | [], [] => True
  | s :: ss, t :: ts =>
      (∃ n, Named a (.pair s.body s.post) n ∧ Named b (.pair t.body t.post) n) ∧
      s.before = t.before ∧ s.after = t.after ∧ Matches a b ss ts
  | _, _ => False

variable {a b : Version} {xs ys zs : List Stage}

theorem Matches.symm (h : Matches a b xs ys) : Matches b a ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> exact h
  | cons _ _ ih =>
    cases ys with
    | nil => exact h
    | cons _ _ =>
      obtain ⟨⟨n, left, right⟩, args, more, rest⟩ := h
      exact ⟨⟨n, right, left⟩, args.symm, more.symm, ih rest⟩

theorem Matches.length (h : Matches a b xs ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Matches]
  | cons _ _ ih =>
    cases ys with
    | nil => contradiction
    | cons _ _ => exact congrArg Nat.succ (ih h.2.2.2)

theorem Matches.unique (va : Verified a) (vb : Verified b) (h : Matches a b xs ys)
    (k : Matches a b xs zs) : ys = zs := by
  induction xs generalizing ys zs with
  | nil => cases ys <;> cases zs <;> simp_all [Matches]
  | cons s xs ih =>
    cases ys with
    | nil => contradiction
    | cons t ts =>
      cases zs with
      | nil => contradiction
      | cons u us =>
        obtain ⟨⟨n, left, right⟩, args, more, rest⟩ := h
        obtain ⟨⟨m, one, two⟩, args', more', rest'⟩ := k
        obtain rfl := name_unique va left one
        have eq := named_unique vb right two
        cases t
        cases u
        cases eq
        rw [ih rest rest']
        have aeq := args.symm.trans args'
        have beq := more.symm.trans more'
        cases aeq
        cases beq
        rfl

end Source.Comparison

namespace Source
open Coverage Scalar Comparison Pipeline

variable {a b : Version} {xs ys : List Stage} {input output : Kind}

def Preserves (a b : Version) (input : Kind) (xs ys : List Stage) : Prop :=
  ∀ x, Inputs [input] [x] →
    run a.text a.ds xs x = run b.text b.ds ys x ∧
    Pipeline.collect a.text a.ds xs x = Pipeline.collect b.text b.ds ys x

theorem Equivalent.retarget (h : Equivalent a.text b.text)
    (one : declarationsOf a.text = some a.ds) (two : declarationsOf b.text = some b.ds)
    (chain : Pipeline a.text a.ds input xs output) :
    ∃ ys, Matches a b xs ys ∧ Pipeline b.text b.ds input ys output ∧ Preserves a b input xs ys := by
  obtain ⟨va, _, forward⟩ := h.includes one two
  induction chain with
  | done => exact ⟨[], trivial, .done _, fun _ _ => ⟨rfl, rfl⟩⟩
  | @step first next last s tail left right member sig before after _ ih =>
    obtain ⟨ys, matched, chain, rest⟩ := ih
    obtain ⟨n, named⟩ := va.named member
    obtain ⟨t, target, agree⟩ := forward _ _ named
    cases t with
    | guard => contradiction
    | pair i j =>
      obtain ⟨ps, k, body, newSig, law⟩ := agree
      rw [sig] at body
      cases body
      let newCall : Stage := ⟨i, j, s.before, s.after⟩
      refine ⟨newCall :: ys, ⟨⟨n, named, target⟩, rfl, rfl, matched⟩,
        .step target.1 newSig before after chain, ?_⟩
      intro x valid
      have args : Inputs (left ++ [first] ++ right) (s.arguments x) :=
        (before.append valid).append after
      obtain ⟨_, _, body, _, _, total⟩ := va.1.results one member
      rw [sig] at body
      cases body
      obtain ⟨w, returned, typed, _⟩ := total _ args
      have newResult : invoke b.text b.ds newCall.body (newCall.arguments x) = some (.ok w) :=
        (law _ args).symm.trans returned.1
      constructor
      · rw [run, run, returned.1, newResult]
        exact (rest w typed).1
      · rw [Pipeline.collect, Pipeline.collect, returned.1, newResult]
        simp only [Option.bind_eq_bind, Option.bind_some, (rest w typed).2]

theorem Equivalent.preserved (h : Equivalent a.text b.text)
    (one : declarationsOf a.text = some a.ds) (two : declarationsOf b.text = some b.ds)
    (chain : Pipeline a.text a.ds input xs output) (matched : Matches a b xs ys) :
    Pipeline b.text b.ds input ys output ∧ Preserves a b input xs ys := by
  obtain ⟨va, vb, _⟩ := h.includes one two
  obtain ⟨zs, matches', target, law⟩ := h.retarget one two chain
  exact matches'.unique va vb matched ▸ And.intro target law

theorem Equivalent.contracts (h : Equivalent a.text b.text)
    (old : UniquelySpecified a.text) (new : UniquelySpecified b.text)
    (one : declarationsOf a.text = some a.ds) (two : declarationsOf b.text = some b.ds)
    (chain : Pipeline a.text a.ds input xs output) (matched : Matches a b xs ys)
    {x y : Datum} {values : List Datum} (valid : Inputs [input] [x]) :
    Trace a.text a.ds xs x values y ↔ Trace b.text b.ds ys x values y := by
  obtain ⟨target, law⟩ := h.preserved one two chain matched
  rw [trace_iff_collect old one chain valid, trace_iff_collect new two target valid, (law x valid).2]

end Source
