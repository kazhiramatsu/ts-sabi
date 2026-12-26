import EcmaArraySearchTyped
import EcmaArrayMethodsPipeline

/- Boolean queries over dense arrays of bigints. Pure predicates read one
   element and an optional captured bigint. For this element type, a
   successful find cannot be confused with the undefined miss sentinel.
   Index tests compare the actual IEEE-754 Number result against 0 or -1.
   Both directions reduce to existence only for pure total predicates. -/
namespace ECMA.Arrays.Search
open Primitive Methods

inductive IndexTest where
  | nonnegative
  | negative
  | sentinel
  | different
  deriving DecidableEq

def IndexTest.eval : IndexTest → JSNumber → Bool
  | .nonnegative, x => (JSNum.ord 0).le x.raw
  | .negative, x => x.raw.lt (.ord 0)
  | .sentinel, x => x.raw.eq (.ord (-0x3ff0000000000000))
  | .different, x => !x.raw.eq (.ord (-0x3ff0000000000000))

def IndexTest.miss : IndexTest → Bool
  | .nonnegative | .different => false
  | .negative | .sentinel => true

theorem IndexTest.exact (test : IndexTest) (i : Option Nat) :
    test.eval (Locate.indexNumber i) = (i.isSome != test.miss) := by
  cases test <;> simp only [eval, miss, Locate.index_nonneg, Locate.index_negative,
    Locate.index_sentinel] <;> simp

inductive Method where
  | every
  | someIn
  | defined (last : Bool)
  | index (last : Bool) (test : IndexTest)
  deriving DecidableEq

def Method.miss : Method → Bool
  | .every => true
  | .someIn | .defined _ => false
  | .index _ test => test.miss

def Method.stop : Method → Bool
  | .every => false
  | _ => true

def Method.last : Method → Bool
  | .defined last | .index last _ => last
  | _ => false

def Method.run {ε : Type} (p : Predicate Unit ε Int) (xs : List Int) :
    Method → Trace Unit ε Bool
  | .every => Methods.every p () xs
  | .someIn => Methods.someIn p () xs
  | .defined last => (Methods.find last p () xs).map Option.isSome
  | .index last test => (Methods.findIndex last p () xs).map test.eval

def Method.typed (p : Argument Int → Term Bool) (xs : List Int) : Method → Term Bool
  | .every => Term.everyIndexed (fun x i => p (call xs i x)) xs
  | .someIn => Term.someIndexed (fun x i => p (call xs i x)) xs
  | .defined last => Term.unary (Term.findItem (tagged p xs) (schedule last xs)) Option.isSome
  | .index last test => Term.unary (Term.findItem (tagged p xs) (schedule last xs))
      (fun hit => test.eval (Locate.indexNumber (hit.map Prod.snd)))

theorem Method.agrees (m : Method) (p : Argument Int → Term Bool) (xs : List Int) :
    (m.run (typedPredicate p) xs).result = (m.typed p xs).execute := by
  cases m with
  | every => exact every_typed ..
  | someIn => exact some_typed ..
  | defined last =>
    simp only [run, typed, Methods.find, Trace.map, search_typed, Term.execute_unary]
    cases (Term.findItem (tagged p xs) (schedule last xs)).execute with
    | error => rfl
    | ok hit => cases hit <;> rfl
  | index last test =>
    simp only [run, typed, Methods.findIndex, Trace.map, search_typed, Term.execute_unary]
    cases (Term.findItem (tagged p xs) (schedule last xs)).execute <;> rfl

theorem Method.projects {ε : Type} (m : Method) (p : Predicate Unit ε Int) (xs : List Int) :
    m.run p xs =
      (scan m.stop p xs () (schedule m.last xs)).map (fun hit => hit.isSome != m.miss) := by
  cases m with
  | every =>
    change (scan false p xs () xs.zipIdx).map _ = (scan false p xs () xs.zipIdx).map _
    have eq : (Option.isNone : Hit Int → Bool) = (fun hit => hit.isSome != Method.every.miss) := by
      funext hit
      cases hit <;> rfl
    rw [eq]
  | someIn =>
    change (scan true p xs () xs.zipIdx).map _ = (scan true p xs () xs.zipIdx).map _
    have eq : (Option.isSome : Hit Int → Bool) = (fun hit => hit.isSome != Method.someIn.miss) := by
      funext hit
      cases hit <;> rfl
    exact congrArg (fun fn => (scan true p xs () xs.zipIdx).map fn) eq
  | defined last =>
    simp only [run, stop, Method.last, miss, Methods.find, findViaPredicate, Trace.map]
    cases (scan true p xs () (schedule last xs)).result with
    | error => rfl
    | ok hit => cases hit <;> rfl
  | index last test =>
    simp only [run, stop, Method.last, miss, Methods.findIndex, findViaPredicate, Trace.map]
    cases (scan true p xs () (schedule last xs)).result with
    | error => rfl
    | ok hit =>
      simp only [Except.map, IndexTest.exact]
      cases hit <;> rfl

theorem Method.ordered {ε : Type} (m : Method) (p : Predicate Unit ε Int) (xs : List Int) :
    (m.run p xs).calls <+: indices m.last xs.length := by
  rw [m.projects]
  exact (scans m.stop m.last p xs ()).ordered.1

private theorem scan_total {ε : Type} (p : Predicate Unit ε Int) (xs : List Int)
    (f : Int → Bool) (total : ∀ x i, p () (call xs i x) = ⟨(), .ok (.bool (f x))⟩)
    (stop : Bool) (entries : List (Int × Nat)) :
    (scan stop p xs () entries).result =
      .ok (entries.find? (fun e => f e.1 == stop)) := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨x, i⟩ := entry
    rw [scan, total]
    cases h : f x <;> cases stop <;>
      simp [h, truthy, Trace.record, ih]

theorem Method.total {ε : Type} (m : Method) (p : Predicate Unit ε Int) (xs : List Int)
    (f : Int → Bool) (total : ∀ x i, p () (call xs i x) = ⟨(), .ok (.bool (f x))⟩) :
    (m.run p xs).result = .ok (xs.any (fun x => f x == m.stop) != m.miss) := by
  rw [m.projects]
  simp only [Trace.map, scan_total p xs f total, Except.map, List.isSome_find?]
  have shape : (schedule m.last xs).any (fun e => f e.1 == m.stop) =
      xs.any (fun x => f x == m.stop) := by
    have keep := List.any_map (l := xs.zipIdx) (f := Prod.fst) (p := fun x => f x == m.stop)
    rw [List.zipIdx_map_fst] at keep
    unfold schedule
    split
    · rw [List.any_reverse]; exact keep.symm
    · exact keep.symm
  rw [shape]

structure Query where
  method : Method
  inverted : Bool
  item : Ident
  test : AsyncFunctions.Condition
  deriving DecidableEq

def Query.apply (q : Query) (s : Effect.Store) (x : Int) :=
  q.test.eval (Effect.put s q.item x)

theorem Query.called (q : Query) (s : Effect.Store) (x : Int) :
    Effect.Evaluates q.test.names [] (Effect.put s q.item x) q.test.expr
      (.ok (.bool (q.apply s x))) := q.test.evaluates _

def Query.run (q : Query) (s : Effect.Store) (xs : List Int) : Trace Unit Error Bool :=
  (q.method.run (keep (q.apply s)) xs).map (· != q.inverted)

def Query.typed (q : Query) (s : Effect.Store) (xs : List Int) : Term Bool :=
  Term.unary (q.method.typed (fun arg => Term.ret (q.apply s arg.item)) xs) (· != q.inverted)

def Query.matches (q : Query) (s : Effect.Store) (x : Int) := q.apply s x == q.method.stop

def Query.miss (q : Query) := q.method.miss != q.inverted

def Query.answer (q : Query) (s : Effect.Store) (xs : List Int) :=
  xs.any (q.matches s) != q.miss

private theorem combine (b miss inv : Bool) :
    ((b != miss) != inv) = (b != (miss != inv)) := by
  cases b <;> cases miss <;> cases inv <;> rfl

theorem Query.executes (q : Query) (s : Effect.Store) (xs : List Int) :
    (q.run s xs).result = .ok (q.answer s xs) := by
  simp only [run, Trace.map, Method.total q.method (keep (q.apply s)) xs (q.apply s) (by intro x i; rfl),
    Except.map, combine, answer, miss]
  rfl

theorem Query.typed_executes (q : Query) (s : Effect.Store) (xs : List Int) :
    (q.typed s xs).execute = .ok (q.answer s xs) := by
  rw [typed, Term.execute_unary, ← Method.agrees]
  rw [Method.total _ _ _ (q.apply s) (by intro x i; rfl)]
  simp only [Except.map, combine, answer, miss]
  rfl

theorem Query.ordered (q : Query) (s : Effect.Store) (xs : List Int) :
    (q.run s xs).calls <+: indices q.method.last xs.length :=
  q.method.ordered _ _

structure File where
  name : Ident
  array : Ident
  capture : Option Ident
  body : Query
  postArray : Ident
  postCapture : Option Ident
  result : Ident
  spec : Query
  deriving DecidableEq

def File.execute (f : File) (xs : List Int) (c : Int) := (f.body.run (close f.capture c) xs).result

def File.typed (f : File) (xs : List Int) (c : Int) := f.body.typed (close f.capture c) xs

def File.output (f : File) (xs : List Int) (c : Int) := (f.execute xs c).toOption

def File.post (f : File) (xs : List Int) (c : Int) (result : Bool) : Term Bool :=
  Term.unary (f.spec.typed (close f.postCapture c) xs) (result == ·)

def File.judge (f : File) (xs : List Int) (c : Int) :=
  (f.output xs c).any fun y => (f.post xs c y).execute.toOption == some true

theorem File.agrees (f : File) (xs : List Int) (c : Int) (y : Bool) :
    (f.typed xs c).execute = .ok y ↔ f.execute xs c = .ok y := by
  rw [typed, execute, Query.executes, Query.typed_executes, Except.ok.injEq, Except.ok.injEq]

theorem File.judge_iff (f : File) (xs : List Int) (c : Int) :
    f.judge xs c = true ↔ ∃ y, f.execute xs c = .ok y ∧ (f.post xs c y).execute = .ok true := by
  simp [judge, output, post, execute, Query.executes, Term.execute_unary,
    Query.typed_executes, Except.map, Except.toOption]

theorem File.answer_iff (f : File) (xs : List Int) (c : Int) :
    f.judge xs c = true ↔
      f.body.answer (close f.capture c) xs = f.spec.answer (close f.postCapture c) xs := by
  simp [judge_iff, post, execute, Query.executes, Term.execute_unary,
    Query.typed_executes, Except.map]

def File.test (f : File) (c x : Int) := f.body.matches (close f.capture c) x

def File.expected (f : File) (c x : Int) := f.spec.matches (close f.postCapture c) x

theorem File.conforms (f : File) (empty : f.body.miss = f.spec.miss)
    (pointwise : ∀ c x, f.test c x = f.expected c x) (xs : List Int) (c : Int) :
    f.judge xs c = true := by
  rw [f.answer_iff]
  change (xs.any (f.test c) != f.body.miss) = (xs.any (f.expected c) != f.spec.miss)
  rw [empty, funext (pointwise c)]

-- A discrepancy on any input array implies a discrepancy on the empty
-- array or a singleton. This equivalence never samples the bigint domain.
theorem File.characterize (f : File) :
    (∀ xs : List Int, xs.length < NativeArray.limit → ∀ c : Int, f.judge xs c = true) ↔
      f.body.miss = f.spec.miss ∧ ∀ c x, f.test c x = f.expected c x := by
  constructor
  · intro proof
    have empty := (f.answer_iff [] 0).mp (proof [] (by decide) 0)
    simp [Query.answer] at empty
    refine ⟨empty, ?_⟩
    intro c x
    have singleton := (f.answer_iff [x] c).mp (proof [x] (show 1 < NativeArray.limit by decide) c)
    change ([x].any (f.test c) != f.body.miss) = ([x].any (f.expected c) != f.spec.miss) at singleton
    simp [empty] at singleton
    exact singleton
  · rintro ⟨empty, pointwise⟩ xs _ c
    exact f.conforms empty pointwise xs c

theorem File.small_counterexample (f : File) (xs : List Int) (c : Int)
    (failed : f.judge xs c = false) :
    f.judge [] c = false ∨ ∃ x ∈ xs, f.judge [x] c = false := by
  by_cases nil : f.judge [] c = false
  · exact .inl nil
  right
  apply Classical.byContradiction
  intro rejected
  have none : ∀ x ∈ xs, f.judge [x] c = true := by
    intro x m
    cases h : f.judge [x] c
    · exact False.elim (rejected ⟨x, m, h⟩)
    · rfl
  have empty := (f.answer_iff [] c).mp (by simpa using nil)
  simp [Query.answer] at empty
  have same : xs.any (f.test c) = xs.any (f.expected c) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    apply exists_congr
    intro x
    apply and_congr_right
    intro member
    have singleton := (f.answer_iff [x] c).mp (none x member)
    change ([x].any (f.test c) != f.body.miss) = ([x].any (f.expected c) != f.spec.miss) at singleton
    simp [empty] at singleton
    rw [singleton]
  have good : f.judge xs c = true := by
    rw [f.answer_iff]
    change (xs.any (f.test c) != f.body.miss) = (xs.any (f.expected c) != f.spec.miss)
    rw [same, empty]
  rw [failed] at good
  contradiction

end ECMA.Arrays.Search
