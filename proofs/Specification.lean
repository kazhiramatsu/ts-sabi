import SourceTyping

/- Determinism of the implementation does not imply uniqueness of the
   result allowed by the specification. Here the postcondition is run on
   arbitrary values of the declared result type, independently of the
   particular value returned by the implementation. -/
namespace Source.Scalar

variable {text : List Nat} {ds : List Coverage.Decl} {i j : Nat}
    {ps : List Kind} {k : Kind} {args : List Datum} {x y : Datum}

def Allows (text : List Nat) (ds : List Coverage.Decl) (j : Nat) (args : List Datum) (x : Datum) :=
  invoke text ds j (args ++ [x]) = some (.ok (.bool true))

theorem allows_iff {t : Term Bool}
    (run : invoke text ds j (args ++ [x]) = some (t.execute.map Datum.bool)) :
    Allows text ds j args x ↔ t.out.ok = true ∧ t.out.value = true := by
  unfold Allows
  rw [run, Term.execute, Outcome.observe]
  cases t.out.ok <;> simp [Except.map]

def SingleValued (text : List Nat) (ds : List Coverage.Decl) (i j : Nat) : Prop :=
  ∀ ps k, signatureOf text ds i = some (ps, k) →
    ∀ args, Inputs ps args → ∀ x y, Inputs [k] [x] → Inputs [k] [y] →
      Allows text ds j args x → Allows text ds j args y → x = y

def Ambiguous (text : List Nat) (ds : List Coverage.Decl) (i j : Nat)
    (args : List Datum) (x y : Datum) : Prop :=
  ∃ ps k, signatureOf text ds i = some (ps, k) ∧
    signatureOf text ds j = some (ps ++ [k], .bool) ∧ Inputs ps args ∧
    Inputs [k] [x] ∧ Inputs [k] [y] ∧ Allows text ds j args x ∧ Allows text ds j args y ∧ x ≠ y

theorem Ambiguous.refutes (w : Ambiguous text ds i j args x y) :
    ¬ SingleValued text ds i j := by
  obtain ⟨_, _, body, _, valid, a, b, one, two, different⟩ := w
  intro unique
  exact different (unique _ _ body _ valid _ _ a b one two)

theorem Ambiguous.typed (w : Ambiguous text ds i j args x y) :
    ∃ params, signatureOf text ds j = some (params, .bool) ∧
      Inputs params (args ++ [x]) ∧ Inputs params (args ++ [y]) := by
  obtain ⟨_, _, _, sig, valid, a, b, _⟩ := w
  exact ⟨_, sig, valid.append a, valid.append b⟩

def Compared (text : List Nat) (ds : List Coverage.Decl) (j : Nat) (args : List Datum) :
    List Datum → Prop
  | [x, y] => Allows text ds j args x → Allows text ds j args y → x = y
  | _ => False

theorem compared {α : Type} (box : α → Datum) (post : α → Term Bool)
    (run : ∀ z, invoke text ds j (args ++ [box z]) = some ((post z).execute.map Datum.bool))
    (a b : α)
    (unique : ((post a).out.ok = true ∧ (post a).out.value = true) →
      ((post b).out.ok = true ∧ (post b).out.value = true) → a = b) :
    Compared text ds j args [box a, box b] := by
  intro ha hb
  exact congrArg box (unique ((allows_iff (run a)).mp ha) ((allows_iff (run b)).mp hb))

theorem single_valued (sig : signatureOf text ds i = some (ps, k))
    (law : All ps (fun args => All [k, k] (Compared text ds j args))) :
    SingleValued text ds i j := by
  intro params result h inputs valid x y hx hy
  rw [sig] at h
  cases h
  have compared := (all_iff _ _).mp law _ valid
  exact (all_iff _ _).mp compared [x,y] (hx.append hy)

def ExactResult (text : List Nat) (ds : List Coverage.Decl) (i j : Nat) :=
  ∀ ps k, signatureOf text ds i = some (ps, k) → ∀ args, Inputs ps args →
    ∃ v, Inputs [k] [v] ∧ Returns text ds i j args v ∧
      ∀ w, Inputs [k] [w] → (Allows text ds j args w ↔ v = w)

theorem exact_iff (typed : TypedTotal text ds i j) :
    ExactResult text ds i j ↔ SingleValued text ds i j := by
  constructor
  · intro exactLaw ps k h args valid x y hx hy one two
    obtain ⟨v, _, _, spec⟩ := exactLaw ps k h args valid
    exact ((spec x hx).mp one).symm.trans ((spec y hy).mp two)
  · intro unique ps k h args valid
    obtain ⟨params, result, body, _, _, laws⟩ := typed
    rw [body] at h
    cases h
    obtain ⟨v, ret, domain, _⟩ := laws _ valid
    refine ⟨v, domain, ret, fun w ok => ⟨?_, ?_⟩⟩
    · exact unique _ _ body args valid _ _ domain ok ret.2
    · rintro rfl
      exact ret.2

-- Two implementations may use unrelated code, provided they have the
-- same signature and the second's postcondition implies the first's.
theorem replacement {other : List Nat} {decls : List Coverage.Decl} {i' j' : Nat}
    (law : ExactResult text ds i j) (verified : TypedTotal other decls i' j')
    (left : signatureOf text ds i = some (ps, k))
    (right : signatureOf other decls i' = some (ps, k))
    (refines : ∀ inputs, Inputs ps inputs → ∀ v, Inputs [k] [v] →
      Allows other decls j' inputs v → Allows text ds j inputs v)
    (valid : Inputs ps args) : invoke text ds i args = invoke other decls i' args := by
  obtain ⟨v, _, ret, unique⟩ := law _ _ left _ valid
  obtain ⟨_, _, h, _, _, total⟩ := verified
  rw [right] at h
  cases h
  obtain ⟨w, result, ok, _⟩ := total _ valid
  rw [ret.1, result.1, (unique w ok).mp (refines args valid w ok result.2)]

end Source.Scalar

namespace Source
open Coverage

-- A type predicate already specifies a Boolean in both directions.
def UniqueLaw (text : List Nat) (ds : List Decl) : Task → Prop
  | .guard i => GuardCorrect text ds i
  | .pair i j => Scalar.SingleValued text ds i j

def UniqueLaws (text : List Nat) (ds : List Decl) : List Task → Prop
  | [] => True
  | t :: ts => UniqueLaw text ds t ∧ UniqueLaws text ds ts

def UniquelySpecified (text : List Nat) : Prop :=
  TypedProgram text ∧ ∀ ds, declarationsOf text = some ds → UniqueLaws text ds (tasks ds)

variable {text : List Nat} {ds : List Decl} {i j : Nat}

theorem unique_laws_iff {ts : List Task} :
    UniqueLaws text ds ts ↔ ∀ t ∈ ts, UniqueLaw text ds t := by
  induction ts with
  | nil => simp [UniqueLaws]
  | cons t ts ih => simp [UniqueLaws, ih]

theorem uniquely_specified (typed : TypedProgram text) (read : declarationsOf text = some ds)
    (laws : UniqueLaws text ds (tasks ds)) : UniquelySpecified text := by
  refine ⟨typed, ?_⟩
  intro other h
  rw [read] at h
  cases h
  exact laws

theorem UniquelySpecified.exact_result (h : UniquelySpecified text)
    (read : declarationsOf text = some ds) (member : Task.pair i j ∈ tasks ds) :
    Scalar.ExactResult text ds i j :=
  (Scalar.exact_iff (h.1.results read member)).mpr (unique_laws_iff.mp (h.2 ds read) _ member)

theorem ambiguous_refutes {args : List Scalar.Datum} {x y : Scalar.Datum}
    (read : declarationsOf text = some ds) (member : Task.pair i j ∈ tasks ds)
    (w : Scalar.Ambiguous text ds i j args x y) : ¬ UniquelySpecified text := by
  intro h
  exact w.refutes (unique_laws_iff.mp (h.2 ds read) _ member)

end Source
