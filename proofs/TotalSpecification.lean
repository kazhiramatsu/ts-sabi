import Specification

/- In a verified program, the postcondition terminates successfully on
   the actual output. A different, stronger check asks whether it also
   returns a Boolean on every other result in the declared domain. -/
namespace Source.Scalar

variable {text : List Nat} {ds : List Coverage.Decl} {i j : Nat}
    {ps : List Kind} {k : Kind} {args : List Datum} {t : Term Bool} {f : Fault}

def Answers (text : List Nat) (ds : List Coverage.Decl) (j : Nat) (args : List Datum) :=
  ∃ b, invoke text ds j args = some (.ok (.bool b))

theorem answers_iff (run : invoke text ds j args = some (t.execute.map Datum.bool)) :
    Answers text ds j args ↔ t.out.ok = true := by
  unfold Answers
  rw [run, Term.execute, Outcome.observe]
  cases t.out.ok <;> simp [Except.map]

theorem post_failed (run : invoke text ds j args = some (t.execute.map Datum.bool))
    (failed : t.out.failure = some f) : invoke text ds j args = some (.error f) := by
  rw [run, Term.execute, (Outcome.observe_error _ _).mpr failed]
  rfl

def TotalPost (text : List Nat) (ds : List Coverage.Decl) (j : Nat) :=
  ∃ ps, signatureOf text ds j = some (ps, .bool) ∧
    ∀ args, Inputs ps args → Answers text ds j args

theorem total_post (sig : signatureOf text ds j = some (ps, .bool))
    (law : All ps (Answers text ds j)) : TotalPost text ds j :=
  ⟨_, sig, (all_iff _ _).mp law⟩

def PostFault (text : List Nat) (ds : List Coverage.Decl) (j : Nat)
    (args : List Datum) (f : Fault) :=
  ∃ ps, signatureOf text ds j = some (ps, .bool) ∧ Inputs ps args ∧
    invoke text ds j args = some (.error f)

theorem PostFault.refutes (bad : PostFault text ds j args f) : ¬ TotalPost text ds j := by
  obtain ⟨ps, sig, valid, failed⟩ := bad
  rintro ⟨_, h, law⟩
  rw [sig] at h
  cases h
  obtain ⟨_, ok⟩ := law _ valid
  rw [failed] at ok
  cases ok

-- Even when the postcondition fails on some candidate, no execution
-- of the verified implementation on these arguments can produce it.
theorem PostFault.unreachable {v : Datum} (typed : TypedTotal text ds i j)
    (sig : signatureOf text ds i = some (ps, k)) (valid : Inputs ps args)
    (bad : PostFault text ds j (args ++ [v]) f) :
    invoke text ds i args ≠ some (.ok v) := by
  obtain ⟨_, _, h, _, _, law⟩ := typed
  rw [sig] at h
  cases h
  obtain ⟨_, ⟨_, post⟩, _, _, unique⟩ := law _ valid
  intro ok
  obtain rfl := unique _ ok
  obtain ⟨_, _, _, failed⟩ := bad
  rw [failed] at post
  cases post

def Callable (text : List Nat) (ds : List Coverage.Decl) (id : Nat) : Prop :=
  ∃ ps k, signatureOf text ds id = some (ps, k) ∧ (∃ xs, Inputs ps xs) ∧
    ∀ xs, Inputs ps xs → ∃ v, Inputs [k] [v] ∧ invoke text ds id xs = some (.ok v) ∧
      ∀ w, invoke text ds id xs = some (.ok w) → v = w

theorem TypedTotal.callable (h : TypedTotal text ds i j) : Callable text ds i := by
  obtain ⟨ps, k, body, _, examples, law⟩ := h
  refine ⟨_, _, body, examples, ?_⟩
  intro xs valid
  obtain ⟨v, returned, typed, _, unique⟩ := law _ valid
  exact ⟨v, typed, returned.1, unique⟩

theorem TotalPost.callable (h : TotalPost text ds j) : Callable text ds j := by
  obtain ⟨ps, sig, law⟩ := h
  refine ⟨_, _, sig, input_exists _, ?_⟩
  intro xs valid
  obtain ⟨b, res⟩ := law _ valid
  refine ⟨_, .bool b .nil, res, ?_⟩
  intro w eq
  rw [res] at eq
  cases eq
  rfl

-- A total, single-valued postcondition decides equality with the answer.
theorem exact_boolean (exactResult : ExactResult text ds i j) (total : TotalPost text ds j)
    (body : signatureOf text ds i = some (ps, k))
    (post : signatureOf text ds j = some (ps ++ [k], .bool)) (valid : Inputs ps args) :
    ∃ v, Inputs [k] [v] ∧ Returns text ds i j args v ∧
      ∀ w, Inputs [k] [w] → ∀ b,
        (invoke text ds j (args ++ [w]) = some (.ok (.bool b)) ↔ (b = true ↔ v = w)) := by
  obtain ⟨v, typed, result, law⟩ := exactResult _ _ body _ valid
  obtain ⟨_, h, answered⟩ := total
  rw [post] at h
  cases h
  refine ⟨v, typed, result, ?_⟩
  intro w ok b
  obtain ⟨r, run⟩ := answered _ (valid.append ok)
  rw [← law w ok, Allows, run]
  cases b <;> cases r <;> simp

end Source.Scalar

namespace Source
open Coverage Scalar Primitive

variable {text : List Nat} {ds : List Decl} {ts : List Task} {d e : Decl} {i j : Nat}

def TotalLaw (text : List Nat) (ds : List Decl) : Task → Prop
  | .guard i => GuardCorrect text ds i
  | .pair _ j => TotalPost text ds j

def TotalLaws (text : List Nat) (ds : List Decl) : List Task → Prop
  | [] => True
  | t :: rest => TotalLaw text ds t ∧ TotalLaws text ds rest

theorem total_laws_iff : TotalLaws text ds ts ↔ ∀ t ∈ ts, TotalLaw text ds t := by
  induction ts with
  | nil => simp [TotalLaws]
  | cons t ts ih => simp [TotalLaws, ih]

def TotalSpecifications (text : List Nat) : Prop :=
  TypedProgram text ∧ ∀ ds, declarationsOf text = some ds → TotalLaws text ds (tasks ds)

theorem total_specifications (typed : TypedProgram text) (read : declarationsOf text = some ds)
    (laws : TotalLaws text ds (tasks ds)) : TotalSpecifications text := by
  refine ⟨typed, ?_⟩
  intro other h
  rw [read] at h
  cases h
  exact laws

theorem TotalSpecifications.post (total : TotalSpecifications text)
    (read : declarationsOf text = some ds) (member : Task.pair i j ∈ tasks ds) :
    TotalPost text ds j := total_laws_iff.mp (total.2 ds read) _ member

theorem post_fault_refutes {args : List Datum} {f : Fault}
    (read : declarationsOf text = some ds) (member : Task.pair i j ∈ tasks ds)
    (bad : PostFault text ds j args f) : ¬ TotalSpecifications text :=
  fun h => bad.refutes (h.post read member)

def DeclarationTotal (text : List Nat) (ds : List Decl) (d : Decl) : Prop :=
  if d.predicate then
    ∃ p, predicate text ds d.id = some p ∧ ∀ v : Value, v.Valid → accepts p.domain v.tag →
      ∃ b, (callGuard p v).run = some b ∧ (b = true ↔ accepts p.target v.tag)
  else Callable text ds d.id

theorem same_declaration (distinct : (ds.map Decl.id).Nodup)
    (hd : d ∈ ds) (he : e ∈ ds) (same : d.id = e.id) : d = e := by
  induction ds with
  | nil => simp at hd
  | cons a ds ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp hd with rfl | left <;> rcases List.mem_cons.mp he with rfl | right
    · rfl
    · exact (distinct.1 (List.mem_map.mpr ⟨_, right, same.symm⟩)).elim
    · exact (distinct.1 (List.mem_map.mpr ⟨_, left, same⟩)).elim
    · exact ih distinct.2 left right

theorem TotalSpecifications.each (h : TotalSpecifications text)
    (read : declarationsOf text = some ds) (hd : d ∈ ds) : DeclarationTotal text ds d := by
  obtain ⟨_, same, cover, _⟩ := h.1.1
  rw [read] at same
  cases same
  obtain ⟨t, member, slot⟩ := List.mem_flatMap.mp ((exact_ids cover d.id).mpr ⟨d, hd, rfl⟩)
  have link := cover.2.2.2.2.2 _ member
  have distinct := cover.2.1
  cases t with
  | guard i =>
    obtain ⟨e, he, key, isGuard, _⟩ := link
    have eq := List.mem_singleton.mp slot
    have flag := (same_declaration distinct hd he (eq.trans key.symm)) ▸ isGuard
    have guard : GuardCorrect text ds i := total_laws_iff.mp (h.2 _ read) _ member
    obtain ⟨p, found, valid⟩ := guard
    rw [DeclarationTotal, flag, ite_eq_left rfl, eq]
    exact ⟨p, found, fun v _ ok => ⟨_, Outcome.run_ret _, valid v ok⟩⟩
  | pair i j =>
    obtain ⟨body, hb, bk, ordinary, _, post, hp, pk, spec, _⟩ := link
    simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at slot
    rcases slot with bodyId | postId
    · have eq := same_declaration distinct hd hb (bodyId.trans bk.symm)
      rw [DeclarationTotal, eq, ordinary, ite_eq_right (by decide), bk]
      exact (h.1.results read member).callable
    · have eq := same_declaration distinct hd hp (postId.trans pk.symm)
      rw [DeclarationTotal, eq, spec, ite_eq_right (by decide), pk]
      exact (h.post read member).callable

theorem exact_decision {ps : List Kind} {k : Kind} {args : List Datum}
    (unique : UniquelySpecified text) (total : TotalSpecifications text)
    (read : declarationsOf text = some ds) (member : Task.pair i j ∈ tasks ds)
    (body : signatureOf text ds i = some (ps, k)) (valid : Inputs ps args) :
    ∃ v, Inputs [k] [v] ∧ Returns text ds i j args v ∧
      ∀ w, Inputs [k] [w] → ∀ b,
        (invoke text ds j (args ++ [w]) = some (.ok (.bool b)) ↔ (b = true ↔ v = w)) := by
  obtain ⟨_, _, found, post, _⟩ := total.1.results read member
  rw [body] at found
  cases found
  exact exact_boolean (unique.exact_result read member) (total.post read member) body post valid

end Source

namespace Outcome

-- A loop comparing its aggregate with a candidate evaluates exactly the
-- same steps regardless of that candidate. Safety on the actual result
-- therefore gives safety on every candidate.
theorem Meets.post_ok {α : Type} {body : Outcome α} {post : α → Outcome Bool}
    (h : Meets body post) (candidate : α)
    (stable : ∀ v, (post v).ok = (post candidate).ok) : (post candidate).ok = true := by
  obtain ⟨v, _, good⟩ := h
  rw [← stable v]
  unfold run at good
  split at good
  · assumption
  · contradiction

end Outcome
