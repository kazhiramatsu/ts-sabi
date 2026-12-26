import EcmaArraySearch
import EcmaArrayMethodsTyped

/- Typed predicates can fail at any visited index. Both evaluators
   must stop at the same call, including when a later test would fail. -/
namespace ECMA.Arrays.Methods
open Primitive

variable {α : Type}

def tagged (p : Argument α → Term Bool) (xs : List α) (entry : α × Nat) :=
  p (call xs entry.2 entry.1)

private theorem every_scan (p : Argument α → Term Bool) (xs : List α) (entries : List (α × Nat)) :
    (scan false (typedPredicate p) xs () entries).result.map Option.isNone =
      entries.allM (fun e => (tagged p xs e).execute) := by
  induction entries with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨x, i⟩ := head
    rw [scan, typedPredicate, List.allM_cons, tagged]
    cases (p (call xs i x)).execute with
    | error => rfl
    | ok b =>
      cases b with
      | false => rfl
      | true => exact ih

theorem every_typed (p : Argument α → Term Bool) (xs : List α) :
    (every (typedPredicate p) () xs).result =
      (Term.everyIndexed (fun x i => p (call xs i x)) xs).execute := by
  rw [Term.execute_everyIndexed]
  exact every_scan p xs xs.zipIdx

private theorem some_scan (p : Argument α → Term Bool) (xs : List α) (entries : List (α × Nat)) :
    (scan true (typedPredicate p) xs () entries).result.map Option.isSome =
      entries.anyM (fun e => (tagged p xs e).execute) := by
  induction entries with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨x, i⟩ := head
    rw [scan, typedPredicate, List.anyM_cons, tagged]
    cases (p (call xs i x)).execute with
    | error => rfl
    | ok b =>
      cases b with
      | false => exact ih
      | true => rfl

theorem some_typed (p : Argument α → Term Bool) (xs : List α) :
    (someIn (typedPredicate p) () xs).result =
      (Term.someIndexed (fun x i => p (call xs i x)) xs).execute := by
  rw [Term.someIndexed, Term.execute_someIn]
  exact some_scan p xs xs.zipIdx

private theorem locate_scan (p : Argument α → Term Bool) (xs : List α) (entries : List (α × Nat)) :
    (scan true (typedPredicate p) xs () entries).result =
      (Term.findItem (tagged p xs) entries).execute := by
  unfold Term.findItem
  induction entries with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨x, i⟩ := head
    rw [scan, typedPredicate, Term.execute_unary, Term.execute_locate, tagged]
    cases (p (call xs i x)).execute with
    | error => rfl
    | ok b =>
      cases b with
      | true => rfl
      | false =>
        change (scan true _ xs () rest).result = _
        rw [ih, Term.execute_unary]
        cases (Term.locate (tagged p xs) rest).execute with
        | error => rfl
        | ok hit => cases hit <;> rfl

theorem search_typed (last : Bool) (p : Argument α → Term Bool) (xs : List α) :
    (findViaPredicate last (typedPredicate p) () xs).result =
      (Term.findItem (tagged p xs) (schedule last xs)).execute :=
  locate_scan ..

theorem find_typed (p : Argument α → Term Bool) (xs : List α) :
    (find false (typedPredicate p) () xs).result =
      (Term.findIndexed (fun x i => p (call xs i x)) xs).execute := by
  rw [Term.findIndexed, Term.execute_unary]
  simp only [find, Trace.map, search_typed]
  rfl

-- For the reverse direction the index of the entry in the schedule is
-- not its original index. Return the stored position.
theorem findIndex_typed (last : Bool) (p : Argument α → Term Bool) (xs : List α) :
    (findIndex last (typedPredicate p) () xs).result =
      (Term.unary (Term.findItem (tagged p xs) (schedule last xs))
        (fun hit => Locate.indexNumber (hit.map Prod.snd))).execute := by
  simp only [findIndex, Trace.map, search_typed, Term.execute_unary]

private theorem forward_indices (p : Argument α → Term Bool) (xs rest : List α) (start : Nat) :
    (scan true (typedPredicate p) xs () (rest.zipIdx start)).result.map (Option.map Prod.snd) =
      (Term.locate (tagged p xs) (rest.zipIdx start)).execute.map
        (Option.map fun e => start + e.1) := by
  induction rest generalizing start with
  | nil => rfl
  | cons x rest ih =>
    rw [List.zipIdx_cons, scan, typedPredicate, Term.execute_locate, tagged]
    cases (p (call xs start x)).execute with
    | error => rfl
    | ok b =>
      cases b with
      | true => rfl
      | false =>
        change (scan true _ xs () (rest.zipIdx (start + 1))).result.map _ = _
        rw [ih]
        cases (Term.locate (tagged p xs) (rest.zipIdx (start + 1))).execute with
        | error => rfl
        | ok hit =>
          cases hit with
          | none => rfl
          | some e => simp [Except.bind, Except.map, Locate.next, Nat.add_assoc, Nat.add_comm 1]

theorem findIndex_forward (p : Argument α → Term Bool) (xs : List α) :
    (findIndex false (typedPredicate p) () xs).result =
      (Term.findIndexWithIndex (fun x i => p (call xs i x)) xs).execute := by
  have positions := forward_indices p xs xs 0
  simp only [Nat.zero_add] at positions
  rw [Term.findIndexWithIndex, Term.findIndex, Term.execute_unary]
  change (scan true (typedPredicate p) xs () xs.zipIdx).result.map _ =
    (Term.locate (tagged p xs) xs.zipIdx).execute.map _
  have projected := congrArg (Except.map Locate.indexNumber) positions
  revert projected
  cases (scan true (typedPredicate p) xs () xs.zipIdx).result <;>
    cases (Term.locate (tagged p xs) xs.zipIdx).execute <;> exact id

end ECMA.Arrays.Methods
