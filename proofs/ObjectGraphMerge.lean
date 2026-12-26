import ObjectGraphSpread

/- Multi-part literals. Object properties replace a previous value
   without moving its original position in the creation order. Array
   parts concatenate and get consecutive numeric indices. The newly
   reserved object is inaccessible while the source parts are read,
   so only the final descriptor of each slot has to be installed. -/
namespace ECMA.Objects.Graph
open Script (Linear number)
open Collections (Row)

def writeRow (v : Key × α) : List (Key × α) → List (Key × α)
  | [] => [v]
  | p :: rest => if v.1 = p.1 then v :: rest else p :: writeRow v rest

def combine (rows : List (Key × α)) :=
  rows.foldl (fun acc item => writeRow item acc) []

theorem writeRow_keys (v : Key × α) (rows : List (Key × α)) :
    (writeRow v rows).map Prod.fst =
      if v.1 ∈ rows.map Prod.fst then rows.map Prod.fst else (rows.map Prod.fst) ++ [v.1] := by
  induction rows with
  | nil => simp [writeRow]
  | cons head tail ih =>
    by_cases same : v.1 = head.1
    · simp [writeRow, same]
    · simp only [writeRow, same, ↓reduceIte, List.map_cons, List.mem_cons, false_or, ih]
      split <;> rfl

theorem combine_snoc (rows : List (Key × α)) (p : Key × α) :
    combine (rows ++ [p]) = writeRow p (combine rows) := by
  simp [combine, List.foldl_append]

theorem combine_keys (rows : List (Key × α)) :
    (combine rows).map Prod.fst = (rows.map Prod.fst).eraseDups := by
  suffices ∀ rev : List (Key × α),
      (combine rev.reverse).map Prod.fst = (rev.reverse.map Prod.fst).eraseDups by
    simpa using this rows.reverse
  intro rev
  induction rev with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.reverse_cons, combine_snoc, writeRow_keys, ih, List.mem_eraseDups,
      List.map_append, List.map_cons, List.map_nil, List.eraseDups_append]
    generalize tail.reverse.map Prod.fst = keys
    by_cases member : head.1 ∈ keys <;> simp [member, List.removeAll] <;> rfl

theorem writeRow_read (k : Key) (v : α) (rows : List (Key × α)) :
    (writeRow (k,v) rows).lookup k = some v := by
  induction rows with
  | nil => simp [writeRow]
  | cons head rest ih =>
    by_cases same : k = head.1
    · simp [writeRow, same]
    · obtain ⟨j, w⟩ := head
      simp only at same
      simp [writeRow, same, List.lookup, Bool.beq_eq_decide_eq, ih]

theorem writeRow_other {k j : Key} (v : α) (rows : List (Key × α)) (ne : j ≠ k) :
    (writeRow (k,v) rows).lookup j = rows.lookup j := by
  induction rows with
  | nil => simp [writeRow, List.lookup, ne, Bool.beq_eq_decide_eq]
  | cons head rest ih =>
    obtain ⟨idx, w⟩ := head
    by_cases same : k = idx
    · subst idx
      simp [writeRow, List.lookup, ne, Bool.beq_eq_decide_eq]
    · simp [writeRow, List.lookup, same, ih]

theorem combine_last (early later : List (Key × α)) (k : Key) (v : α)
    (last : k ∉ later.map Prod.fst) :
    (combine (early ++ (k,v) :: later)).lookup k = some v := by
  have keep : ∀ init : List (Key × α),
      (later.foldl (fun acc p => writeRow p acc) init).lookup k = init.lookup k := by
    induction later with
    | nil => exact fun _ => rfl
    | cons head tail ih =>
      obtain ⟨j, w⟩ := head
      simp only [List.map_cons, List.mem_cons, not_or] at last
      intro init
      rw [List.foldl_cons, ih last.2, writeRow_other _ _ last.1]
  simp only [combine, List.foldl_append, List.foldl_cons, keep]
  exact writeRow_read _ _ _

theorem materialize_overwrite (x : Int) (v : Key × Point Linear) (xs : Fields Linear) :
    materialize x (writeRow v xs) =
      writeRow (v.1, v.2.eval (number x)) (materialize x xs) := by
  induction xs with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨k, p⟩ := head
    obtain ⟨j, q⟩ := v
    by_cases same : j = k
    · subst j; simp [writeRow, materialize]
    · simp [writeRow, materialize, same] at ih ⊢
      exact ih

theorem materialize_combine (x : Int) (xs : Fields Linear) :
    materialize x (combine xs) = combine (materialize x xs) := by
  have fold : ∀ init : Fields Linear,
      materialize x (xs.foldl (fun acc p => writeRow p acc) init) =
        (materialize x xs).foldl (fun acc p => writeRow p acc) (materialize x init) := by
    induction xs with
    | nil => exact fun _ => rfl
    | cons head tail ih =>
      obtain ⟨k, p⟩ := head
      intro init
      rw [List.foldl_cons, ih, materialize_overwrite]
      rfl
  exact fold []


inductive Piece where
  | source (mode : Spread) (path : Path)
  | entry (key : Key) (value : Term)
  deriving DecidableEq, Repr

structure Gathered where
  fields : Fields Linear
  events : List Event

def Piece.reduce (s : Store) (env : Symbols) (dst : Ref) : Piece → Option Gathered
  | .source mode path => do
    let src ← path.address s env
    if dst = src then none else
      return ⟨← mode.rows s src, mode.events s src⟩
  | .entry k rhs => do return ⟨[(k, ← rhs.reduce s env)], []⟩

def Piece.exec (x : Int) (vars : Vars Val) : Piece → Action (List Row)
  | .source mode path => do mode.collect (← path.receiver vars)
  | .entry k rhs => do ret [(k, ← rhs.eval x vars)]

variable {s : Store} {env : Symbols} {dst : Ref} {g : Gathered}

theorem Piece.exact {part : Piece} (ok : part.reduce s env dst = some g) (x : Int) :
    part.exec x (concrete x env) (heap s x) =
      some ⟨heap s x, .ok (materialize x g.fields), g.events⟩ := by
  cases part with
  | source mode path =>
    obtain ⟨src, hit, next⟩ := Option.bind_eq_some_iff.mp ok
    split at next
    · contradiction
    · obtain ⟨rows, got, eq⟩ := Option.bind_eq_some_iff.mp next
      cases eq
      exact bind_ok (ys := mode.events s src) (Path.address_at hit x) (Spread.collect_exact got x)
  | entry k rhs =>
    obtain ⟨v, got, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact bind_ok (ys := []) (Term.at_input got x) rfl

def gather (s : Store) (env : Symbols) (dst : Ref) : List Piece → Option Gathered
  | [] => some ⟨[], []⟩
  | part :: rest => do
    let a ← part.reduce s env dst
    let b ← gather s env dst rest
    return ⟨a.fields ++ b.fields, a.events ++ b.events⟩

def collectPieces (x : Int) (vars : Vars Val) : List Piece → Action (List Row)
  | [] => ret []
  | part :: rest => do
    let a ← part.exec x vars
    let b ← collectPieces x vars rest
    ret (a ++ b)

theorem gather_exact {parts : List Piece} (ok : gather s env dst parts = some g) (x : Int) :
    collectPieces x (concrete x env) parts (heap s x) =
      some ⟨heap s x, .ok (materialize x g.fields), g.events⟩ := by
  induction parts generalizing g with
  | nil => cases ok; rfl
  | cons part rest ih =>
    obtain ⟨a, hit, next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, got, eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    simp only [materialize, List.map_append]
    apply bind_ok (Piece.exact hit x)
    rw [← List.append_nil b.events]
    exact bind_ok (ys := []) (ih got) rfl

inductive MergeKind where
  | object | array
  deriving DecidableEq, Repr

def MergeKind.finish (rows : List (Key × α)) : MergeKind → List (Key × α)
  | .object => combine rows
  | .array => reindex rows

def MergeKind.reserve (rows : Fields Linear) : MergeKind → Cell Locals.Expr
  | .object => (Spread.object []).reserve rows
  | .array => (Spread.array rows.length).reserve rows

theorem MergeKind.at_input (x : Int) (rows : Fields Linear) (kind : MergeKind) :
    materialize x (kind.finish rows) = kind.finish (materialize x rows) := by
  cases kind with
  | object => exact materialize_combine x rows
  | array => exact materialize_reindex x rows

structure Merge where
  kind : MergeKind
  parts : List Piece
  deriving DecidableEq, Repr

def Merge.reduce (s : Store) (env : Symbols) (dst : Ref) (m : Merge) : Option Delta := do
  let all ← gather s env dst m.parts
  let rows := m.kind.finish all.fields
  if (rows.map Prod.fst).Nodup ∧ s dst = (m.kind.reserve rows).linear ∧
      (s dst).fields.map Prod.fst = rows.map Prod.fst then
    let d ← populate dst s rows
    return ⟨d.store, fun x => all.events ++ d.events x⟩
  else none

def Merge.exec (x : Int) (vars : Vars Val) (dst : Ref) (m : Merge) : Action Unit := do
  let rows ← collectPieces x vars m.parts
  fill dst (m.kind.finish rows)

variable {m : Merge} {d : Delta}

theorem Merge.exact (ok : m.reduce s env dst = some d) :
    Layout s d.store ∧ ∀ x, m.exec x (concrete x env) dst (heap s x) = some (d.out x ()) := by
  obtain ⟨all, collected, next⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at next
  split at next
  · obtain ⟨step, init, eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    obtain ⟨layout, ran⟩ := fill_exact init
    refine ⟨layout, fun x => ?_⟩
    apply bind_ok (gather_exact collected x)
    rw [← MergeKind.at_input]
    exact ran x
  · contradiction

theorem Merge.shallow (ok : m.reduce s env dst = some d) (collected : gather s env dst m.parts = some g) :
    (d.store dst).fields = m.kind.finish g.fields ∧ ∀ r, r ≠ dst → d.store r = s r := by
  obtain ⟨all, got, next⟩ := Option.bind_eq_some_iff.mp ok
  obtain rfl := Option.some.inj (got.symm.trans collected)
  dsimp only at next
  split at next
  · rename_i checks
    obtain ⟨step, init, eq⟩ := Option.bind_eq_some_iff.mp next
    cases eq
    exact ⟨initialized_fields (d := step) init checks.1 checks.2.2,
      fun _ ne => initialized_elsewhere (d := step) init ne⟩
  · contradiction

-- Creation order keeps the first occurrence. The value (including
-- the identity of a nested object) is from the last occurrence.
theorem Merge.first_keys (ok : m.reduce s env dst = some d)
    (collected : gather s env dst m.parts = some g) (obj : m.kind = .object) :
    (d.store dst).fields.map Prod.fst = (g.fields.map Prod.fst).eraseDups := by
  rw [(shallow ok collected).1, obj]
  exact combine_keys _

theorem Merge.last_wins (ok : m.reduce s env dst = some d)
    (collected : gather s env dst m.parts = some g) (obj : m.kind = .object)
    {early later : Fields Linear} {k : Key} {v : Point Linear}
    (rows : g.fields = early ++ (k,v) :: later) (last : k ∉ later.map Prod.fst) :
    (d.store dst).fields.lookup k = some v := by
  rw [(shallow ok collected).1, obj, rows]
  exact combine_last _ _ _ _ last

theorem Merge.array_at (ok : m.reduce s env dst = some d)
    (collected : gather s env dst m.parts = some g) (arr : m.kind = .array)
    {i : Nat} {k : Key} {v : Point Linear} (has : g.fields[i]? = some (k,v)) :
    (d.store dst).fields[i]? = some (Key.index i, v) := by
  rw [(shallow ok collected).1, arr]
  exact reindex_at has

end ECMA.Objects.Graph
