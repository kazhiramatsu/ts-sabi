import Surface
import BigToken

/- Direct calls and the first callback argument of native array traversals
   are the only ways to call a module binding in the accepted fragment.
   The source walk visits arguments, conditions, arms, and nested blocks.
   A property name is never resolved as a module function. -/
namespace Source
abbrev Name := List Nat

structure Site where
  name : Name
  args : Option (List Item)

private def callback (method : Name) (args : List Item) : List Site :=
  if ["every", "some", "map", "filter", "find", "findIndex", "reduce"].any
      (fun m => method == letters m) then
    match args with
    | [.word f] | .word f :: .punct 44 :: _ => [⟨f, none⟩]
    | _ => []
  else []

private def direct (inside : List Item → Option (List Site)) (property : Bool) :
    List Item → Option (List Site)
  | [] => some []
  -- A spread starts an expression. Its final dot does not introduce a
  -- property, so a call such as [...make(x)] still needs an import.
  | .punct 46 :: .punct 46 :: .punct 46 :: rest => direct inside false rest
  | .word name :: .group 40 args :: ts => do
    let seen := if property then callback name args else [⟨name, some args⟩]
    let nested ← inside args
    let rest ← direct inside false ts
    some (seen ++ nested ++ rest)
  | .group _ contents :: ts => do
    let nested ← inside contents
    let rest ← direct inside false ts
    some (nested ++ rest)
  | t :: ts => direct inside (t.atCode 46) ts

def sites : Nat → List Item → Option (List Site)
  | 0, _ => none
  | fuel + 1, ts => direct (sites fuel) false ts

/- For the single-argument recursion rule, recover the actual bound and
   subtraction in each recursive call. An unsupported self-reference does
   not become a call with a presumed smaller argument. -/
structure Recurrence where
  bound : Nat
  offsets : List Nat

private def offset (param : Name) (site : Site) : Option Nat := do
  let args ← site.args
  let .word arg :: .punct 45 :: .word raw :: tail := args | none
  guard (arg == param && (tail.isEmpty || (tail.length == 1 && tail.head?.any (Item.atCode 44))))
  bigint raw

def readRecurrence (fuel : Nat) (e : Entry) : Option Recurrence := do
  let [param] := e.head.parameters | none
  let [.group 123 body] := e.body | none
  let .word test :: .group 40 [.word arg, .punct 60, .punct 61, .word raw] :: rest := body | none
  guard (test == letters "if" && arg == param)
  let bound ← bigint raw
  let (step, before) := rest.reverse.span (fun t => !(t.named "return"))
  let _ :: base := before | none
  guard (!base.isEmpty && !step.isEmpty)
  let initial ← sites fuel base.reverse
  guard (!initial.any fun s => s.name == e.head.name)
  let calls ← sites fuel step.reverse
  let recursive := calls.filter (fun s => s.name == e.head.name)
  let offsets ← recursive.mapM (offset param)
  some ⟨bound, offsets⟩

def recurrence (text : List Nat) (ds : List Coverage.Decl) (id : Nat) : Option Recurrence :=
  (lookup text ds id).bind (readRecurrence text.length)

def Recurrence.unitStep (r : Recurrence) : Bool :=
  r.bound == 0 && !r.offsets.isEmpty && r.offsets.all (· == 1)

theorem Recurrence.unit_iff (r : Recurrence) :
    r.unitStep = true ↔ r.bound = 0 ∧ r.offsets ≠ [] ∧ ∀ k ∈ r.offsets, k = 1 := by
  simp [unitStep, and_assoc]

def recursionsChecked (text : List Nat) (ds : List Coverage.Decl) (ids : List Nat) :=
  ids.all fun i => (recurrence text ds i).any Recurrence.unitStep

theorem recursion_checked {text : List Nat} {ds : List Coverage.Decl} {ids : List Nat}
    (checked : recursionsChecked text ds ids = true) {i : Nat} (hi : i ∈ ids) :
    ∃ r, recurrence text ds i = some r ∧ r.bound = 0 ∧
      r.offsets ≠ [] ∧ ∀ k ∈ r.offsets, k = 1 := by
  have test := List.all_eq_true.mp checked i hi
  cases h : recurrence text ds i with
  | none => simp [h] at test
  | some r =>
    rw [h] at test
    exact ⟨r, rfl, r.unit_iff.mp test⟩

theorem source_decreases {text : List Nat} {ds : List Coverage.Decl} {ids : List Nat}
    (checked : recursionsChecked text ds ids = true) {i : Nat} (hi : i ∈ ids)
    {r : Recurrence} (found : recurrence text ds i = some r)
    {n : Int} (branch : (r.bound : Int) < n) {k : Nat} (call : k ∈ r.offsets) :
    (n - k).toNat < n.toNat := by
  obtain ⟨r', hr, _, _, every⟩ := recursion_checked checked hi
  have same := Option.some.inj (hr.symm.trans found)
  subst r'
  have := every k call
  omega

end Source
