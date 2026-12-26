import Decision
import Conversion

/- Dense Array.find and Array.findIndex use the same left-to-right search.
   Keep both the value and its position, so equality of duplicate elements
   cannot obscure which occurrence was chosen. -/
namespace Locate
variable {α : Type}

def next (hit : Nat × α) : Nat × α := (hit.1 + 1, hit.2)

def first (p : α → Bool) : List α → Option (Nat × α)
  | [] => none
  | x :: xs => if p x then some (0, x) else (first p xs).map next

def eval (p : α → Option Bool) : List α → Option (Option (Nat × α))
  | [] => some none
  | x :: xs => (p x).bind fun b =>
    if b then some (some (0, x)) else (eval p xs).map (Option.map next)

theorem first_value (p : α → Bool) (xs : List α) :
    (first p xs).map Prod.snd = xs.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [first, h, next, Function.comp_def] at *
    exact ih

theorem first_position (p : α → Bool) (xs : List α) :
    (first p xs).map Prod.fst = xs.findIdx? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [first, List.findIdx?_cons, h, next, Function.comp_def] at *
    rw [← ih]
    cases first p xs <;> rfl

theorem missing (p : α → Option Bool) (xs : List α) :
    eval p xs = some none ↔ ∀ x ∈ xs, p x = some false := by
  induction xs with
  | nil => simp [eval]
  | cons x xs ih =>
    rw [eval]
    cases h : p x with
    | none => simp [h]
    | some b => cases b <;> simp [h, ← ih]

theorem found (p : α → Option Bool) (xs : List α) (i : Nat) (v : α) :
    eval p xs = some (some (i, v)) ↔
    ∃ before after, xs = before ++ v :: after ∧ before.length = i ∧
      (∀ y ∈ before, p y = some false) ∧ p v = some true := by
  induction xs generalizing i with
  | nil => simp [eval]
  | cons x xs ih =>
    rw [eval]
    constructor
    · cases hx : p x with
      | none => simp
      | some b =>
        cases b
        · simp only [Option.bind_some, Bool.false_eq_true, ite_false, Option.map_eq_some_iff]
          rintro ⟨_, hs, ⟨⟨j, y⟩, rfl, eq⟩⟩
          cases eq
          obtain ⟨before, after, h, hi, hp, hy⟩ := (ih j).mp hs
          exact ⟨x :: before, after, by simp [h], by simp [hi], by simpa [hx] using hp, hy⟩
        · simp only [Option.bind_some, ite_true, Option.some.injEq, Prod.mk.injEq]
          rintro ⟨rfl, rfl⟩
          exact ⟨[], xs, rfl, rfl, by simp, hx⟩
    · rintro ⟨_ | ⟨y, ys⟩, zs, h, hi, hp, hv⟩
      · simp_all
      · simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, hxs⟩ := h
        have hx := hp x (by simp)
        have hs := (ih ys.length).mpr ⟨ys, zs, hxs, rfl, fun a ha => hp a (by simp [ha]), hv⟩
        simp [hx, hs, next, ← hi]

end Locate

namespace Outcome
variable {α : Type}

def locate (p : α → Outcome Bool) (xs : List α) : Outcome (Option (Nat × α)) :=
  ⟨Locate.first (fun x => (p x).value) xs, (someIn p xs).ok, (someIn p xs).fault⟩

theorem locate_fault (p : α → Outcome Bool) (xs : List α) (fault : Fault) :
    (locate p xs).failure = some fault ↔
    First true p xs (fun x => (p x).failure = some fault) :=
  fault_iff_first true p xs fault

theorem run_locate (p : α → Outcome Bool) (xs : List α) :
    (locate p xs).run = Locate.eval (fun x => (p x).run) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Locate.eval, ← ih]
    cases ho : (p x).ok <;> cases hv : (p x).value <;> cases hs : (someIn p xs).ok <;>
      simp [locate, run, someIn, ho, hv, hs, Locate.first]

end Outcome

namespace Term
variable {α : Type}

def locate (p : α → Term Bool) (xs : List α) : Term (Option (Nat × α)) :=
  ⟨Locate.eval (fun x => (p x).eval) xs, Outcome.locate (fun x => (p x).out) xs, by
    simp only [Outcome.run_locate, preserves]⟩

theorem locate_first (p : α → Term Bool) (xs : List α) (i : Nat) (v : α) :
    (locate p xs).eval = some (some (i, v)) ↔
    ∃ before after, xs = before ++ v :: after ∧ before.length = i ∧
      (∀ y ∈ before, (p y).eval = some false) ∧ (p v).eval = some true :=
  Locate.found _ _ _ _

end Term

namespace Locate

def indexNumber : Option Nat → JSNumber
  | none => .ord (-0x3ff0000000000000)
  | some i => .fromBig (Int.ofNat i)

theorem index_exact (i : Option Nat) (h : ∀ k, i = some k → k < 2 ^ 53) :
    (indexNumber i).toBig? = some ((i.map Int.ofNat).getD (-1)) := by
  cases i with
  | none => decide +kernel
  | some k => exact JSNumber.length_conversion k (h _ rfl)

@[simp] theorem index_valid (i : Option Nat) : (indexNumber i).Valid := by
  cases i with
  | none => simp [indexNumber, Rounding.infinity]
  | some _ => exact JSNumber.valid_fromBig _

-- Hide the magnitude calculation from the ordering proofs. Only the
-- sign is needed here, even for lengths beyond the native array bound.
private theorem index_rank (n : Nat) :
    ∃ m : Nat, (indexNumber (some n)).raw = .ord m := by
  refine ⟨Rounding.round (n * JSNum.scale) 1, ?_⟩
  simp [indexNumber, JSNumber.fromBig, JSNum.signed, Int.not_lt.mpr (Int.natCast_nonneg n)]

@[simp] theorem index_nonneg (i : Option Nat) :
    (JSNum.ord 0).le (indexNumber i).raw = i.isSome := by
  cases i with
  | none => rfl
  | some n =>
    obtain ⟨m, h⟩ := index_rank n
    rw [h]; simp

@[simp] theorem index_negative (i : Option Nat) :
    (indexNumber i).raw.lt (.ord 0) = !i.isSome := by
  cases i with
  | none => rfl
  | some n =>
    obtain ⟨m, h⟩ := index_rank n
    rw [h]; simp

@[simp] theorem index_sentinel (i : Option Nat) :
    (indexNumber i).raw.eq (.ord (-0x3ff0000000000000)) = !i.isSome := by
  cases i with
  | none => rfl
  | some n =>
    obtain ⟨m, h⟩ := index_rank n
    rw [h]; simp

@[simp] theorem index_exists {α : Type} (p : α → Bool) (xs : List α) :
    (xs.findIdx? p).isSome = xs.any p := by
  rw [← first_position, ← List.isSome_find?, ← first_value]
  cases first p xs <;> rfl

theorem array_index_exact {α : Type} (p : α → Bool) (xs : List α)
    (h : xs.length < 2 ^ 32) :
    (indexNumber (xs.findIdx? p)).toBig? = some (((xs.findIdx? p).map Int.ofNat).getD (-1)) := by
  apply index_exact
  intro k hk
  have := (List.findIdx?_eq_some_iff_findIdx_eq.mp hk).1
  omega

end Locate

namespace Term
variable {α : Type}

def findItem (p : α → Term Bool) (xs : List α) : Term (Option α) :=
  unary (locate p xs) (Option.map Prod.snd)

def findIndex (p : α → Term Bool) (xs : List α) : Term JSNumber :=
  unary (locate p xs) (fun hit => Locate.indexNumber (hit.map Prod.fst))

@[simp] theorem findItem_ok (p : α → Term Bool) (xs : List α) :
    (findItem p xs).out.ok = (Outcome.someIn (fun x => (p x).out) xs).ok := by
  simp [findItem, locate, Outcome.locate]

@[simp] theorem findIndex_ok (p : α → Term Bool) (xs : List α) :
    (findIndex p xs).out.ok = (Outcome.someIn (fun x => (p x).out) xs).ok := by
  simp [findIndex, locate, Outcome.locate]

@[simp] theorem findItem_value (p : α → Term Bool) (xs : List α) :
    (findItem p xs).out.value = xs.find? (fun x => (p x).out.value) :=
  Locate.first_value _ _

@[simp] theorem findIndex_value (p : α → Term Bool) (xs : List α) :
    (findIndex p xs).out.value = Locate.indexNumber (xs.findIdx? (fun x => (p x).out.value)) :=
  congrArg Locate.indexNumber (Locate.first_position _ _)

theorem findItem_none (p : α → Term Bool) (xs : List α) :
    (findItem p xs).eval = some none ↔ ∀ y ∈ xs, (p y).eval = some false := by
  change (Locate.eval (fun x => (p x).eval) xs).map (Option.map Prod.snd) = some none ↔ _
  simp [Locate.missing]

theorem findItem_some (p : α → Term Bool) (xs : List α) (v : α) :
    (findItem p xs).eval = some (some v) ↔
    ∃ before after, xs = before ++ v :: after ∧
      (∀ y ∈ before, (p y).eval = some false) ∧ (p v).eval = some true := by
  change (locate p xs).eval.map (Option.map Prod.snd) = some (some v) ↔ _
  simp only [Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, hs, ⟨⟨i, a⟩, rfl, rfl⟩⟩
    obtain ⟨ys, zs, eq, _, before, hit⟩ := (locate_first ..).mp hs
    exact ⟨ys, zs, eq, before, hit⟩
  · rintro ⟨ys, zs, eq, before, hit⟩
    exact ⟨_, (locate_first p xs ys.length v).mpr ⟨ys, zs, eq, rfl, before, hit⟩,
      (ys.length, v), rfl, rfl⟩

end Term
