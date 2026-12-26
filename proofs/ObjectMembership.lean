import ObjectPrototypeRead
import ObjectClass

/- ECMA-262 (2025) §§10.1.7.1, 7.3.21 and 13.10. The left
   operand of 'in' is already a property key. The instanceof operator
   is specialized to an ordinary, unbound constructor with the realm's
   default @@hasInstance. Proxies and custom handlers are excluded. -/
namespace ECMA.Objects

-- Inspect descriptors only. No [[Get]] is performed by 'in'.
def hasAlong (s : Heap) (k : Key) : Nat → Option Ref → Option Bool
  | _, none => some false
  | 0, some _ => none
  | n + 1, some x =>
    if ((s x).own k).isSome then some true else hasAlong s k n (s x).proto

def inOperator (k : Key) (fuel : Nat) : Val → Action Bool
  | .prim _ => typeError
  | .ref x => fun s => do
    let hit ← hasAlong s k fuel (some x)
    ret hit s

-- Walk only proper ancestors. A reference to the prototype itself
-- does not make an object an instance of its own constructor.
def inherits (s : Heap) (prototype : Ref) (fuel : Nat) (start : Option Ref) :=
  (safeParent s prototype fuel start).map (!·)

def defaultInstanceOf (h : Hooks) (lookupFuel fuel : Nat) (ctor : Ref) : Val → Action Bool
  | .prim _ => ret false
  | .ref x => do
    let .ref proto ← ordinaryGet h lookupFuel ctor prototypeKey (.ref ctor) | typeError
    fun s => do
      let hit ← inherits s proto fuel (s x).proto
      ret hit s

def HasAlong (s : Heap) (k : Key) (p : Option Ref) :=
  ∃ y, Reach s y p ∧ ((s y).own k).isSome = true

variable {s : Heap} {k : Key} {p : Option Ref} {fuel n : Nat} {ok : Bool} {x y : Ref}

theorem hasAlong_iff (found : hasAlong s k fuel p = some ok) :
    ok = true ↔ HasAlong s k p := by
  induction fuel generalizing p with
  | zero =>
    cases p with
    | none =>
      simp [hasAlong] at found
      constructor
      · simp [found]
      · rintro ⟨_, h, _⟩; cases h
    | some => contradiction
  | succ n ih =>
    cases p with
    | none =>
      simp [hasAlong] at found
      constructor
      · simp [found]
      · rintro ⟨_, h, _⟩; cases h
    | some i =>
      rw [hasAlong] at found
      split at found
      · case isTrue own =>
          cases found
          exact ⟨fun _ => ⟨i, .here, own⟩, fun _ => rfl⟩
      · case isFalse miss =>
          rw [ih found]
          constructor
          · rintro ⟨y, reach, hit⟩
            exact ⟨y, .step reach, hit⟩
          · rintro ⟨y, reach, hit⟩
            cases reach with
            | here => contradiction
            | step rest => exact ⟨y, rest, hit⟩

theorem inherits_iff (found : inherits s x fuel p = some ok) :
    ok = true ↔ Reach s x p := by
  unfold inherits at found
  cases inspected : safeParent s x fuel p with
  | none => rw [inspected] at found; contradiction
  | some b =>
    rw [inspected] at found
    cases found
    cases b
    · exact ⟨fun _ => unsafe_reaches inspected, fun _ => rfl⟩
    · exact ⟨by intro bad; contradiction, fun hit => False.elim (safe_clear inspected hit)⟩

theorem Prototypes.Depth.has (path : Prototypes.Depth s p n) (enough : n ≤ fuel) (k : Key) :
    ∃ hit, hasAlong s k fuel p = some hit := by
  induction path generalizing fuel with
  | root => exact ⟨false, by cases fuel <;> rfl⟩
  | @next i n _ ih =>
    cases fuel with
    | zero => contradiction
    | succ m =>
      rw [hasAlong]
      split
      · exact ⟨true, rfl⟩
      · exact ih (Nat.le_of_succ_le_succ enough)

theorem Prototypes.Depth.inherits (path : Prototypes.Depth s p n) (enough : n ≤ fuel)
    (prototype : Ref) : ∃ hit, Objects.inherits s prototype fuel p = some hit := by
  obtain ⟨v, checked⟩ := path.checked enough prototype
  exact ⟨!v, by simp [Objects.inherits, checked]⟩

theorem hasAlong_reparent (clear : ¬Reach s x p) (q : Option Ref) :
    hasAlong (reparent s x q) k fuel p = hasAlong s k fuel p := by
  induction fuel generalizing p with
  | zero => cases p <;> rfl
  | succ n ih =>
    cases p with
    | none => rfl
    | some i =>
      have ne : i ≠ x := by rintro rfl; exact clear .here
      rw [hasAlong, hasAlong, parent_other ne, ih (fun h => clear (.step h))]

theorem inherits_reparent (clear : ¬Reach s x p) (q : Option Ref) :
    inherits (reparent s x q) y fuel p = inherits s y fuel p := by
  unfold inherits
  congr 1
  induction fuel generalizing p with
  | zero => cases p <;> rfl
  | succ n ih =>
    cases p with
    | none => rfl
    | some i =>
      have ne : i ≠ x := by rintro rfl; exact clear .here
      rw [safeParent, safeParent, parent_other ne, ih (fun h => clear (.step h))]

theorem inOperator_hit (found : hasAlong s k fuel (some x) = some ok) :
    inOperator k fuel (.ref x) s = some ⟨s, .ok ok, []⟩ ∧
      (ok = true ↔ HasAlong s k (some x)) := by
  exact ⟨by simp [inOperator, found]; rfl, hasAlong_iff found⟩

theorem inOperator_getter {get set : Option Ref} {enumerable configurable : Bool}
    (own : (s x).own k = some ⟨.accessor get set, enumerable, configurable⟩) :
    inOperator k (fuel + 1) (.ref x) s = some ⟨s, .ok true, []⟩ :=
  (inOperator_hit (by simp [hasAlong, own])).1

theorem defaultInstanceOf_own {w e c : Bool} {ctor : Ref} (h : Hooks)
    (link : (s ctor).own prototypeKey = some ⟨.data (.ref y) w, e, c⟩)
    (found : inherits s y fuel (s x).proto = some ok) :
    defaultInstanceOf h 1 fuel ctor (.ref x) s = some ⟨s, .ok ok, []⟩ ∧
      (ok = true ↔ Reach s y (s x).proto) := by
  refine ⟨?_, inherits_iff found⟩
  have read : ordinaryGet h 1 ctor prototypeKey (.ref ctor) s =
      some ⟨s, .ok (.ref y), []⟩ := (Resolves.own link).get 0
  unfold defaultInstanceOf
  exact bind_ok (ys := []) read (by simp [found]; rfl)

end ECMA.Objects
