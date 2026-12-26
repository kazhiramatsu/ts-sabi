import ObjectLaws
import EffectHeapRead

/- Execute the parsed two-reference program using ordinary property
   operations. The precondition concerns precisely the two balance
   descriptors, which may be the *same* descriptor. All prototypes,
   private fields, other own properties, callbacks and payloads are
   arbitrary. No hooks fire under this precondition. -/
namespace ECMA.Objects.Balance
open ECMA.Effect.Heap (File Change advance)

def key : Key := .str [98,97,108,97,110,99,101] -- balance

def Has (s : Heap) (o : Ref) (x : Int) : Prop :=
  ∃ enum config, (s o).own key = some ⟨.data (.big x) true, enum, config⟩

def Frame (l r : Ref) (s t : Heap) : Prop :=
  (∀ i, i ≠ l → i ≠ r → t i = s i) ∧
    ∀ i, (t i).proto = (s i).proto ∧ (t i).privates = (s i).privates ∧
       (t i).extensible = (s i).extensible ∧ ∀ k ≠ key, (t i).own k = (s i).own k

def change (hooks : Hooks) (l r : Ref) (n : Int) (op : Change) : Action Unit := do
  let target := (op.target l r).base
  let .prim old ← ordinaryGet hooks 1 target key (.ref target) | unsupported
  let some result := binary op.op old (.big n) | unsupported
  match result with
  | .error err => abrupt (.error err)
  | .ok value => requireSet (ordinarySet hooks 1 target key (.prim value) (.ref target))

def run (hooks : Hooks) (l r : Ref) (n : Int) : List Change → Action Val
  | [] => ret .undef
  | op :: rest => do
    change hooks l r n op
    run hooks l r n rest

variable {s t u : Heap} {l r i : Ref} {x y : Int}

theorem Has.unique (a : Has s i x) (b : Has s i y) : x = y := by
  obtain ⟨_, _, first⟩ := a
  obtain ⟨_, _, second⟩ := b
  have := first.symm.trans second
  simp [Val.big] at this
  exact this.1

theorem Frame.trans (a : Frame l r s t) (b : Frame l r t u) : Frame l r s u := by
  refine ⟨fun j hj hk => (b.1 j hj hk).trans (a.1 j hj hk), ?_⟩
  intro j
  obtain ⟨proto, priv, ext, keys⟩ := a.2 j
  obtain ⟨proto', priv', ext', keys'⟩ := b.2 j
  exact ⟨proto'.trans proto, priv'.trans priv, ext'.trans ext, fun k hk => (keys' k hk).trans (keys k hk)⟩

theorem change_own (hooks : Hooks) (n : Int) (op : Change) (target : (op.target l r).base = i)
    (given : Has s i x) :
    ∃ t, change hooks l r n op s =
          some ⟨t, .ok (), [.define i key (.big (op.update x n))]⟩ ∧
      Has t i (op.update x n) ∧ (∀ j ≠ i, t j = s j) ∧ Frame l r s t := by
  obtain ⟨en, conf, found⟩ := given
  let d : Descriptor := ⟨.data (.big (op.update x n)) true, en, conf⟩
  let obj := (s i).define key d
  let next := put s i obj
  have changed : (next i).own key = some d := by simp [next, obj]
  have other : ∀ j ≠ i, next j = s j := fun _ ne => put_other s obj ne
  refine ⟨next, ?_, ⟨en, conf, changed⟩, other, ?_, ?_⟩
  · have calcOp : binary op.op (.big x) (.big n) = some (.ok (.big (op.update x n))) := by
      cases op <;> rfl
    have read : ordinaryGet hooks 1 i key (.ref i) s = some ⟨s, .ok (.big x), []⟩ := by
      simp [ordinaryGet, found, ret]
    have write : ordinarySet hooks 1 i key (.big (op.update x n)) (.ref i) s =
        some ⟨next, .ok true, [.define i key (.big (op.update x n))]⟩ :=
      (Resolves.own found).writable rfl (by simp [dataDescriptor, found, d]) 0
    unfold change
    rw [target]
    apply bind_ok (t := s) (xs := []) (ys := [.define i key (.big (op.update x n))]) read
    simp only [Val.big, calcOp]
    exact bind_ok (ys := []) write rfl
  · intro j hl hr
    apply other
    rw [← target]
    cases op <;> assumption
  · intro j
    by_cases eq : j = i
    · subst j
      simp only [next, put_here]
      exact ⟨rfl, rfl, rfl, fun _ ne => Obj.own_other _ ne⟩
    · rw [other j eq]
      exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩

def Visible (s : Heap) (l r : Ref) (pair : Int × Int) := Has s l pair.1 ∧ Has s r pair.2

theorem one (hooks : Hooks) (n : Int) (op : Change) {pair : Int × Int}
    (init : Visible s l r pair) :
    ∃ t v, change hooks l r n op s = some ⟨t, .ok (), [.define (op.target l r).base key (.big v)]⟩ ∧
      Visible t l r (advance (l == r) n pair op) ∧ Frame l r s t := by
  obtain ⟨left, right⟩ := init
  have hit : (op.target l r).base = l ∨ (op.target l r).base = r := by
    cases op <;> first | exact .inl rfl | exact .inr rfl
  by_cases eq : l = r
  · subst r
    obtain ⟨t, ran, ok, _, frame⟩ := change_own hooks n op (hit.elim id id) left
    have same := left.unique right
    refine ⟨t, _, by rw [hit.elim id id]; exact ran, ?_, frame⟩
    cases op <;> simp [Visible, advance, ← same, ok]
  rcases hit with L | R
  · obtain ⟨t, ran, ok, rest, frame⟩ := change_own hooks n op L left
    have kept : Has t r pair.2 := by simpa only [Has, rest r (Ne.symm eq)] using right
    refine ⟨t, _, by rw [L]; exact ran, ?_, frame⟩
    cases op <;> simp [Change.target, Effect.Heap.balance, Ne.symm eq] at L <;>
      simp [Visible, advance, eq, ok, kept]
  · obtain ⟨t, ran, ok, rest, frame⟩ := change_own hooks n op R right
    have kept : Has t l pair.1 := by simpa only [Has, rest l eq] using left
    refine ⟨t, _, by rw [R]; exact ran, ?_, frame⟩
    cases op <;> simp [Change.target, Effect.Heap.balance, eq] at R <;>
      simp [Visible, advance, eq, ok, kept]

-- One define event for each assignment, in source order. No accessor is
-- called and no mutation to any other property is possible.
def Writes (l r : Ref) : List Change → List Event → Prop
  | [], events => events = []
  | op :: rest, events => ∃ v tail,
      events = .define (op.target l r).base key (.big v) :: tail ∧ Writes l r rest tail

theorem simulate (hooks : Hooks) (n : Int) (code : List Change) {pair : Int × Int}
    (init : Visible s l r pair) :
    ∃ t events, run hooks l r n code s = some ⟨t, .ok .undef, events⟩ ∧
      Visible t l r (code.foldl (advance (l == r) n) pair) ∧
      Frame l r s t ∧ Writes l r code events := by
  induction code generalizing s pair with
  | nil => exact ⟨s, [], rfl, init, by simp [Frame], rfl⟩
  | cons op rest ih =>
    obtain ⟨u, v, changed, state, prior⟩ := one hooks n op init
    obtain ⟨t, ys, ran, seen, after, trace⟩ := ih state
    refine ⟨t, .define (op.target l r).base key (.big v) :: ys, ?_, seen, prior.trans after,
      v, ys, rfl, trace⟩
    rw [run]
    exact bind_ok changed ran

theorem verified {f : File} (ok : Effect.Heap.Correct f) (hooks : Hooks) (n : Int)
    (left : Has s l x) (right : Has s r y) :
    ∃ t events after, run hooks l r n f.code s = some ⟨t, .ok .undef, events⟩ ∧
      Visible t l r after ∧ f.test (l == r) n x y after = some (.ok (.bool true)) ∧
      Frame l r s t ∧ Writes l r f.code events := by
  obtain ⟨t, evs, ran, seen, frame, writes⟩ := simulate hooks n f.code (pair := (x,y)) ⟨left, right⟩
  refine ⟨t, evs, _, ran, seen, ?_, frame, writes⟩
  have ⟨shared, separate⟩ := f.correct_iff.mp ok
  change f.probe (l == r) n x y = _
  by_cases eq : l = r
  · subst r
    rw [beq_self_eq_true, left.unique right]
    exact shared n y
  · rw [beq_eq_false_iff_ne.mpr eq]
    exact separate n x y

end ECMA.Objects.Balance
