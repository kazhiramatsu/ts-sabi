import ObjectCollectionsRead

/- Completeness for the length language. Every valid triple can be
   realized with two ordinary objects and only bigint data properties.
   A rejected specification therefore has an actual executable witness.
   No native evaluation oracle is used in this construction. -/
namespace ECMA.Objects.Collections
open ECMA.Objects.ForIn

namespace Witness

-- a, ax, axx, ... are enumerable own strings. h-prefixed names
-- are hidden, p-prefixed names inherited, and symbols enumerable.
private def label (tag : UInt16) (index : Nat) : Key :=
  .str (tag :: List.replicate index 120)

private def shown : Key → Bool
  | .str (104 :: _) => false
  | _ => true

private def cell (k : Key) : Descriptor := ⟨.data (.big 1) true, shown k, true⟩

private def object (proto : Option Ref) (keys : List Key) : Obj :=
  { proto, props := keys.map fun k => (k, cell k) }

private def names (own symbols hidden : Nat) :=
  (List.range own).map (label 97) ++ (List.range symbols).map Key.sym ++
    (List.range hidden).map (label 104)

private def parentNames (n : Nat) := (List.range n).map (label 112)

private theorem label_nodup (tag : UInt16) (n : Nat) :
    ((List.range n).map (label tag)).Nodup := by
  apply List.Pairwise.map _ _ List.nodup_range
  intro a b ne eq
  have lengths := congrArg List.length (List.cons.inj (Key.str.inj eq)).2
  exact ne (by simpa using lengths)

private theorem names_nodup (own symbols hidden : Nat) : (names own symbols hidden).Nodup := by
  have unique : ((List.range symbols).map Key.sym).Nodup :=
    List.Pairwise.map _ (fun _ _ ne eq => ne (Key.sym.inj eq)) List.nodup_range
  simp [names, List.nodup_append, unique, label_nodup]
  simp [label]
  rintro _ _ _ (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> simp

private theorem own (proto : Option Ref) (keys : List Key) (k : Key) :
    (object proto keys).own k = if k ∈ keys then some (cell k) else none := by
  induction keys with
  | nil => simp [object, Obj.own]
  | cons a keys ih =>
    by_cases eq : k = a
    · subst a; simp [object, Obj.own]
    · have other : (k == a) = false := by simp [eq]
      unfold object Obj.own at *
      simp [List.lookup, other, eq, ih]

private theorem dedup (keys : List Key) (ok : keys.Nodup) : keys.eraseDups = keys := by
  induction keys with
  | nil => rfl
  | cons a tail ih =>
    have h := List.nodup_cons.mp ok
    rw [List.eraseDups_cons, List.filter_eq_self.mpr, ih h.2]
    intro b mem
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
    exact fun eq => h.1 (eq ▸ mem)

private theorem perm (proto : Option Ref) {keys : List Key} (ok : keys.Nodup) :
    (object proto keys).ownKeys.Perm keys := by
  unfold Obj.ownKeys
  apply (orderKeys_perm _).trans
  simp [object, List.map_map, Function.comp_def, dedup keys ok]

private theorem visible_iff (proto : Option Ref) {keys : List Key} (ok : keys.Nodup)
    (k : Key) (mem : k ∈ (object proto keys).ownKeys) :
    visible (object proto keys) k = shown k := by
  have hit := (perm proto ok).mem_iff.mp mem
  simp [visible, own, hit, cell]

private theorem spread_size (proto : Option Ref) {keys : List Key} (ok : keys.Nodup) :
    (spreadKeys (object proto keys)).length = (keys.filter shown).length := by
  rw [spreadKeys, List.filter_congr (visible_iff proto ok)]
  exact ((perm proto ok).filter shown).length_eq

private theorem listed_size (proto : Option Ref) {keys : List Key} (ok : keys.Nodup) :
    (listed (object proto keys)).length = ((keys.filter shown).filter text).length := by
  rw [← spread_strings, spreadKeys, List.filter_congr (visible_iff proto ok)]
  exact (((perm proto ok).filter shown).filter text).length_eq

private theorem skip (xs : List Nat) : xs.filter (fun _ => false) = [] := by
  simp [List.filter_eq_nil_iff]

private theorem keep (xs : List Nat) : xs.filter (fun _ => true) = xs :=
  List.filter_eq_self.mpr (fun _ _ => rfl)

private theorem cardinalities (a b c : Nat) :
    let o := object (some 1) (names a b c)
    (listed o).length = a ∧ o.ownKeys.length = a + b + c ∧ (spreadKeys o).length = a + b := by
  dsimp only
  have ok := names_nodup a b c
  rw [listed_size _ ok, spread_size _ ok, (perm _ ok).length_eq]
  simp [names, List.filter_map, Function.comp_def, label, shown, text, keep, skip, Nat.add_assoc]

private theorem inherited (n : Nat) :
    (listed (object none (parentNames n))).length = n := by
  rw [listed_size _ (show (parentNames n).Nodup from label_nodup _ _)]
  simp [parentNames, List.filter_map, Function.comp_def, label, shown, text, keep]


private theorem clear (a b c d : Nat) :
    (listed (object none (parentNames d))).filter
      (fun k => ((object (some 1) (names a b c)).own k).isNone) =
      listed (object none (parentNames d)) := by
  refine List.filter_eq_self.mpr fun k mem => ?_
  have present := (List.mem_filter.mp (List.mem_filter.mp mem).1).1
  have unique : (parentNames d).Nodup := label_nodup _ _
  have isParent := (perm none unique).mem_iff.mp present
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp isParent
  simp [own, names, label]

private def symbols (op : Op) (c : Counts) :=
  if op = .spread then c.result - c.own else 0

private def hidden (op : Op) (c : Counts) := c.all - c.own - symbols op c

private def extra (op : Op) (c : Counts) :=
  if op = .inherited then c.result - c.own else 0

def heap (op : Op) (c : Counts) : Heap
  | 0 => object (some 1) (names c.own (symbols op c) (hidden op c))
  | 1 => object none (parentNames (extra op c))
  | _ => {}

def chain (op : Op) (c : Counts) :=
  listed (heap op c 0) ++ listed (heap op c 1)

theorem admitted (op : Op) (c : Counts) : Admitted op (heap op c) 0 2 := by
  constructor
  · intro k _ visibleAt _
    unfold visible at visibleAt
    rw [heap, own] at visibleAt
    split at visibleAt
    · rename_i mem
      exact ⟨cell k, .big 1, true, by simp [heap, own, mem], rfl⟩
    · contradiction
  · intro _
    exact .next (.next (i := 1) .root)

theorem order (op : Op) (c : Counts) : Ordered op (heap op c) 0 2 (chain op c) := by
  intro _
  have parent : Order (heap op c) (some 1) 1 (listed (heap op c 1)) := by
    have base := Order.next (s := heap op c) (x := 1) (n := 0) (ks := []) .root
    simpa using base
  have full := Order.next (x := 0) parent
  have clean : (listed (heap op c 1)).filter
      (fun k => ((heap op c 0).own k).isNone) = listed (heap op c 1) := clear ..
  rw [clean] at full
  exact full

theorem counts_eq {op : Op} {c : Counts} (valid : Counts.Valid op c) :
    counts (heap op c 0) (op.expected (heap op c 0) (chain op c)) = c := by
  obtain ⟨shown, total, copied⟩ := cardinalities c.own (symbols op c) (hidden op c)
  have parent := inherited (extra op c)
  rw [counts, width]
  obtain ⟨a, b, r⟩ := c
  cases op <;>
    simp only [Op.selected, chain, List.length_append, heap, Counts.Valid, hidden, symbols, extra] at * <;>
    simp_all <;> omega

end Witness

-- A counterexample can be replayed independently of any hook choice.
variable {f : File} {c : Counts} {ts js : List Nat}

theorem File.counterexample_run (hit : f.counterexample = some c) (h : Hooks) :
    let s := Witness.heap f.op c
    ∃ out events, f.invoke h 2 0 s = some ⟨s, .ok out, events⟩ ∧
      counts (s 0) out = c ∧ f.holds (counts (s 0) out) = false := by
  obtain ⟨valid, bad⟩ := File.counterexample_correct hit
  have eq := Witness.counts_eq valid
  exact ⟨_, _, (Witness.order f.op c).correct (Witness.admitted f.op c) h (Nat.le_refl 2),
    eq, eq.symm ▸ bad⟩

theorem Corresponds.counterexample (pair : Corresponds ts js f)
    (hit : f.counterexample = some c) (h : Hooks) :
    let s := Witness.heap f.op c
    ∃ out events, runFile (readTS ts) f.name h 2 0 s = some ⟨s, .ok out, events⟩ ∧
      runFile (readJS js) f.name h 2 0 s = some ⟨s, .ok out, events⟩ ∧
      counts (s 0) out = c ∧ f.holds (counts (s 0) out) = false := by
  obtain ⟨out, events, ran, size, bad⟩ := File.counterexample_run hit h
  exact ⟨out, events, by simpa [runFile, pair.1] using ran,
    by simpa [runFile, pair.2] using ran, size, bad⟩

-- The finite comparison test is exact for actual runs on the model.
-- Rejecting an order type cannot introduce a spurious counterexample.
theorem File.verify_runs (file : File) :
    file.verify = true ↔
      ∀ s x n, Admitted file.op s x n → ∀ h fuel, n ≤ fuel → ∀ out events,
        file.invoke h fuel x s = some ⟨s, .ok out, events⟩ →
        file.holds (counts (s x) out) = true := by
  constructor
  · intro ok s x n adm h fuel enough out events actual
    obtain ⟨_, order⟩ := adm.ordered
    rw [invoke, order.correct adm h enough] at actual
    cases actual
    exact file.verify_iff.mp ok _ order.valid
  · intro all
    cases hit : file.counterexample with
    | none => simp [verify, hit]
    | some c =>
      obtain ⟨out, events, ran, _, bad⟩ :=
        File.counterexample_run hit (fun _ _ _ => unsupported)
      rw [all _ _ _ (Witness.admitted file.op c) _ _ (Nat.le_refl 2) out events ran] at bad
      contradiction

end ECMA.Objects.Collections
