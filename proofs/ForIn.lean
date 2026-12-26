import ObjectKeys
import ObjectPrototypeRead

/- ECMA-262 (2025), 14.7.5.9, 14.7.5.10.2.1 and 10.1.11. The receiver
   and every prototype are ordinary and remain unchanged. In this case
   EnumerateObjectProperties follows CreateForInIterator. Keys come from
   the existing ordered ordinary object model, including UTF-16 names,
   array-index spelling and symbols. Only enumerable string keys yield.
   Every own string name blocks inherited occurrences, even when hidden. -/
namespace ECMA.Objects.ForIn
open Prototypes

def text : Key → Bool
  | .str _ => true
  | .sym _ => false

def names (o : Obj) := o.ownKeys.filter text
def visible (o : Obj) (k : Key) := (o.own k).any Descriptor.enumerable
def listed (o : Obj) := (names o).filter (visible o)

theorem names_iff (o : Obj) (k : Key) :
    k ∈ names o ↔ text k = true ∧ (o.own k).isSome = true := by
  simp only [names, List.mem_filter, Obj.has_key, and_comm]

theorem listed_iff (o : Obj) (k : Key) :
    k ∈ listed o ↔ text k = true ∧ ∃ d, o.own k = some d ∧ d.enumerable = true := by
  rw [listed, List.mem_filter, names_iff, visible, Option.any_eq_true]
  constructor
  · exact fun ⟨⟨isText, _⟩, desc⟩ => ⟨isText, desc⟩
  · rintro ⟨isText, d, hit, shown⟩
    exact ⟨⟨isText, Option.isSome_iff_exists.mpr ⟨d, hit⟩⟩, d, hit, shown⟩

theorem listed_nodup (o : Obj) : (listed o).Nodup :=
  o.nodup_keys.sublist (List.filter_sublist.trans List.filter_sublist)

-- Each object contributes its visible numeric indices in ascending
-- order, followed by the remaining visible strings in creation order.
def created (o : Obj) := (o.props.map Prod.fst).eraseDups

private def byIndex (a b : Nat × Key) : Bool := a.1 ≤ b.1

def indices (o : Obj) :=
  let entries := (created o).filterMap fun k => k.arrayIndex.map fun i => (i, k)
  (entries.mergeSort byIndex).filter fun p => text p.2 && visible o p.2

def ordinaryNames (o : Obj) :=
  (created o).filter fun k => text k && k.arrayIndex.isNone && visible o k

theorem indices_sorted (o : Obj) :
    (indices o).Pairwise (fun a b => a.1 ≤ b.1) := by
  apply List.Pairwise.filter
  apply List.Pairwise.imp (R := fun a b => byIndex a b = true)
  · simp [byIndex]
  apply List.pairwise_mergeSort
  · simp [byIndex]
    omega
  · simp [byIndex]
    omega

theorem indices_sound (o : Obj) (i : Nat) (k : Key) (mem : (i, k) ∈ indices o) :
    k.arrayIndex = some i ∧ k ∈ listed o := by
  obtain ⟨sorted, shown⟩ := List.mem_filter.mp mem
  obtain ⟨key, _, eq⟩ := List.mem_filterMap.mp (List.mem_mergeSort.mp sorted)
  obtain ⟨j, index, pair⟩ := Option.map_eq_some_iff.mp eq
  cases pair
  obtain ⟨isText, visible⟩ := Bool.and_eq_true_iff.mp shown
  exact ⟨index, (listed_iff o _).mpr ⟨isText, (Option.any_eq_true ..).mp visible⟩⟩

theorem listed_order (o : Obj) :
    listed o = (indices o).map Prod.snd ++ ordinaryNames o := by
  let symbol := fun k : Key => match k with
    | .str _ => false
    | .sym _ => true
  have discard : (((created o).filter symbol).filter text).filter (visible o) = [] := by
    have clean : ((created o).filter symbol).filter text = [] := by
      rw [List.filter_eq_nil_iff]
      intro k mem
      have yes := (List.mem_filter.mp mem).2
      cases k <;> simp_all [symbol, text]
    rw [clean]; rfl
  unfold listed names Obj.ownKeys orderKeys
  simp only [List.filter_append]
  erw [discard, List.append_nil]
  congr 1
  · simp only [indices, created, List.filter_map, List.filter_filter, Function.comp_def]
    congr 1
    apply List.filter_congr
    intro p _
    exact Bool.and_comm _ _
  · unfold ordinaryNames created
    simp only [List.filter_filter]
    apply List.filter_congr
    intro k _
    cases k <;> simp [text, Bool.and_comm]

-- A declarative, receiver-first order. Each level filters inherited
-- names by property presence alone, independently of enumerability.
inductive Order (s : Heap) : Option Ref → Nat → List Key → Prop
  | root : Order s none 0 []
  | next {x n ks} : Order s (s x).proto n ks →
      Order s (some x) (n+1) (listed (s x) ++ ks.filter (fun k => ((s x).own k).isNone))

variable {s : Heap} {x : Ref} {p : Option Ref} {n fuel : Nat} {keys : List Key}

theorem ordered (path : Depth s p n) : ∃ keys, Order s p n keys := by
  induction path with
  | root => exact ⟨_, .root⟩
  | next _ ih =>
    obtain ⟨_, tail⟩ := ih
    exact ⟨_, .next tail⟩

theorem Order.path (order : Order s p n keys) : Depth s p n := by
  induction order with
  | root => exact .root
  | next _ ih => exact .next ih

theorem Order.unique {other : List Key} {m : Nat}
    (one : Order s p n keys) (two : Order s p m other) : n = m ∧ keys = other := by
  induction one generalizing m other with
  | root => cases two; exact ⟨rfl, rfl⟩
  | next _ ih =>
    cases two with
    | next tail =>
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

theorem Order.strings (order : Order s p n keys) : ∀ k ∈ keys, text k = true := by
  induction order with
  | root => simp
  | @next x n ks _ ih =>
    intro k mem
    rcases List.mem_append.mp mem with own | inherited
    · exact ((listed_iff _ _).mp own).1
    · exact ih k (List.mem_filter.mp inherited).1

theorem Order.no_symbols (order : Order s p n keys) (id : Nat) : .sym id ∉ keys := by
  intro mem
  have := order.strings _ mem
  contradiction

theorem Order.nodup (order : Order s p n keys) : keys.Nodup := by
  induction order with
  | root => exact List.nodup_nil
  | @next x n ks _ ih =>
    refine List.nodup_append.mpr ⟨listed_nodup _, ih.sublist List.filter_sublist, ?_⟩
    rintro k own _ inherited rfl
    obtain ⟨_, d, found, _⟩ := (listed_iff _ _).mp own
    have missing := (List.mem_filter.mp inherited).2
    simp [found] at missing

theorem Order.mem_iff (order : Order s (some x) n keys) (k : Key) :
    k ∈ keys ↔ text k = true ∧ ∃ m d, m ≤ n ∧
      Resolves s k x m (some d) ∧ d.enumerable = true := by
  induction n generalizing x keys with
  | zero => cases order
  | succ n ih =>
    cases order with
    | @next _ _ inherited tail =>
      rw [List.mem_append, listed_iff, List.mem_filter, Option.isNone_iff_eq_none]
      constructor
      · rintro (⟨isText, d, found, shown⟩ | ⟨inside, clear⟩)
        · exact ⟨isText, 1, d, Nat.succ_le_succ (Nat.zero_le n), .own found, shown⟩
        · cases parent : (s x).proto with
          | none => rw [parent] at tail; cases tail; contradiction
          | some y =>
            rw [parent] at tail
            obtain ⟨isText, m, d, bound, found, shown⟩ := (ih tail).mp inside
            exact ⟨isText, m+1, d, Nat.succ_le_succ bound, .parent clear parent found, shown⟩
      · rintro ⟨isText, m, d, bound, found, shown⟩
        cases found with
        | own hit => exact .inl ⟨isText, d, hit, shown⟩
        | parent clear parent route =>
          rw [parent] at tail
          exact .inr ⟨(ih tail).mpr
            ⟨isText, _, d, Nat.le_of_succ_le_succ bound, route, shown⟩, clear⟩

-- A hidden descriptor at *any* level reached first suppresses the key
-- even if an enumerable descriptor exists further up the chain.
theorem Order.hidden {k : Key} {m : Nat} {d : Descriptor} (order : Order s (some x) n keys)
    (first : Resolves s k x m (some d)) (hidden : d.enumerable = false) :
    k ∉ keys := by
  intro mem
  obtain ⟨_, _, _, _, found, shown⟩ := (order.mem_iff k).mp mem
  obtain rfl := Option.some.inj (first.unique found).2
  exact Bool.false_ne_true (hidden.symm.trans shown)

def fresh (seen : List Key) (k : Key) : Bool := !seen.contains k

-- An executable iterator collects not-yet-visited string keys from
-- [[OwnPropertyKeys]]. All these strings enter the visited collection
-- before the prototype is inspected. Only visible ones are emitted.
def enumerate (s : Heap) : Nat → Option Ref → List Key → Option (List Key)
  | _, none, _ => some []
  | 0, some _, _ => none
  | fuel + 1, some x, seen => do
    let strings := names (s x)
    let pending := strings.filter (fresh seen)
    let tail ← enumerate s fuel (s x).proto (strings ++ seen)
    return pending.filter (visible (s x)) ++ tail

private theorem new_names (o : Obj) (seen : List Key) (k : Key) (isText : text k = true) :
    fresh (names o ++ seen) k = (fresh seen k && (o.own k).isNone) := by
  apply Bool.eq_iff_iff.mpr
  cases h : o.own k <;> simp [fresh, names_iff, isText, h]

theorem Order.enumerated (order : Order s p n keys) (enough : n ≤ fuel) (seen : List Key) :
    enumerate s fuel p seen = some (keys.filter (fresh seen)) := by
  induction order generalizing fuel seen with
  | root => cases fuel <;> rfl
  | @next x n inherited tail ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      simp only [enumerate, ih (Nat.le_of_succ_le_succ enough), List.filter_append]
      have here : ((names (s x)).filter (fresh seen)).filter (visible (s x)) =
          (listed (s x)).filter (fresh seen) := by
        simp only [listed, List.filter_filter]
        apply List.filter_congr
        intro k _
        exact Bool.and_comm _ _
      have rest : inherited.filter (fresh (names (s x) ++ seen)) =
          (inherited.filter (fun k => ((s x).own k).isNone)).filter (fresh seen) := by
        rw [List.filter_filter]
        exact List.filter_congr fun k mem => new_names _ _ _ (tail.strings k mem)
      rw [here, rest]
      rfl

theorem Order.collected (order : Order s p n keys) (enough : n ≤ fuel) :
    enumerate s fuel p [] = some keys := by
  rw [order.enumerated enough]
  simp [fresh]

theorem enumerate_path {seen : List Key} (hit : enumerate s fuel p seen = some keys) :
    ∃ d, d ≤ fuel ∧ Depth s p d := by
  induction fuel generalizing p seen keys with
  | zero =>
    cases p with
    | none => exact ⟨0, Nat.le_refl _, .root⟩
    | some => contradiction
  | succ fuel ih =>
    cases p with
    | none => exact ⟨0, Nat.zero_le _, .root⟩
    | some x =>
      rw [enumerate] at hit
      obtain ⟨_, accepted, _⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨d, bound, path⟩ := ih accepted
      exact ⟨d+1, Nat.succ_le_succ bound, .next path⟩

theorem enumerate_iff :
    enumerate s fuel p [] = some keys ↔ ∃ n, n ≤ fuel ∧ Order s p n keys := by
  constructor
  · intro accepted
    obtain ⟨n, bound, path⟩ := enumerate_path accepted
    obtain ⟨_, order⟩ := ordered path
    obtain rfl := Option.some.inj ((order.collected bound).symm.trans accepted)
    exact ⟨n, bound, order⟩
  · exact fun ⟨_, bound, order⟩ => order.collected bound

-- Only the properties whose values will actually be read need to hold
-- bigint data. No assumption is made about writable/configurable bits,
-- symbol values, private fields, hidden getters or shadowed descriptors.
def Data (s : Heap) (x : Ref) : Prop :=
  ∀ k m d, text k = true → Resolves s k x m (some d) → d.enumerable = true →
    ∃ v writable, d.kind = .data (.big v) writable

def Admitted (s : Heap) (x : Ref) (n : Nat) := Depth s (some x) n ∧ Data s x

inductive Values (s : Heap) (x : Ref) (n : Nat) : List Key → List Int → Prop
  | nil : Values s x n [] []
  | cons {k m d v w ks vs}
      (within : m ≤ n) (found : Resolves s k x m (some d))
      (kind : d.kind = .data (.big v) w) (rest : Values s x n ks vs) :
      Values s x n (k :: ks) (v :: vs)

theorem Order.values (order : Order s (some x) n keys) (data : Data s x) :
    ∃ vs, Values s x n keys vs := by
  have reads : ∀ k ∈ keys, ∃ m d v w, m ≤ n ∧
      Resolves s k x m (some d) ∧ d.kind = .data (.big v) w := by
    intro k mem
    obtain ⟨isText, m, d, bound, hit, shown⟩ := (order.mem_iff k).mp mem
    obtain ⟨v, w, prop⟩ := data _ _ _ isText hit shown
    exact ⟨m, d, v, w, bound, hit, prop⟩
  clear order
  induction keys with
  | nil => exact ⟨[], .nil⟩
  | cons k ks ih =>
    obtain ⟨_, _, v, _, bound, hit, prop⟩ := reads _ List.mem_cons_self
    obtain ⟨vs, rest⟩ := ih (fun k h => reads k (List.mem_cons_of_mem _ h))
    exact ⟨v :: vs, .cons bound hit prop rest⟩

theorem Values.unique {vs ws : List Int}
    (one : Values s x n keys vs) (two : Values s x n keys ws) : vs = ws := by
  induction one generalizing ws with
  | nil => cases two; rfl
  | cons _ left data _ ih =>
    cases two with
    | cons _ right other rest =>
      obtain rfl := Option.some.inj (left.unique right).2
      cases data.symm.trans other
      rw [ih rest]

-- The body reads each property through ordinary [[Get]], always with
-- the original receiver. The inspect trace records those body reads,
-- distinct from the descriptor checks performed during enumeration.
def foldKeys (h : Hooks) (fuel : Nat) (x : Ref) (op : Int → Int → Int)
    (a : Int) : List Key → Action Val
  | [] => ret (.big a)
  | k :: ks => do
    emit (.inspect x k)
    let .prim (.big v) ← ordinaryGet h fuel x k (.ref x) | unsupported
    foldKeys h fuel x op (op a v) ks

def outcome (s : Heap) (x : Ref) (keys : List Key) (value : Int) : Finish Val :=
  ⟨s, .ok (.big value), keys.map (.inspect x)⟩

theorem Values.fold {vs : List Int} (readings : Values s x n keys vs) (h : Hooks)
    (enough : n ≤ fuel) (op : Int → Int → Int) (a : Int) :
    foldKeys h fuel x op a keys s = some (outcome s x keys (vs.foldl op a)) := by
  induction readings generalizing a with
  | nil => rfl
  | @cons k m desc v w ks vs bound hit prop _ ih =>
    have read : ordinaryGet h fuel x k (.ref x) s = some ⟨s, .ok (.big v), []⟩ := by
      have eq := hit.get (hooks := h) (self := .ref x) (fuel - m)
      rw [Nat.add_sub_of_le (Nat.le_trans bound enough)] at eq
      rw [eq]
      simp [readDescriptor, prop]
      rfl
    rw [foldKeys, List.foldl_cons]
    apply bind_ok (v := ()) (t := s) (xs := [.inspect x k]) (ys := ks.map (.inspect x)) rfl
    apply bind_ok (ys := ks.map (.inspect x)) read
    exact ih _

end ECMA.Objects.ForIn
