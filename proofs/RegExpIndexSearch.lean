import RegExpIndexOffset
import RegExpIndexAhead

namespace ECMA.RegExp.Index
open JSText

/- The first successful starting position wins. Within it, take the
   first successful end in backtracking order. Sticky mode tries only
   the specified starting position, even if global is set too. -/
def positions (m : Bool) (a : Context) : Codes → List Pos
  | [] => [⟨a,[]⟩]
  | u :: xs => ⟨a,u :: xs⟩ :: positions m (mark m u) xs

def schedule (m sticky : Bool) (s : Pos) : List Pos :=
  if sticky then [s] else positions m s.start s.tail

structure Found where
  first : Pos
  last : Pos
  deriving DecidableEq, Repr

def Ordered.attempt (p : Ordered) (m : Bool) (full : Codes) (s : Pos) : Option Found :=
  (p.ends m full s).head?.map (Found.mk s)

def Ordered.scan (p : Ordered) (m sticky : Bool) (full : Codes) (s : Pos) : Option Found :=
  (schedule m sticky s).findSome? (p.attempt m full)

theorem positions_iff (m : Bool) (a : Context) (xs : Codes) (t : Pos) :
    t ∈ positions m a xs ↔
      ∃ head, xs = head ++ t.tail ∧ t.start = cursor m a head := by
  induction xs generalizing a with
  | nil =>
      constructor
      · intro h
        obtain rfl := List.mem_singleton.mp h
        exact ⟨[], rfl, rfl⟩
      · rintro ⟨head, eq, h⟩
        cases head with
        | nil =>
            have same : t = ⟨a, []⟩ := Pos.ext h eq.symm
            exact List.mem_singleton.mpr same
        | cons => contradiction
  | cons u xs ih =>
      rw [positions, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨head,rfl,h⟩)
        · exact ⟨[], rfl, rfl⟩
        · exact ⟨u :: head, rfl, h⟩
      · rintro ⟨head, eq, h⟩
        cases head with
        | nil => exact .inl (Pos.ext h eq.symm)
        | cons v head =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj eq
            exact .inr ⟨head, rfl, h⟩

theorem valid_scheduled {m sticky : Bool} {full : Codes} {s t : Pos}
    (ok : s.Valid m full) (mem : t ∈ schedule m sticky s) : t.Valid m full := by
  unfold schedule at mem
  split at mem
  · exact List.mem_singleton.mp mem ▸ ok
  · exact ok.advance ((positions_iff ..).mp mem)

theorem valid_located {m : Bool} {full : Codes} {s : Pos} {i : Nat}
    (h : locate m i outside full = some s) : s.Valid m full := by
  obtain ⟨head,eq,ctx,_⟩ := located _ _ _ _ _ h
  exact ⟨head,eq,ctx⟩

theorem Ordered.attempt_none (p : Ordered) (m : Bool) (full : Codes) (s : Pos) (ok : s.Valid m full) :
    p.attempt m full s = none ↔ ∀ t, ¬Path m full p.erase s t := by
  rw [attempt, Option.map_eq_none_iff, List.head?_eq_none_iff]
  simp only [← Ordered.ends_iff _ _ _ _ _ ok]
  exact List.eq_nil_iff_forall_not_mem

theorem Ordered.scan_none (p : Ordered) (m sticky : Bool) (full : Codes) (s : Pos) (ok : s.Valid m full) :
    p.scan m sticky full s = none ↔
      ∀ t ∈ schedule m sticky s, ∀ r, ¬Path m full p.erase t r := by
  rw [scan, List.findSome?_eq_none_iff]
  exact forall_congr' fun _ => forall_congr' fun mem => p.attempt_none _ _ _ (valid_scheduled ok mem)

theorem Ordered.priority (p : Ordered) (m sticky : Bool) (full : Codes) (s : Pos) (hit : Found) (ok : s.Valid m full) :
    p.scan m sticky full s = some hit ↔
      ∃ before after, schedule m sticky s = before ++ hit.first :: after ∧
        (∀ t ∈ before, ∀ r, ¬ Path m full p.erase t r) ∧
        (p.ends m full hit.first).head? = some hit.last := by
  have valid (before after : List Pos) (eq : schedule m sticky s = before ++ hit.first :: after)
      (t : Pos) (mem : t ∈ before) : t.Valid m full :=
    valid_scheduled ok (by rw [eq]; exact List.mem_append_left _ mem)
  rw [scan, List.findSome?_eq_some_iff]
  constructor
  · rintro ⟨before, a, after, sched, h, skipped⟩
    obtain ⟨last, first, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨before, after, sched, fun t mem => (p.attempt_none _ _ _ (valid before after sched t mem)).mp (skipped t mem), first⟩
  · rintro ⟨before, after, sched, skipped, first⟩
    exact ⟨before, hit.first, after, sched, Option.map_eq_some_iff.mpr ⟨_, first, rfl⟩,
      fun t mem => (p.attempt_none _ _ _ (valid before after sched t mem)).mpr (skipped t mem)⟩

theorem Ordered.scan_sound {p : Ordered} {m sticky : Bool} {full : Codes} {s : Pos} {hit : Found}
    (h : p.scan m sticky full s = some hit) (ok : s.Valid m full) :
    hit.first ∈ schedule m sticky s ∧ Path m full p.erase hit.first hit.last := by
  obtain ⟨before, after, sched, _, first⟩ := (p.priority _ _ _ _ _ ok).mp h
  have mem : hit.first ∈ schedule m sticky s := by rw [sched]; simp
  refine ⟨mem,(p.ends_iff _ _ _ _ (valid_scheduled ok mem)).mp ?_⟩
  exact List.mem_of_mem_head? first

theorem Ordered.scan_iff (p : Ordered) (m sticky : Bool) (full : Codes) (s : Pos) (ok : s.Valid m full) :
    (p.scan m sticky full s).isSome = true ↔
      ∃ t ∈ schedule m sticky s, ∃ r, Path m full p.erase t r := by
  constructor
  · intro h
    obtain ⟨hit, found⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_, (scan_sound found ok).1, _, (scan_sound found ok).2⟩
  · rintro ⟨t, mem, r, run⟩
    cases h : p.scan m sticky full s with
    | some => rfl
    | none => exact False.elim ((p.scan_none _ _ _ _ ok).mp h t mem r run)

theorem Ordered.scan_hit (p : Ordered) (m : Bool) (xs : Codes) :
    (p.scan m false xs ⟨outside,xs⟩).isSome = true ↔ p.erase.Hit m xs := by
  rw [scan_iff p m false xs ⟨outside,xs⟩ ⟨[],rfl,rfl⟩]
  constructor
  · rintro ⟨t, mem, r, run⟩
    obtain ⟨head, eq, ctx⟩ := (positions_iff ..).mp mem
    exact ⟨head, t.tail, r.start, r.tail, eq, ctx ▸ run⟩
  · rintro ⟨head, tail, b, rest, eq, run⟩
    exact ⟨⟨cursor m outside head,tail⟩, (positions_iff ..).mpr ⟨head,eq,rfl⟩,
      ⟨b,rest⟩, run⟩

end ECMA.RegExp.Index
