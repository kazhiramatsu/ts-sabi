import RegExpIndexOffset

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

def Plan.attempt (p : Plan) (m : Bool) (s : Pos) : Option Found :=
  (p.ends m s).head?.map (Found.mk s)

def Plan.scan (p : Plan) (m sticky : Bool) (s : Pos) : Option Found :=
  (schedule m sticky s).findSome? (p.attempt m)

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

theorem Plan.attempt_none (p : Plan) (m : Bool) (s : Pos) :
    p.attempt m s = none ↔ ∀ t, ¬Matches m p.erase s t := by
  rw [attempt, Option.map_eq_none_iff, List.head?_eq_none_iff]
  simp only [← Plan.ends_iff]
  exact List.eq_nil_iff_forall_not_mem

theorem Plan.scan_none (p : Plan) (m sticky : Bool) (s : Pos) :
    p.scan m sticky s = none ↔
      ∀ t ∈ schedule m sticky s, ∀ r, ¬ Matches m p.erase t r := by
  simp only [scan, List.findSome?_eq_none_iff, attempt_none]

theorem Plan.priority (p : Plan) (m sticky : Bool) (s : Pos) (hit : Found) :
    p.scan m sticky s = some hit ↔
      ∃ before after, schedule m sticky s = before ++ hit.first :: after ∧
        (∀ t ∈ before, ∀ r, ¬ Matches m p.erase t r) ∧
        (p.ends m hit.first).head? = some hit.last := by
  rw [scan, List.findSome?_eq_some_iff]
  constructor
  · rintro ⟨before, a, after, sched, h, skipped⟩
    obtain ⟨last, first, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨before, after, sched, fun t mem => (p.attempt_none ..).mp (skipped t mem), first⟩
  · rintro ⟨before, after, sched, skipped, first⟩
    exact ⟨before, hit.first, after, sched, Option.map_eq_some_iff.mpr ⟨_, first, rfl⟩,
      fun t mem => (p.attempt_none ..).mpr (skipped t mem)⟩

theorem Plan.scan_sound {p : Plan} {m sticky : Bool} {s : Pos} {hit : Found}
    (h : p.scan m sticky s = some hit) :
    hit.first ∈ schedule m sticky s ∧ Matches m p.erase hit.first hit.last := by
  obtain ⟨before, after, sched, _, first⟩ := (p.priority ..).mp h
  refine ⟨by rw [sched]; simp, (p.ends_iff ..).mp ?_⟩
  exact List.mem_of_mem_head? first

theorem Plan.scan_iff (p : Plan) (m sticky : Bool) (s : Pos) :
    (p.scan m sticky s).isSome = true ↔
      ∃ t ∈ schedule m sticky s, ∃ r, Matches m p.erase t r := by
  constructor
  · intro h
    obtain ⟨hit, found⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_, (scan_sound found).1, _, (scan_sound found).2⟩
  · rintro ⟨t, mem, r, run⟩
    cases h : p.scan m sticky s with
    | some => rfl
    | none => exact False.elim ((p.scan_none ..).mp h t mem r run)

theorem Plan.scan_hit (p : Plan) (m : Bool) (xs : Codes) :
    (p.scan m false ⟨outside,xs⟩).isSome = true ↔ Hit m p.erase xs := by
  rw [scan_iff]
  constructor
  · rintro ⟨t, mem, r, run⟩
    obtain ⟨head, eq, ctx⟩ := (positions_iff ..).mp mem
    exact ⟨head, t.tail, r.start, r.tail, eq, ctx ▸ run⟩
  · rintro ⟨head, tail, b, rest, eq, run⟩
    exact ⟨⟨cursor m outside head,tail⟩, (positions_iff ..).mpr ⟨head,eq,rfl⟩,
      ⟨b,rest⟩, run⟩

end ECMA.RegExp.Index
