import RegExpBefore

namespace ECMA.RegExp
open JSText

/- Boolean subset construction on partial derivatives. A state remembers the
   special start-of-input position, then feeds characters in the selected input mode. -/
structure Core where
  start : Context
  tracker : Engine
  multiline : Bool
  deriving DecidableEq, Repr

def Pattern.core (p : Pattern) (m : Bool) : Core := ⟨outside, .regular (.basic [p.search]), m⟩

def Core.residuals (s : Core) : List Pattern :=
  match s.tracker with
  | .regular (.basic ps) => ps
  | _ => []

def Core.step (s : Core) (u : Nat) : Core :=
  let z := mark s.multiline u
  ⟨z, s.tracker.step s.start z u, s.multiline⟩

def Core.accept (s : Core) : Bool := s.tracker.accept s.start

theorem Core.step_residuals (s : Core) (u : Nat) :
    (s.step u).residuals = advance s.residuals s.start (mark s.multiline u) u := by
  cases s with
  | mk a tracker m =>
      cases tracker with
      | regular t => cases t <;> rfl
      | before =>
          simp only [step,Engine.step]
          split <;> rfl

def Core.walk (s : Core) (xs : Codes) : Core := xs.foldl step s

def Pattern.testCodes (p : Pattern) (multi : Bool) (xs : Codes) : Bool := ((p.core multi).walk xs).accept

theorem Core.walk_iff (s : Core) (xs : Codes) :
    (s.walk xs).accept = true ↔ s.tracker.Holds s.multiline s.start xs s.start xs := by
  induction xs generalizing s with
  | nil => exact s.tracker.empty_iff _ _
  | cons u xs ih =>
      rw [show s.walk (u :: xs) = (s.step u).walk xs from rfl, ih]
      exact s.tracker.step_iff ..

theorem Pattern.testCodes_iff (p : Pattern) (multi : Bool) (xs : Codes) :
    p.testCodes multi xs = true ↔ Hit multi p xs := by
  rw [hit_iff, testCodes, Core.walk_iff]
  simp [core,Engine.Holds,Tracker.Holds]

/- All partial derivatives are drawn from a finite support. Each branch
   below contributes at most one residual per occurrence of an atom. -/
def Pattern.support : Pattern → List Pattern
  | .atom _ => [.eps]
  | .alt p q => p.support ++ q.support
  | .seq p q => (p.support.map fun e => .seq e q) ++ q.support
  | .star p => p.support.map fun e => .seq e (.star p)
  | _ => []

theorem Pattern.derive_mem (p : Pattern) (a z : Context) (u : Nat) :
    p.derive a z u ⊆ p.support := by
  induction p with
  | eps | begin | finish | wordBoundary => simp [derive]
  | atom cls =>
      rw [derive, support]
      split <;> simp
  | alt p q ih jh =>
      intro e mem
      rw [derive, List.mem_append] at mem
      rw [support, List.mem_append]
      exact mem.imp (fun h => ih h) (fun h => jh h)
  | seq p q ih jh =>
      intro e mem
      rw [derive, List.mem_append] at mem
      rw [support, List.mem_append]
      rcases mem with m | m
      · obtain ⟨e, h, rfl⟩ := List.mem_map.mp m
        exact .inl (List.mem_map.mpr ⟨e, ih h, rfl⟩)
      · split at m
        · exact .inr (jh m)
        · contradiction
  | star p ih =>
      intro e mem
      rw [derive] at mem
      obtain ⟨e, h, rfl⟩ := List.mem_map.mp mem
      rw [support]
      exact List.mem_map.mpr ⟨e, ih h, rfl⟩

theorem Pattern.support_closed (p : Pattern) :
    ∀ q ∈ p.support, q.support ⊆ p.support := by
  induction p with
  | eps | begin | finish | wordBoundary | atom => simp [support]
  | alt p q ih jh =>
      rw [support]
      intro e mem r hr
      rcases List.mem_append.mp mem with m | m
      · exact List.mem_append_left _ (ih e m hr)
      · exact List.mem_append_right _ (jh e m hr)
  | seq p q ih jh =>
      rw [support]
      intro e mem r hr
      rcases List.mem_append.mp mem with m | m
      · obtain ⟨x, h, rfl⟩ := List.mem_map.mp m
        rw [support, List.mem_append] at hr
        rcases hr with hr | hr
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
          exact List.mem_append_left _ (List.mem_map.mpr ⟨y, ih x h hy, rfl⟩)
        · exact List.mem_append_right _ hr
      · exact List.mem_append_right _ (jh e m hr)
  | star p ih =>
      rw [support]
      intro e mem r hr
      obtain ⟨x, h, rfl⟩ := List.mem_map.mp mem
      rw [support, List.mem_append] at hr
      rcases hr with hr | hr
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
        exact List.mem_map.mpr ⟨y, ih x h hy, rfl⟩
      · rwa [support] at hr

theorem Pattern.finite_residuals (p : Pattern) (multi : Bool) (xs : Codes) :
    ((p.core multi).walk xs).residuals ⊆ p.search :: p.search.support := by
  have invariant (s : Core) (sub : s.residuals ⊆ p.search :: p.search.support) :
      (s.walk xs).residuals ⊆ p.search :: p.search.support := by
    induction xs generalizing s with
    | nil => exact sub
    | cons u xs ih =>
        apply ih (s.step u)
        intro e h
        rw [Core.step_residuals, advance] at h
        obtain ⟨q, m, n⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp h)
        have residual := q.derive_mem s.start (mark s.multiline u) u n
        apply List.mem_cons_of_mem
        rcases List.mem_cons.mp (sub m) with rfl | r
        · exact residual
        · exact p.search.support_closed q r residual
  exact invariant (p.core multi) (by simp [core,Core.residuals])

end ECMA.RegExp
