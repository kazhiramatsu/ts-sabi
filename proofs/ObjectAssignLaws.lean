import ObjectLaws

/- Object.assign observes live descriptors after taking a snapshot. No
   assumption of disjointness, purity or frame preservation is imposed
   on the getter and setter callbacks in these theorems. -/
namespace ECMA.Objects
variable {s t u w : Heap} {src dst : Ref} {key : Key} {fuel : Nat} {value : Val}
  {h : Hooks} {m : Methods} {d : Descriptor} {err : Abrupt} {keys : List Key}
  {xs ys zs : List Event} {r : Except Abrupt Unit}

theorem copy_ignored (h : Hooks) (n : Nat) (dst : Ref)
    (absent : (s src).own key = none ∨ ∃ desc, (s src).own key = some desc ∧ desc.enumerable = false) :
    copyKey (ordinary h n) dst src key s = some ⟨s, .ok (), [.inspect src key]⟩ := by
  rcases absent with absent | ⟨desc, found, hidden⟩
  · apply bind_ok (v := ()) (xs := [.inspect src key]) (ys := []) (t := s) rfl
    exact bind_ok (v := none) (xs := []) (ys := []) (t := s)
      (by simp [ordinary, absent, ret]) rfl
  · apply bind_ok (v := ()) (xs := [.inspect src key]) (ys := []) (t := s) rfl
    apply bind_ok (v := some desc) (xs := []) (ys := []) (t := s)
      (by simp [ordinary, found, ret])
    simp [hidden, ret]

theorem copy_after_get
    (found : (s src).own key = some d) (visible : d.enumerable = true)
    (got : ordinaryGet h fuel src key (.ref src) s = some ⟨t, .ok value, xs⟩)
    (sent : requireSet (ordinarySet h fuel dst key value (.ref dst)) t = some ⟨u, r, ys⟩) :
    copyKey (ordinary h fuel) dst src key s =
      some ⟨u, r, .inspect src key :: (xs ++ ys)⟩ := by
  apply bind_ok (v := ()) (xs := [.inspect src key]) (ys := xs ++ ys) (t := s) rfl
  apply bind_ok (v := some d) (xs := []) (ys := xs ++ ys) (t := s)
    (by simp [ordinary, found, ret])
  simp only [visible, ↓reduceIte]
  exact bind_ok got sent

theorem copy_get_error (dst : Ref)
    (found : (s src).own key = some d) (visible : d.enumerable = true)
    (got : ordinaryGet h fuel src key (.ref src) s = some ⟨t, .error err, xs⟩) :
    copyKey (ordinary h fuel) dst src key s =
      some ⟨t, .error err, .inspect src key :: xs⟩ := by
  apply bind_ok (v := ()) (xs := [.inspect src key]) (ys := xs) (t := s) rfl
  apply bind_ok (v := some d) (xs := []) (ys := xs) (t := s)
    (by simp [ordinary, found, ret])
  simp only [visible, ↓reduceIte]
  exact bind_error got _

theorem assign_snapshot (copied : copyKeys (ordinary h fuel) dst src (s src).ownKeys s =
    some ⟨t, r, xs⟩) :
    assignOne (ordinary h fuel) dst (.ref src) s =
      some ⟨t, r, .keys src (s src).ownKeys :: xs⟩ := by
  rw [assignOne]
  apply bind_ok (v := (s src).ownKeys) (xs := []) (ys := .keys src (s src).ownKeys :: xs)
    (t := s) rfl
  exact bind_ok (v := ()) (xs := [.keys src (s src).ownKeys]) (ys := xs) (t := s) rfl copied

theorem assign_error_after {earlier later : List Key}
    (order : (s src).ownKeys = earlier ++ key :: later)
    (first : copyKeys (ordinary h fuel) dst src earlier s = some ⟨t, .ok (), xs⟩)
    (bad : copyKey (ordinary h fuel) dst src key t = some ⟨u, .error err, ys⟩)
    (sources : List Val) :
    objectAssign (ordinary h fuel) dst (.ref src :: sources) s =
      some ⟨u, .error err, .keys src (s src).ownKeys :: (xs ++ ys)⟩ := by
  apply no_rollback
  apply assign_snapshot
  rw [order]
  exact abort_at earlier later first bad

-- In particular the setter may be inherited, may throw *after* changing
-- arbitrary state and sees the target as its receiver. Keys to its right
-- and later sources are not inspected. The getter may change which setter
-- is selected, so resolution is a premise about u, not s or t.
theorem assign_setter_error {earlier later : List Key} {f : Ref} {read : Option Ref}
    {targetDesc : Descriptor} {n : Nat}
    (order : (s src).ownKeys = earlier ++ key :: later)
    (first : copyKeys (ordinary h (n + fuel)) dst src earlier s = some ⟨t, .ok (), xs⟩)
    (found : (t src).own key = some d) (visible : d.enumerable = true)
    (got : ordinaryGet h (n + fuel) src key (.ref src) t = some ⟨u, .ok value, ys⟩)
    (resolves : Resolves u key dst n (some targetDesc))
    (setter : targetDesc.kind = .accessor read (some f))
    (threw : h f (.ref dst) [value] u = some ⟨w, .error err, zs⟩)
    (sources : List Val) :
    objectAssign (ordinary h (n + fuel)) dst (.ref src :: sources) s =
      some ⟨w, .error err, .keys src (s src).ownKeys ::
        (xs ++ .inspect src key :: (ys ++ .call f (.ref dst) [value] :: zs))⟩ := by
  apply assign_error_after order first _ sources
  apply copy_after_get found visible got
  exact bind_error (resolves.setter_error setter threw fuel) _

end ECMA.Objects
