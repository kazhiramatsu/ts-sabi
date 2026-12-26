import ObjectOrdinary

/- Key ordering divides ordinary property names into array indices,
   other strings and symbols. The numeric sort preserves membership,
   including when different keys compare equal under an ordering. -/
namespace ECMA.Objects

theorem orderKeys_perm (ks : List Key) : (orderKeys ks).Perm ks := by
  simp only [orderKeys]
  refine (((List.mergeSort_perm _ _).map Prod.snd).append_right _ |>.append_right _).trans ?_
  induction ks with
  | nil => exact .refl _
  | cons k ks ih =>
    cases k with
    | sym x =>
      simp only [List.filterMap_cons, Key.arrayIndex, Option.map_none, List.filter_cons,
        Bool.false_eq_true, ↓reduceIte]
      exact List.perm_middle.trans (.cons _ ih)
    | str s =>
      cases h : (Key.str s).arrayIndex with
      | none =>
        simp only [List.filterMap_cons, h, Option.map_none, List.filter_cons, Option.isNone_none,
          Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append] at *
        exact List.perm_middle.trans (.cons _ ih)
      | some i =>
        simp only [List.filterMap_cons, h, Option.map_some, List.filter_cons, Option.isNone_some,
          Bool.false_eq_true, ↓reduceIte, List.map_cons, List.cons_append]
        exact .cons _ ih

private theorem unique_keys (ks : List Key) : ks.eraseDups.Nodup := by
  cases ks with
  | nil => exact List.nodup_nil
  | cons k ks =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, unique_keys _⟩
termination_by ks.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem Obj.nodup_keys (o : Obj) : o.ownKeys.Nodup :=
  (orderKeys_perm _).symm.nodup (unique_keys _)

theorem Obj.has_key (o : Obj) (k : Key) : k ∈ o.ownKeys ↔ (o.own k).isSome := by
  rw [Obj.ownKeys, (orderKeys_perm _).mem_iff, List.mem_eraseDups, List.mem_map,
    Obj.own, List.lookup_isSome_iff]
  simp only [beq_iff_eq]
  exact ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩, fun ⟨a, ha, e⟩ => ⟨a, ha, e.symm⟩⟩

end ECMA.Objects
