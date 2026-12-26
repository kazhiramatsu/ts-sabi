import SourceTemplate

namespace Source

def rawStrings (text : List Nat) : Option (List (List Nat)) :=
  (programLex text).map (List.filterMap (fun t =>
    match t with | .quoted raw => some raw | _ => none))

def strings (text : List Nat) : Option (List (List UInt16)) :=
  (rawStrings text).bind (List.mapM decode)

theorem strings_iff {text : List Nat} {values : List (List UInt16)}
    (h : strings text = some values) (i : Nat) (v : List UInt16) :
    values[i]? = some v ↔
      ∃ raw, (rawStrings text).bind (·[i]?) = some raw ∧ decode raw = some v := by
  obtain ⟨rs, hr, hv⟩ := Option.bind_eq_some_iff.mp h
  rw [hr]
  exact mapM_at decode hv i v

@[simp] def literal {text : List Nat} {values : List (List UInt16)}
    (_ : strings text = some values) (i : Nat) (v : List UInt16)
    (_ : values[i]? = some v) : List UInt16 := v

theorem literal_source {text : List Nat} {values : List (List UInt16)}
    (checked : strings text = some values) (i : Nat) (v : List UInt16)
    (occurs : values[i]? = some v) :
    ∃ raw, (rawStrings text).bind (·[i]?) = some raw ∧
      decode raw = some (literal checked i v occurs) :=
  (strings_iff checked i v).mp occurs

end Source
