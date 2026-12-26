import ScalarLabels

/- SourceTemplate has already preserved the order of holes, including
   empty fragments. In a type, each hole contributes the complete finite
   set of its permitted strings, with no correlation between holes. -/
namespace Source.Scalar.TemplateKeys
abbrev Text := List UInt16

structure Span where
  choices : Labels
  suffix : Text

def matchesText (start : Text) : List Span → Text → Prop
  | [], result => result = start
  | s :: rest, result => ∃ word ∈ s.choices.values,
      matchesText (start ++ word ++ s.suffix) rest result

def extend (starts : List Text) (span : Span) :=
  starts.flatMap fun start => span.choices.values.map fun word => start ++ word ++ span.suffix

theorem extend_mem (starts : List Text) (span : Span) (result : Text) :
    result ∈ extend starts span ↔ ∃ start ∈ starts, ∃ word ∈ span.choices.values,
      start ++ word ++ span.suffix = result := by
  simp only [extend,List.mem_flatMap,List.mem_map]

-- Refuse excessive products before expansion. No accepted domain ever
-- drops an alternative, even if several alternatives coincide.
def collect (starts : List Text) : List Span → Option Labels
  | [] => Labels.canonical starts
  | s :: rest => if starts.length * s.choices.values.length ≤ 128 then
      collect (extend starts s) rest else none

theorem collect_iff {starts : List Text} {spans : List Span} {d : Labels}
    (ok : collect starts spans = some d) (result : Text) :
    result ∈ d.values ↔ ∃ start ∈ starts, matchesText start spans result := by
  induction spans generalizing starts with
  | nil =>
    rw [collect] at ok
    simpa [matchesText] using Labels.canonical_mem ok result
  | cons s rest ih =>
    rw [collect] at ok
    split at ok
    · rw [ih ok]
      constructor
      · rintro ⟨part,mem,matchRest⟩
        obtain ⟨start,a,word,b,rfl⟩ := (extend_mem starts s part).mp mem
        exact ⟨start,a,word,b,matchRest⟩
      · rintro ⟨start,a,word,b,matchRest⟩
        exact ⟨_,(extend_mem starts s _).mpr ⟨start,a,word,b,rfl⟩,matchRest⟩
    · contradiction

theorem exact_domain {start : Text} {spans : List Span} {d : Labels}
    (ok : collect [start] spans = some d) (result : Text) :
    result ∈ d.values ↔ matchesText start spans result := by
  simpa using collect_iff ok result

def parts (read : List Item → Option Labels) : List Item → Option (List Span)
  | [] => some []
  | .punct 46 :: .word name ::
      .group 40 [.group 40 hole, .punct 44, .quoted raw] :: rest => do
    guard (name == letters "concat")
    let choices ← read hole
    let suffix ← decode raw
    return ⟨choices,suffix⟩ :: (← parts read rest)
  | _ => none

def read (resolve : List Item → Option Labels) (head : List Nat) (ts : List Item) :
    Option Labels := do
  let start ← decode head
  collect [start] (← parts resolve ts)

end Source.Scalar.TemplateKeys
