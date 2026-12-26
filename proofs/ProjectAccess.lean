import SourceProgram

/- A namespace object may only serve as the base of a direct call. The
   scalar interpreter has no receiver expressions. Erasing that base is
   admissible only if every token of the new body has the checkable origin
   below, the same property name is never bound or used independently,
   and the import graph resolves it to its unique exporting module. -/
namespace Source.Project.Access

abbrev Id := List Nat

structure View where
  tokens : List Token
  used : List Id
  ordinary : List Id
  deriving DecidableEq

def empty : View := ⟨[], [], []⟩

def View.keep (v : View) (t : Token) : View :=
  { v with tokens := t :: v.tokens, ordinary := match t with
      | .word w => w :: v.ordinary
      | _ => v.ordinary }

def View.call (v : View) (name : Id) : View :=
  { v with tokens := .word name :: .punct 40 :: v.tokens, used := name :: v.used }

def identifier (x : Id) : Bool :=
  !x.isEmpty && !numberHead x && x.all wordUnit &&
    x != letters "this" && x != letters "arguments" && x != letters "eval"

-- A preceding dot would make the 'base' a property of an unrelated value.
-- A binding, computed key, detached method or bare alias has no rule.
inductive Direct (base : Id) : Bool → List Token → View → Prop
  | nil (afterDot : Bool) : Direct base afterDot [] empty
  | keep {afterDot : Bool} {t : Token} {ts : List Token} {v : View}
    (other : t ≠ .word base) (rest : Direct base (t == .punct 46) ts v) :
    Direct base afterDot (t :: ts) (v.keep t)
  | call {name : Id} {ts : List Token} {v : View}
    (valid : identifier name = true) (distinct : name ≠ base) (rest : Direct base false ts v) :
    Direct base false (.word base :: .punct 46 :: .word name :: .punct 40 :: ts) (v.call name)

def walk (base : Id) : Bool → List Token → Option View
  | _, [] => some empty
  | afterDot, t :: ts => do
    if t == .word base then
      let .punct 46 :: .word name :: .punct 40 :: tail := ts | none
      guard (!afterDot && identifier name && name != base)
      return (← walk base false tail).call name
    else
      return (← walk base (t == .punct 46) ts).keep t

theorem Direct.read {base : Id} {afterDot : Bool} {ts : List Token} {v : View}
    (h : Direct base afterDot ts v) : walk base afterDot ts = some v := by
  induction h with
  | nil => rfl
  | keep different _ ih => rw [walk.eq_def]; simp [different,ih]
  | call valid distinct _ ih => simp [walk,guard,valid,distinct,ih]

theorem walk_sound {base : Id} {afterDot : Bool} {ts : List Token} {v : View}
    (h : walk base afterDot ts = some v) : Direct base afterDot ts v := by
  induction afterDot, ts using walk.induct base generalizing v with
  | case1 => simp [walk] at h; subst v; exact .nil _
  | case2 dot t same name tail ih =>
    rw [walk.eq_2, ite_eq_left same] at h
    obtain ⟨_,valid,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tailView,rest,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [guard] at valid
    have tEq := beq_iff_eq.mp same
    subst t
    obtain ⟨rfl,identifierOk,different⟩ := valid
    exact .call identifierOk different (ih rest)
  | case3 dot t ts same missing =>
    rw [walk.eq_3 _ _ _ _ missing, ite_eq_left same] at h
    cases h
  | case4 dot t ts other ih =>
    rw [walk.eq_def] at h
    simp only [ite_eq_right other] at h
    obtain ⟨tailView,rest,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact .keep (by simpa using other) (ih rest)

theorem walk_iff {base : Id} {afterDot : Bool} {ts : List Token} {v : View} :
    walk base afterDot ts = some v ↔ Direct base afterDot ts v :=
  ⟨walk_sound,Direct.read⟩

theorem Direct.count {base : Id} {afterDot : Bool} {ts : List Token} {v : View}
    (h : Direct base afterDot ts v) : ts.length = v.tokens.length + 2 * v.used.length := by
  induction h with
  | nil => rfl
  | keep _ _ ih => simp only [View.keep,List.length_cons]; omega
  | call _ _ _ ih => simp only [View.call,List.length_cons]; omega

theorem Direct.origin {base : Id} {afterDot : Bool} {ts : List Token} {v : View}
    (h : Direct base afterDot ts v) {name : Id} (mem : name ∈ v.used) :
    ∃ before after, ts = before ++ .word base :: .punct 46 :: .word name :: .punct 40 :: after := by
  induction h with
  | nil => cases mem
  | @keep _ t _ _ _ _ ih =>
    obtain ⟨before,after,rfl⟩ := ih mem
    exact ⟨t :: before,after,rfl⟩
  | @call n ts _ _ _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | inside
    · exact ⟨[],ts,rfl⟩
    obtain ⟨before,after,rfl⟩ := ih inside
    exact ⟨.word base :: .punct 46 :: .word n :: .punct 40 :: before,after,rfl⟩

-- This character transformation is only a candidate. Quoted text, changes
-- in token boundaries and every other token must pass the relation above.
def erase (base text : List Nat) : List Nat :=
  let rev := base.reverse
  (text.foldl (fun acc c => if c == 46 && rev.isPrefixOf acc
      then acc.drop base.length else c :: acc) []).reverse

def collect (base text : List Nat) : Option (List Id) := do
  let original ← programLex text
  let v ← walk base false original
  guard (identifier base && !v.used.isEmpty && v.used.all fun name => !v.ordinary.contains name)
  guard (programLex (erase base text) == some v.tokens)
  return v.used.eraseDups

def Checked (base text : List Nat) (names : List Id) : Prop :=
  ∃ ts v, programLex text = some ts ∧ Direct base false ts v ∧
    identifier base = true ∧ v.used ≠ [] ∧ (∀ n ∈ v.used, n ∉ v.ordinary) ∧
    programLex (erase base text) = some v.tokens ∧ names = v.used.eraseDups

theorem collect_iff {base text : List Nat} {names : List Id} :
    collect base text = some names ↔ Checked base text names := by
  simp [collect,Checked,bind,Option.bind_eq_some_iff,walk_iff,guard]
  grind

theorem Checked.nonempty {base text : List Nat} {names : List Id}
    (h : Checked base text names) : names ≠ [] := by
  obtain ⟨_,v,_,_,_,ne,_,_,rfl⟩ := h
  intro eq
  apply ne
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro n mem
  have found := List.mem_eraseDups.mpr mem
  rw [eq] at found
  cases found

theorem Checked.used {base text : List Nat} {names : List Id} (h : Checked base text names)
    {name : Id} (mem : name ∈ names) :
    ∃ before after, programLex text =
      some (before ++ .word base :: .punct 46 :: .word name :: .punct 40 :: after) := by
  obtain ⟨_,v,lexed,direct,_,_,_,_,rfl⟩ := h
  obtain ⟨before,after,rfl⟩ := direct.origin (by simpa using mem : name ∈ v.used)
  exact ⟨before,after,lexed⟩

end Source.Project.Access
