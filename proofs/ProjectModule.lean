import ProjectAccess

/- A verified module keeps the complete Unicode source. The offset is a
   proposed cut after the last import, measured in Unicode scalar values.
   Check the lexer on both pieces and their concatenation before reusing
   the ordinary source interpreter on the remaining declarations. -/
namespace Source.Project

structure Import where
  file : List Nat
  names : List (List Nat)
  deriving DecidableEq

structure Module where
  name : List Nat
  text : List Nat
  offset : Nat
  deriving DecidableEq

-- Each source has one unambiguous sibling path "./name.js". Paths in
-- quotes are inspected before escape decoding. Slashes, dots, escapes and
-- non-ASCII units are forbidden in the stem.
private def stemChar (c : Nat) : Bool :=
  decimalDigit c || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 95

def stem : List Nat → Bool
  | [] => false
  | c :: cs => stemChar c && cs.all (fun x => stemChar x || x == 45)

def path (name : List Nat) : List Nat := 46 :: 47 :: (name ++ [46, 106, 115])

def readPath (raw : List Nat) : Option (List Nat) := do
  let name := (raw.drop 2).take (raw.length - 5)
  guard (stem name && raw == path name)
  some name

theorem readPath_iff (raw name : List Nat) :
    readPath raw = some name ↔ raw = path name ∧ stem name = true := by
  constructor
  · intro h
    simp only [readPath, guard, Bool.and_eq_true, beq_iff_eq] at h
    split at h
    · rename_i h'
      cases h
      exact ⟨h'.2, h'.1⟩
    · cases h
  · rintro ⟨rfl, valid⟩
    have shape : ((path name).drop 2).take ((path name).length - 5) = name := by
      simp [path, Nat.add_assoc]
    rw [readPath, shape]
    simp [valid, guard]

open LocalExports

-- Parse named imports separately. Namespace clauses have their own
-- rules for resolving references at call sites.
def parseImports : List Item → Option (List Import)
  | [] => some []
  | .word kw :: .group 123 ids :: .word origin :: .quoted raw :: .punct 59 :: tail => do
    guard (kw == letters "import" && origin == letters "from")
    let names ← nameList ids
    guard (names.all fun n => !n.isEmpty && !numberHead n && n.all wordUnit)
    let file ← readPath raw
    some (⟨file, names⟩ :: (← parseImports tail))
  | _ => none

-- Every parsed request names a sibling file and a nonempty set of
-- identifiers. In particular its exact quoted path occurs in the prelude.
theorem parseImports_origin {items : List Item} {xs : List Import}
    (parsed : parseImports items = some xs) (i : Import) (member : i ∈ xs) :
    stem i.file = true ∧ i.names ≠ [] ∧ Item.quoted (path i.file) ∈ items := by
  induction items using parseImports.induct generalizing xs with
  | case1 => rw [parseImports] at parsed; cases parsed; cases member
  | case2 kw ids origin raw tail ih =>
    rw [parseImports] at parsed
    obtain ⟨_, _, parsed⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨ns, hn, parsed⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨_, _, parsed⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨file, hf, parsed⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨rest, hr, parsed⟩ := Option.bind_eq_some_iff.mp parsed
    cases parsed
    rcases List.mem_cons.mp member with rfl | mem
    · obtain ⟨rfl, valid⟩ := (readPath_iff _ _).mp hf
      exact ⟨valid, nameList_ne hn, by simp⟩
    · obtain ⟨valid, ids, quoted⟩ := ih hr mem
      exact ⟨valid, ids, by simp [quoted]⟩
  | case3 t notEmpty notImport =>
    rw [parseImports] at parsed
    · cases parsed
    · exact notEmpty
    · exact notImport

-- The qualified form admits one namespace imported from a sibling.
def namespaceBinding : List Item → Option (Access.Id × Access.Id)
  | [.word start, .punct 42, .word aliasWord, .word base, .word origin, .quoted raw, .punct 59] => do
    guard (start == letters "import" && aliasWord == letters "as" && origin == letters "from")
    return (base, ← readPath raw)
  | _ => none

theorem namespace_origin {items : List Item} {base file : Access.Id}
    (parsed : namespaceBinding items = some (base,file)) :
    stem file = true ∧ Item.quoted (path file) ∈ items := by
  unfold namespaceBinding at parsed
  split at parsed
  · obtain ⟨_,_,parsed⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨decoded,hf,final⟩ := Option.bind_eq_some_iff.mp parsed
    change some (_,decoded) = some (base,file) at final
    cases final
    obtain ⟨rfl,valid⟩ := (readPath_iff _ _).mp hf
    exact ⟨valid,by simp⟩
  · cases parsed

def requests (text : List Nat) (items : List Item) : Option (List Import) :=
  match namespaceBinding items with
  | some (base,file) => do return [⟨file, ← Access.collect base text⟩]
  | none => parseImports items

theorem requests_origin {items : List Item} {text : List Nat} {xs : List Import}
    (parsed : requests text items = some xs) (i : Import) (member : i ∈ xs) :
    stem i.file = true ∧ i.names ≠ [] ∧ Item.quoted (path i.file) ∈ items := by
  unfold requests at parsed
  split at parsed
  · rename_i base file bound
    obtain ⟨names,ok,parsed⟩ := Option.bind_eq_some_iff.mp parsed
    cases parsed
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨valid,quoted⟩ := namespace_origin bound
    exact ⟨valid,(Access.collect_iff.mp ok).nonempty,quoted⟩
  · exact parseImports_origin parsed i member

namespace Module

def rawBody (m : Module) : List Nat := m.text.drop m.offset

def preamble (m : Module) : Option (List Item) := do
  let initial ← lex (m.text.take m.offset)
  group [] [] initial

def body (m : Module) : List Nat :=
  match m.preamble.bind namespaceBinding with
  | none => m.rawBody
  | some (base,_) => Access.erase base m.rawBody

def imports (m : Module) : Option (List Import) := do
  requests m.rawBody (← m.preamble)

def importNames (m : Module) : List (List Nat) :=
  (m.imports.getD []).flatMap Import.names

def headers (m : Module) : List Header :=
  ((entries m.body).getD []).map Entry.head

def exports (m : Module) : List (List Nat) :=
  ((entries m.body).getD []).filterMap fun e => if e.exported then some e.head.name else none

def aliasNames (m : Module) : List (List Nat) :=
  ((Scalar.aliases m.body).getD []).map Prod.fst

def declarations (m : Module) : List Coverage.Decl :=
  m.headers.zipIdx.map fun (h, i) => h.decl i

private def sameTokens (m : Module) : Bool :=
  match lex (m.text.take m.offset), programLex m.rawBody with
  | some pre, some rest => decide (programLex m.text = some (pre ++ rest))
  | _, _ => false

-- The same import check is used on the original source and on an
-- emitted JavaScript module. Only the body parser is language-specific.
def Prelude (m : Module) : Prop :=
  stem m.name ∧ m.offset ≤ m.text.length ∧
  (m.offset = 0 ∨ (m.text.take m.offset = m.text.take (m.offset - 1) ++ [59] ∧
    lex (m.text.take m.offset) = (lex (m.text.take (m.offset - 1))).map (· ++ [.punct 59]))) ∧
  sameTokens m ∧ m.imports.isSome

instance (m : Module) : Decidable m.Prelude := by unfold Prelude; infer_instance

-- Local coverage prevents a missing postcondition from being supplied by
-- an unrelated module. The type and value names are kept disjoint as
-- well, since this fragment does not support type-only imports.
def Valid (m : Module) : Prop :=
  m.Prelude ∧ (entries m.body).isSome ∧
  (m.importNames ++ m.headers.map Header.name ++ m.aliasNames).Nodup ∧
  Coverage.Covered m.declarations (tasks m.declarations)

instance (m : Module) : Decidable m.Valid := by unfold Valid; infer_instance

variable {m : Module}

theorem Prelude.imports_some (h : m.Prelude) : ∃ xs, m.imports = some xs :=
  Option.isSome_iff_exists.mp h.2.2.2.2

theorem Valid.prelude (h : m.Valid) : m.Prelude := h.1

theorem Valid.imports_some (h : m.Valid) : ∃ xs, m.imports = some xs :=
  h.prelude.imports_some

-- The same relation applies to TypeScript and the emitted module. The
-- original token stream and the normalized body are independently read.
theorem Prelude.body_origin (h : m.Prelude) :
    m.body = m.rawBody ∨
      ∃ base file names, m.preamble.bind namespaceBinding = some (base,file) ∧
        m.imports = some [⟨file,names⟩] ∧ m.body = Access.erase base m.rawBody ∧
        Access.Checked base m.rawBody names := by
  obtain ⟨xs,read⟩ := h.imports_some
  have original := read
  obtain ⟨items,hi,read⟩ := Option.bind_eq_some_iff.mp read
  cases bound : namespaceBinding items with
  | none => left; simp [body,hi,bound]
  | some pair =>
    obtain ⟨base,file⟩ := pair
    right
    rw [requests,bound] at read
    obtain ⟨names,ok,read⟩ := Option.bind_eq_some_iff.mp read
    cases read
    exact ⟨base,file,names,by simp [hi,bound],original,by simp [body,hi,bound],
      Access.collect_iff.mp ok⟩

theorem Prelude.qualified (h : m.Prelude) {base file : Access.Id}
    (binding : m.preamble.bind namespaceBinding = some (base,file)) :
    ∃ names, m.imports = some [⟨file,names⟩] ∧
      m.body = Access.erase base m.rawBody ∧ Access.Checked base m.rawBody names := by
  obtain ⟨xs,read⟩ := h.imports_some
  have original := read
  obtain ⟨items,hi,read⟩ := Option.bind_eq_some_iff.mp read
  have bound : namespaceBinding items = some (base,file) := by simpa [hi] using binding
  rw [requests,bound] at read
  obtain ⟨names,ok,read⟩ := Option.bind_eq_some_iff.mp read
  cases read
  exact ⟨names,original,by simp [body,binding],Access.collect_iff.mp ok⟩

theorem Valid.entries_some (h : m.Valid) : ∃ es, entries m.body = some es :=
  Option.isSome_iff_exists.mp h.2.1

theorem Valid.local_distinct (h : m.Valid) :
    (m.importNames ++ m.headers.map Header.name ++ m.aliasNames).Nodup :=
  h.2.2.1

theorem Valid.imports_nodup (h : m.Valid) : m.importNames.Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp h.local_distinct).1).1

theorem Valid.covered (h : m.Valid) :
    Coverage.Covered m.declarations (tasks m.declarations) :=
  h.2.2.2

theorem Valid.declarations_eq (h : m.Valid) :
    declarationsOf m.body = some m.declarations := by
  obtain ⟨es, he⟩ := h.entries_some
  simp only [declarationsOf, bindings, headers, declarations, he, Option.map_some, Option.getD_some]

theorem Prelude.tokens (h : m.Prelude) :
    ∃ pre rest, lex (m.text.take m.offset) = some pre ∧ programLex m.rawBody = some rest ∧
      programLex m.text = some (pre ++ rest) := by
  have same := h.2.2.2.1
  cases hp : lex (m.text.take m.offset) with
  | none => simp [sameTokens, hp] at same
  | some pre =>
    cases hr : programLex m.rawBody with
    | none => simp [sameTokens, hp, hr] at same
    | some rest => exact ⟨pre, rest, rfl, rfl, by simpa [sameTokens, hp, hr] using same⟩

-- A semicolon inside a line comment can be the last character of a
-- plausible prefix. It does not add a punctuation token to the lexer.
theorem Prelude.ends_at_semicolon (h : m.Prelude) (pos : m.offset ≠ 0) :
    ∃ before, m.text.take m.offset = m.text.take (m.offset - 1) ++ [59] ∧
      lex (m.text.take (m.offset - 1)) = some before ∧
      lex (m.text.take m.offset) = some (before ++ [.punct 59]) := by
  obtain ⟨chars, eq⟩ := h.2.2.1.resolve_left pos
  obtain ⟨pre, _, hc, _⟩ := h.tokens
  cases hp : lex (m.text.take (m.offset - 1)) with
  | none => simp [hc, hp] at eq
  | some before => exact ⟨before, chars, rfl, by simpa [hp] using eq⟩

theorem Valid.tokens (h : m.Valid) :
    ∃ pre rest, lex (m.text.take m.offset) = some pre ∧ programLex m.rawBody = some rest ∧
      programLex m.text = some (pre ++ rest) :=
  h.prelude.tokens

theorem Valid.ends_at_semicolon (h : m.Valid) (pos : m.offset ≠ 0) :
    ∃ before, m.text.take m.offset = m.text.take (m.offset - 1) ++ [59] ∧
      lex (m.text.take (m.offset - 1)) = some before ∧
      lex (m.text.take m.offset) = some (before ++ [.punct 59]) :=
  h.prelude.ends_at_semicolon pos

theorem exports_iff {n : List Nat} : n ∈ m.exports ↔
    ∃ e ∈ (entries m.body).getD [], e.exported = true ∧ e.head.name = n := by
  simp [exports, List.mem_filterMap]

theorem export_header {n : List Nat} (exported : n ∈ m.exports) :
    n ∈ m.headers.map Header.name := by
  obtain ⟨e, member, _, rfl⟩ := exports_iff.mp exported
  exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, member, rfl⟩, rfl⟩

theorem Valid.import_source (h : m.Valid) {i : Import} (mem : i ∈ m.imports.getD []) :
    stem i.file = true ∧ i.names ≠ [] ∧
    ∃ pre items, lex (m.text.take m.offset) = some pre ∧ group [] [] pre = some items ∧
      Item.quoted (path i.file) ∈ items := by
  obtain ⟨xs, read⟩ := h.imports_some
  rw [read] at mem
  obtain ⟨items, hi, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨pre, hp, hi⟩ := Option.bind_eq_some_iff.mp hi
  obtain ⟨valid, names, present⟩ := requests_origin read i mem
  exact ⟨valid, names, pre, items, hp, hi, present⟩

theorem Valid.local_task (h : m.Valid) {d : Coverage.Decl} (member : d ∈ m.declarations) :
    ∃ t ∈ tasks m.declarations, d.id ∈ Coverage.slots t ∧ Coverage.Linked m.declarations t ∧
      ∀ u ∈ tasks m.declarations, d.id ∈ Coverage.slots u → u = t := by
  obtain ⟨t, ht, hd⟩ := List.mem_flatMap.mp (h.covered.2.2.2.2.1 _ member)
  exact ⟨t, ht, hd, h.covered.2.2.2.2.2 _ ht,
    fun _ hu slot => Coverage.task_unique h.covered.2.2.2.1 hu ht slot hd⟩

end Module
end Source.Project
