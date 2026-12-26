import NamespaceAssignment
import ProjectModule

namespace ECMA.Namespaces.Project
open Source

/- Dependency-first sibling modules. Each source is paired with its stem,
   without a directory or extension. The last module is the entry. Both
   passes read the complete file, including each require literal. No
   import is recovered from another pass or supplied by the caller. -/
abbrev Sources := List (Ident × List Nat)

structure Request where
  binding : Ident
  file : Ident
  deriving DecidableEq, Repr

structure Chunk where
  name : Ident
  imports : List Request
  image : Assignment.Image
  deriving DecidableEq, Repr

def header (typed : Bool) (text : List Nat) : Option (List Item) := do
  let items ← Reader.tokens text
  if typed then return items
  let .quoted directive :: .punct 59 :: rest := items | none
  _root_.guard (directive == letters "use strict")
  return rest

def prelude (typed : Bool) : List Item → Option (List Request × List Item)
  | .word kw :: .word x :: .punct 61 :: .word fn :: .group 40 [.quoted raw] ::
      .punct 59 :: tail => do
    _root_.guard (kw == letters (if typed then "import" else "const") &&
      fn == letters "require" && Reader.spaceName x &&
      x != letters "__filename" && x != letters "__dirname")
    let file ← Source.Project.readPath raw
    let (imports,items) ← prelude typed tail
    return (⟨x,file⟩ :: imports,items)
  | items => some ([],items)

theorem prelude_origin {typed : Bool} {items decls : List Item} {imports : List Request}
    (ok : prelude typed items = some (imports,decls)) (r : Request) (mem : r ∈ imports) :
    Source.Project.stem r.file = true ∧
      Item.group 40 [.quoted (Source.Project.path r.file)] ∈ items := by
  induction items using prelude.induct generalizing imports with
  | case1 kw x fn raw tail ih =>
    rw [prelude] at ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨file,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨earlier,body⟩,done,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    rcases List.mem_cons.mp mem with rfl | old
    · obtain ⟨rfl,valid⟩ := (Source.Project.readPath_iff _ _).mp parsed
      exact ⟨valid,by simp⟩
    · obtain ⟨valid,quoted⟩ := ih done old
      exact ⟨valid,by simp [quoted]⟩
  | case2 =>
    rw [prelude] at ok
    · cases ok; cases mem
    · assumption

def marker (x : Ident) : Entry := ⟨[],x,false,none,false,[]⟩

-- The imported bindings participate in lexical resolution only. They
-- never become extra function declarations or local postconditions.
def linkLocal (typed : Bool) (imports : List Request) (raw : Table) : Option Table := do
  let decls := annotate 1 [] raw
  let t ← merged decls
  let aliases := imports.map fun r => marker r.binding
  t.mapM (linkEntry typed (decls ++ aliases) (t ++ aliases))

theorem local_signatures {typed : Bool} {imports : List Request} {raw ready : Table}
    (ok : linkLocal typed imports raw = some ready) : signatures ready = signatures raw := by
  obtain ⟨_,merged,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [linkEntries_signatures ok,merged_signatures merged,annotation_signatures]

def disjoint (imports : List Request) (e : Entry) : Bool :=
  imports.all fun r => e.name != r.binding &&
    !(e.fn.any fun f => (f.params ++ f.result.toList).contains r.binding)

def Chunk.valid (m : Chunk) : Bool :=
  Source.Project.stem m.name && decide (m.imports.map Request.binding).Nodup &&
    m.image.table.all (disjoint m.imports) && m.image.valid && m.image.assigned.isSome

def block (typed : Bool) (n : Nat) (items : List Item) :=
  if typed then Reader.tsBlock n n [] items else Reader.jsBlock n n [] [] items

def decode (typed : Bool) (s : Ident × List Nat) : Option Chunk := do
  let items ← header typed s.2
  let (imports,rest) ← prelude typed items
  let (path,decls) ← Assignment.splitAssignment typed rest
  let raw ← block typed (s.2.length + 1) decls
  let t ← linkLocal typed imports raw
  let m : Chunk := ⟨s.1,imports,⟨t,path⟩⟩
  _root_.guard m.valid
  return m

def readTS (ts : Sources) := ts.mapM (decode true)
def readJS (js : Sources) := js.mapM (decode false)

theorem decode_origin {typed : Bool} {s : Ident × List Nat} {m : Chunk}
    (ok : decode typed s = some m) :
    m.name = s.1 ∧ m.valid = true ∧
      ∃ items rest decls raw, header typed s.2 = some items ∧
        prelude typed items = some (m.imports,rest) ∧
        Assignment.splitAssignment typed rest = some (m.image.path,decls) ∧
        block typed (s.2.length + 1) decls = some raw ∧
        signatures m.image.table = signatures raw := by
  obtain ⟨items,head,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨imports,rest⟩,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨path,decls⟩,last,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨raw,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,linked,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,valid,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  simp [_root_.guard,failure] at valid
  exact ⟨rfl,valid,items,rest,decls,raw,head,parsed,last,read,local_signatures linked⟩

theorem decode_list {typed : Bool} {inputs : Sources} {chunks : List Chunk}
    (ok : inputs.mapM (decode typed) = some chunks) :
    chunks.map Chunk.name = inputs.map Prod.fst ∧
      ∀ m ∈ chunks, ∃ s ∈ inputs, decode typed s = some m := by
  induction inputs generalizing chunks with
  | nil =>
    simp at ok
    simp [ok]
  | cons s rest ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨m,read,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨more,done,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    obtain ⟨names,origin⟩ := ih done
    refine ⟨by simp [names,(decode_origin read).1],?_⟩
    intro k mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨s,List.mem_cons_self,read⟩
    obtain ⟨input,listed,decoded⟩ := origin _ old
    exact ⟨input,List.mem_cons_of_mem _ listed,decoded⟩

end ECMA.Namespaces.Project
