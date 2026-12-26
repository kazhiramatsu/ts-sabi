import NamespaceProgram

namespace ECMA.Namespaces.Assignment
open Source

/- A strict CommonJS module with a single final export assignment. The
   host provides the usual fresh module object with a writable exports
   property and unmodified intrinsic prototypes. All declarations have
   finished initializing before the exported reference is used. No host
   extension, circular load or mutation by an importer is modeled. -/
structure Image where
  table : Table
  path : List Ident
  deriving DecidableEq, Repr

-- Walk backwards through the last reference, before interpreting any
-- preceding declaration. Calls and computed property keys are excluded.
def reversePath : List Item → Option (List Ident × List Item)
  | .word x :: .punct 46 :: rest => do
    _root_.guard (Reader.name x)
    let (parent,tail) ← reversePath rest
    return (parent ++ [x],tail)
  | .word x :: rest => do
    _root_.guard (Reader.name x)
    return ([x],rest)
  | _ => none

def splitAssignment (typed : Bool) (items : List Item) :
    Option (List Ident × List Item) := do
  let last ← match items.reverse with
    | .punct 59 :: rest => some rest
    | rest => if typed then some rest else none
  let (path,.punct 61 :: tail) ← reversePath last | none
  if typed then
    let .word kw :: decls := tail | none
    _root_.guard (kw == letters "export")
    return (path,decls.reverse)
  let .word property :: .punct 46 :: .word receiver :: decls := tail | none
  _root_.guard (receiver == letters "module" && property == letters "exports")
  return (path,decls.reverse)

def rawTS (text : List Nat) : Option Image := do
  let (path,items) ← splitAssignment true (← Reader.tokens text)
  let t ← Reader.tsBlock (text.length+1) (text.length+1) [] items
  return ⟨t,path⟩

def rawJS (text : List Nat) : Option Image := do
  let .quoted directive :: .punct 59 :: rest ← Reader.tokens text | none
  _root_.guard (directive == letters "use strict")
  let (path,items) ← splitAssignment false rest
  let t ← Reader.jsBlock (text.length+1) (text.length+1) [] [] items
  return ⟨t,path⟩

def linkImage (typed : Bool) (raw : Image) : Option Image := do
  return {raw with table := ← link typed raw.table}

def readTS (text : List Nat) := (rawTS text).bind (linkImage true)
def readJS (text : List Nat) := (rawJS text).bind (linkImage false)

-- A var colliding with an existing wrapper parameter need not start as
-- undefined. That would invalidate the fresh-object initializer.
def localBinding (e : Entry) : Bool :=
  !e.scope.isEmpty || (!e.exported &&
    !["module","exports","require","__filename","__dirname"].any
      (fun x => e.name == letters x))

def Image.valid (image : Image) : Bool :=
  let t := image.table
  t.any Entry.implementation && decide (t.map Entry.key).Nodup &&
    decide (t.map Entry.qualified).Nodup && t.all (noShadow t) &&
    t.all (hasPartner t) && t.all localBinding

def Image.assigned (image : Image) : Option Entry := do
  let root ← target image.table [] [] image.path
  _root_.guard (!root.specification)
  return root

structure File extends Image where
  root : Entry
  tasks : List Task
  deriving DecidableEq, Repr

def readPair (ts js : List Nat) : Option File := do
  let src ← readTS ts
  let out ← readJS js
  _root_.guard (decide (src = out) && src.valid)
  let root ← src.assigned
  let tasks ← (src.table.filter Entry.implementation).mapM (taskFor src.table)
  return ⟨src,root,tasks⟩

def Corresponds (ts js : List Nat) (f : File) : Prop :=
  readTS ts = some f.toImage ∧ readJS js = some f.toImage ∧ f.toImage.valid = true ∧
    f.toImage.assigned = some f.root ∧
    (f.table.filter Entry.implementation).mapM (taskFor f.table) = some f.tasks

variable {ts js : List Nat} {f : File}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro h
    obtain ⟨src,left,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨out,right,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,ok,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨root,chosen,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tasks,checked,h⟩ := Option.bind_eq_some_iff.mp h
    simp [_root_.guard,failure] at ok
    obtain ⟨same,valid⟩ := ok
    rw [← same] at right
    cases h
    exact ⟨left,right,valid,chosen,checked⟩
  · cases f with
    | mk image root tasks =>
      rintro ⟨left,right,valid,chosen,checked⟩
      change readTS ts = some image at left
      change readJS js = some image at right
      change image.valid = true at valid
      change image.assigned = some root at chosen
      change (image.table.filter Entry.implementation).mapM (taskFor image.table) = some tasks at checked
      simp [readPair,left,right,valid,chosen,checked,_root_.guard]

theorem Corresponds.assignment (h : Corresponds ts js f) :
    target f.table [] [] f.path = some f.root ∧ f.root.specification = false := by
  have ok := h.2.2.2.1
  simpa [Image.assigned,bind,Option.bind_eq_some_iff,_root_.guard,failure] using ok

theorem Corresponds.wrapper (h : Corresponds ts js f) (e : Entry) (mem : e ∈ f.table) :
    localBinding e = true :=
  List.all_eq_true.mp ((Bool.and_eq_true ..).mp h.2.2.1).2 e mem

theorem Corresponds.coverage (h : Corresponds ts js f) :
    f.tasks.map Task.entry = f.table.filter Entry.implementation :=
  (tasks_checked h.2.2.2.2).1

theorem Corresponds.checked (h : Corresponds ts js f) (q : Task) (mem : q ∈ f.tasks) :
    q.Valid f.table ∧ q.costOK = true ∧ q.entry ∈ f.table := by
  have ok := (tasks_checked h.2.2.2.2).2 q mem
  have entry := List.mem_map_of_mem (f := Task.entry) mem
  rw [h.coverage] at entry
  exact ⟨ok.1,ok.2,(List.mem_filter.mp entry).1⟩

end ECMA.Namespaces.Assignment
