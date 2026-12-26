import NamespaceProjectGraph

namespace ECMA.Namespaces.Project
open Source

/- Give each CommonJS wrapper a distinct lexical scope. The internal
   name contains a period, so no parsed identifier can forge it. Only
   the root of the final assignment is visible from outside this scope.
   An imported path starts at the assigned object, even if that object
   is itself a nested member or a single callable. -/
def Chunk.key (m : Chunk) : Ident := m.name ++ letters ".ts"
def Chunk.address (m : Chunk) := m.key :: m.image.path

def rewritePath (chunks : List Chunk) (m : Chunk) : List Ident → List Ident
  | [] => []
  | x :: tail =>
    match m.request x with
    | none => x :: tail
    | some r =>
      match findModule chunks r.file with
      | none => []
      | some d => d.address ++ tail

mutual
  def rewriteExpr (chunks : List Chunk) (m : Chunk) : Expr → Expr
    | .literal n => .literal n
    | .variable x => .variable x
    | .binary op a b => .binary op (rewriteExpr chunks m a) (rewriteExpr chunks m b)
    | .call path args => .call (rewritePath chunks m path) (rewriteArgs chunks m args)

  def rewriteArgs (chunks : List Chunk) (m : Chunk) : Arguments → Arguments
    | .nil => .nil
    | .cons x xs => .cons (rewriteExpr chunks m x) (rewriteArgs chunks m xs)
end

def relocate (chunks : List Chunk) (m : Chunk) (e : Entry) : Entry :=
  {e with scope := e.scope ++ [m.key]
          exported := e.exported || (e.scope.isEmpty && m.image.path.head? == some e.name)
          fn := e.fn.map fun f => {f with body := rewriteExpr chunks m f.body}}

def frame (chunks : List Chunk) (m : Chunk) :=
  marker m.key :: m.image.table.map (relocate chunks m)

def combined (chunks : List Chunk) : Table := chunks.flatMap (frame chunks)

mutual
  def calls : Expr → List (List Ident)
    | .literal _ | .variable _ => []
    | .binary _ a b => calls a ++ calls b
    | .call path args => path :: argumentCalls args

  def argumentCalls : Arguments → List (List Ident)
    | .nil => []
    | .cons a rest => calls a ++ argumentCalls rest
end

-- Resolve a call using only the declaring module's local environment
-- and the actual export of its dependency. Check that executable lookup
-- in the combined program reaches the identical relocated declaration.
def destination (chunks : List Chunk) (m : Chunk) (scope : Scope) (params : List Ident)
    (path : List Ident) : Option (Chunk × Entry) := do
  let x :: tail := path | none
  _root_.guard (!params.contains x)
  match m.request x with
  | none => return (m,← target m.image.table scope params path)
  | some r =>
    let d ← findModule chunks r.file
    let root ← d.image.assigned
    return (d,← Assignment.select d.image.table root tail)

def agrees (chunks : List Chunk) (t : Table) (m : Chunk) (scope : Scope) (params path : List Ident) :
    Bool :=
  match destination chunks m scope params path with
  | none => false
  | some (d,e) => e.implementation && decide
    (target t (scope ++ [m.key]) params (rewritePath chunks m path) = some (relocate chunks d e))

def callSites (chunks : List Chunk) (t : Table) (m : Chunk) (e : Entry) : Bool :=
  match e.fn with
  | none => true
  | some f => (calls f.body).all (agrees chunks t m e.scope f.params)

def linked (chunks : List Chunk) (t : Table) (m : Chunk) : Bool :=
  m.image.table.all (callSites chunks t m) &&
    m.image.assigned.any fun root =>
      decide (target t [] [] m.address = some (relocate chunks m root))

def assemble (chunks : List Chunk) : Option Assignment.Image := do
  let entry ← chunks.getLast?
  _root_.guard (decide (Ordered chunks entry))
  let image : Assignment.Image := ⟨combined chunks,entry.address⟩
  _root_.guard (image.valid && chunks.all (linked chunks image.table))
  return image

variable {chunks : List Chunk} {t : Table} {m d : Chunk} {e : Entry} {f : Function}
  {image : Assignment.Image} {params path : List Ident} {scope : Scope}

theorem assemble_iff : assemble chunks = some image ↔
    ∃ entry, Ordered chunks entry ∧ image = ⟨combined chunks,entry.address⟩ ∧
      image.valid = true ∧ ∀ m ∈ chunks, linked chunks image.table m = true := by
  constructor
  · intro ok
    obtain ⟨entry,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,order,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,checked,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    simp [_root_.guard,failure] at order
    simp [_root_.guard,failure,List.all_eq_true] at checked
    exact ⟨entry,order,rfl,checked⟩
  · rintro ⟨entry,order,rfl,valid,all⟩
    have every := List.all_eq_true.mpr all
    simp [assemble,order.1,order,valid,every,_root_.guard]

theorem relocate_implementation (chunks : List Chunk) (m : Chunk) (e : Entry) :
    (relocate chunks m e).implementation = e.implementation := by
  cases fn : e.fn <;> simp [Entry.implementation,relocate,fn]

theorem implementations (chunks : List Chunk) :
    (combined chunks).filter Entry.implementation =
      chunks.flatMap fun m => (m.image.table.filter Entry.implementation).map (relocate chunks m) := by
  have each (m : Chunk) :
      (frame chunks m).filter Entry.implementation =
        (m.image.table.filter Entry.implementation).map (relocate chunks m) := by
    have skip : (marker m.key).implementation = false := rfl
    simp only [frame,List.filter_cons,skip,Bool.false_eq_true,ite_false]
    generalize m.image.table = rows
    induction rows with
    | nil => rfl
    | cons e rest ih =>
      cases h : e.implementation <;> simp [relocate_implementation,h,ih]
  unfold combined
  suffices ∀ xs : List Chunk, (xs.flatMap (frame chunks)).filter Entry.implementation =
      xs.flatMap fun m => (m.image.table.filter Entry.implementation).map (relocate chunks m) from this chunks
  intro xs
  induction xs with
  | nil => rfl
  | cons a rest ih => rw [List.flatMap_cons,List.filter_append,each,ih,List.flatMap_cons]

theorem agrees_iff :
    agrees chunks t m scope params path = true ↔
      ∃ owner e, destination chunks m scope params path = some (owner,e) ∧ e.implementation = true ∧
        target t (scope ++ [m.key]) params (rewritePath chunks m path) =
          some (relocate chunks owner e) := by
  cases h : destination chunks m scope params path with
  | none => simp [agrees,h]
  | some v =>
    cases v
    simp [agrees,h,and_assoc]

theorem linked_calls (ok : linked chunks t m = true)
    (mem : e ∈ m.image.table) (body : e.fn = some f) (site : path ∈ calls f.body) :
    agrees chunks t m e.scope f.params path = true := by
  have all := List.all_eq_true.mp ((Bool.and_eq_true ..).mp ok).1 _ mem
  rw [callSites,body] at all
  exact List.all_eq_true.mp all _ site

theorem linked_assignment (ok : linked chunks t m = true) :
    ∃ root, m.image.assigned = some root ∧ target t [] [] m.address = some (relocate chunks m root) := by
  have exported := ((Bool.and_eq_true ..).mp ok).2
  cases found : m.image.assigned <;> simp [found] at exported ⊢
  exact exported


theorem imported_call {entry : Chunk} {r : Request} {tail : List Ident}
    (order : Ordered chunks entry) (hm : m ∈ chunks) (valid : m.valid = true)
    (ok : linked chunks t m = true) (mem : e ∈ m.image.table) (body : e.fn = some f)
    (hr : r ∈ m.imports) (site : r.binding :: tail ∈ calls f.body) :
    ∃ d ∈ chunks, d.name = r.file ∧ rank chunks d < rank chunks m ∧
      ∃ root result, d.image.assigned = some root ∧
        Assignment.Published d.image.table root tail result ∧ result.implementation = true ∧
        rewritePath chunks m (r.binding :: tail) = d.address ++ tail ∧
        target t (e.scope ++ [m.key]) f.params (d.address ++ tail) = some (relocate chunks d result) := by
  have aliasFound := Chunk.request_mem valid hr
  obtain ⟨dep,inside,found,key,earlier,_⟩ := order.request hm hr
  have rewrite : rewritePath chunks m (r.binding :: tail) = dep.address ++ tail := by
    simp [rewritePath,aliasFound,found]
  obtain ⟨owner,result,dest,impl,reached⟩ := agrees_iff.mp (linked_calls ok mem body site)
  simp [destination,aliasFound,found,bind,Option.bind_eq_some_iff,_root_.guard,failure] at dest
  obtain ⟨_,root,assigned,selected,rfl⟩ := dest
  rw [rewrite] at reached
  exact ⟨_,inside,key,earlier,root,result,assigned,Assignment.select_iff.mp selected,impl,rewrite,reached⟩

theorem local_call {x : Ident} {tail : List Ident}
    (ok : linked chunks t m = true) (mem : e ∈ m.image.table) (body : e.fn = some f)
    (localName : m.request x = none) (site : x :: tail ∈ calls f.body) :
    ∃ result, target m.image.table e.scope f.params (x :: tail) = some result ∧
      result.implementation = true ∧
      target t (e.scope ++ [m.key]) f.params (x :: tail) = some (relocate chunks m result) := by
  obtain ⟨owner,result,dest,impl,reached⟩ := agrees_iff.mp (linked_calls ok mem body site)
  simp [destination,localName,bind,Option.bind_eq_some_iff,_root_.guard,failure] at dest
  obtain ⟨_,selected,rfl⟩ := dest
  exact ⟨result,selected,impl,by simpa [rewritePath,localName] using reached⟩

end ECMA.Namespaces.Project
