import NamespaceProjectLink

namespace ECMA.Namespaces.Export
open Source

/- Acyclic, statically loaded ES modules. A namespace export supplies
   an entry on the module namespace object. It creates no lexical binding
   in the exporting file. Named imports carry their external name and
   local alias separately. Source and output must retain each request. -/
abbrev Sources := Project.Sources

structure Binding where
  name : Ident
  file : Ident
  imported : Option Ident
  forwarded : Bool
  deriving DecidableEq, Repr

def Binding.request (b : Binding) : Project.Request := ⟨b.name,b.file⟩

def specifier : List Item → Option (Ident × Ident)
  | [.word x] => do
    _root_.guard (Reader.spaceName x)
    return (x,x)
  | [.word ext,.word kw,.word x] => do
    _root_.guard (kw == letters "as" && Reader.spaceName ext && Reader.spaceName x)
    return (ext,x)
  | _ => none

def specifiers (items : List Item) : Option (List (Ident × Ident)) := do
  let split := items.splitOnP (Item.atCode 44)
  let parts := if split.getLast?.any List.isEmpty then split.dropLast else split
  _root_.guard (!parts.isEmpty)
  parts.mapM specifier

def prelude : List Item → Option (List Binding × List Item)
  | .word kw :: .punct 42 :: .word rename :: .word x :: .word fromWord ::
      .quoted raw :: .punct 59 :: rest => do
    _root_.guard ((kw == letters "import" || kw == letters "export") && rename == letters "as" &&
      Reader.spaceName x && fromWord == letters "from")
    let file ← Source.Project.readPath raw
    let (xs,items) ← prelude rest
    return (⟨x,file,none,kw == letters "export"⟩ :: xs,items)
  | .word kw :: .group 123 names :: .word fromWord :: .quoted raw :: .punct 59 :: rest => do
    _root_.guard (kw == letters "import" && fromWord == letters "from")
    let file ← Source.Project.readPath raw
    let fields ← specifiers names
    let (xs,items) ← prelude rest
    return (fields.map (fun p => ⟨p.2,file,some p.1,false⟩) ++ xs,items)
  | items => some ([],items)

theorem prelude_origin {items body : List Item} {bindings : List Binding}
    (ok : prelude items = some (bindings,body)) (b : Binding) (mem : b ∈ bindings) :
    Source.Project.stem b.file = true ∧ Item.quoted (Source.Project.path b.file) ∈ items ∧
      (b.forwarded = true → b.imported = none) := by
  induction items using prelude.induct generalizing bindings with
  | case1 kw rename x fromWord raw rest ih =>
    rw [prelude] at ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨file,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨more,decls⟩,tail,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    rcases List.mem_cons.mp mem with rfl | more
    · obtain ⟨rfl,valid⟩ := (Source.Project.readPath_iff _ _).mp parsed
      exact ⟨valid,by simp,fun _ => rfl⟩
    obtain ⟨valid,quoted,kind⟩ := ih tail more
    exact ⟨valid,by simp [quoted],kind⟩
  | case2 kw names fromWord raw rest ih =>
    rw [prelude] at ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨file,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨fields,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨more,decls⟩,tail,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    rcases List.mem_append.mp mem with here | more
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp here
      obtain ⟨rfl,valid⟩ := (Source.Project.readPath_iff _ _).mp parsed
      exact ⟨valid,by simp,by simp⟩
    obtain ⟨valid,quoted,kind⟩ := ih tail more
    exact ⟨valid,by simp [quoted],kind⟩
  | case3 =>
    rw [prelude] at ok
    · cases ok; cases mem
    all_goals assumption

structure Module where
  name : Ident
  bindings : List Binding
  table : Table
  deriving DecidableEq, Repr

def Module.key (m : Module) : Ident := m.name ++ letters ".ts"

-- Project.Ordered reads just the file identity and dependency list.
-- No CommonJS export assignment is synthesized or executed.
def Module.graphNode (m : Module) : Project.Chunk :=
  ⟨m.name,m.bindings.map Binding.request,⟨[],[]⟩⟩

def imports (bs : List Binding) : List Project.Request :=
  (bs.filter fun b => !b.forwarded).map Binding.request

def Module.localExports (m : Module) :=
  (m.table.filter fun e => e.scope.isEmpty && e.exported).map Entry.name

def Module.exports (m : Module) :=
  (m.bindings.filter Binding.forwarded).map Binding.name ++ m.localExports

def Module.valid (m : Module) : Bool :=
  let t := m.table
  let locals := imports m.bindings
  Source.Project.stem m.name && !m.exports.isEmpty && decide m.exports.Nodup &&
    decide (locals.map Project.Request.binding).Nodup && t.all (Project.disjoint locals) &&
    decide (t.map Entry.key).Nodup && decide (t.map Entry.qualified).Nodup &&
    t.all (noShadow t) && t.all (hasPartner t)

def decode (typed : Bool) (s : Ident × List Nat) : Option Module := do
  let (bindings,items) ← prelude (← Reader.tokens s.2)
  let raw ← Project.block typed (s.2.length+1) items
  let t ← Project.linkLocal typed (imports bindings) raw
  let m : Module := ⟨s.1,bindings,t⟩
  _root_.guard m.valid
  return m

def readTS (ts : Sources) := ts.mapM (decode true)
def readJS (js : Sources) := js.mapM (decode false)

theorem decode_origin {typed : Bool} {s : Ident × List Nat} {m : Module}
    (ok : decode typed s = some m) :
    m.name = s.1 ∧ m.valid = true ∧
      ∃ items decls raw, Reader.tokens s.2 = some items ∧
        prelude items = some (m.bindings,decls) ∧
        Project.block typed (s.2.length + 1) decls = some raw ∧
        signatures m.table = signatures raw := by
  obtain ⟨items,read,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨bindings,decls⟩,split,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨raw,parsed,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨t,linked,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,valid,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  simp [_root_.guard,failure] at valid
  exact ⟨rfl,valid,items,decls,raw,read,split,parsed,Project.local_signatures linked⟩

theorem decode_list {typed : Bool} {inputs : Sources} {modules : List Module}
    (ok : inputs.mapM (decode typed) = some modules) :
    modules.map Module.name = inputs.map Prod.fst ∧
      ∀ m ∈ modules, ∃ s ∈ inputs, decode typed s = some m := by
  induction inputs generalizing modules with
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

end ECMA.Namespaces.Export

namespace ECMA.Namespaces.Export
open Source

/- A namespace can be imported as a whole or reached through a named
   namespace re-export. Every star-as edge consumes one path component.
   The terminal member must be an own export of its declaring module;
   deeper names are checked against the namespace or class object. -/
def Module.forward (m : Module) (name : Ident) :=
  m.bindings.find? fun b => b.forwarded && b.name == name

def Module.localImport (m : Module) (name : Ident) :=
  m.bindings.find? fun b => !b.forwarded && b.name == name

def findModule (modules : List Module) (name : Ident) :=
  modules.find? fun m => m.name == name

structure Reference where
  owner : Module
  route : List Ident
  value : Option Entry
  deriving DecidableEq, Repr

def own (m : Module) (x : Ident) (tail : List Ident) : Option Reference := do
  let root ← lookup m.table [] x
  _root_.guard root.exported
  let result ← Assignment.select m.table root tail
  return ⟨m,x :: tail,some result⟩

def select (modules : List Module) (m : Module) : List Ident → Option Reference
  | [] => some ⟨m,[],none⟩
  | x :: tail =>
    match m.forward x with
    | none => own m x tail
    | some b => (findModule modules b.file).bind fun d => select modules d tail

def Own (m : Module) (x : Ident) (tail : List Ident) (ref : Reference) : Prop :=
  ∃ root result, lookup m.table [] x = some root ∧ root.exported = true ∧
    Assignment.Published m.table root tail result ∧ ref = ⟨m,x :: tail,some result⟩

def Route (modules : List Module) (m : Module) : List Ident → Reference → Prop
  | [],ref => ref = ⟨m,[],none⟩
  | x :: tail,ref =>
    (m.forward x = none ∧ Own m x tail ref) ∨
      ∃ b d, m.forward x = some b ∧ findModule modules b.file = some d ∧ Route modules d tail ref

def available (modules : List Module) (b : Binding) : Bool :=
  (findModule modules b.file).any fun d => (select modules d b.imported.toList).isSome

def nodes (modules : List Module) := modules.map Module.graphNode

def Ordered (modules : List Module) (entry : Module) : Prop :=
  modules.getLast? = some entry ∧ Project.Ordered (nodes modules) entry.graphNode

instance (modules : List Module) (entry : Module) : Decidable (Ordered modules entry) := by
  unfold Ordered
  infer_instance

def rank (modules : List Module) (m : Module) := Project.rank (nodes modules) m.graphNode

variable {modules : List Module} {m entry d : Module} {b : Binding} {x : Ident}
  {ref : Reference} {path tail : List Ident}

theorem own_iff : own m x tail = some ref ↔ Own m x tail ref := by
  constructor
  · intro h
    obtain ⟨root,found,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,visible,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e,chosen,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [_root_.guard,failure] at visible
    exact ⟨root,e,found,visible,Assignment.select_iff.mp chosen,rfl⟩
  · rintro ⟨root,e,found,visible,chosen,rfl⟩
    simp [own,found,visible,Assignment.select_iff.mpr chosen,_root_.guard]

theorem select_iff : select modules m path = some ref ↔ Route modules m path ref := by
  induction path generalizing m with
  | nil => simp [select,Route,eq_comm]
  | cons x tail ih =>
    cases found : m.forward x with
    | none => simp [select,Route,found,own_iff]
    | some b => simp [select,Route,found,Option.bind_eq_some_iff,ih]

theorem forward_is_export (found : m.forward x = some b) :
    b ∈ m.bindings ∧ b.forwarded = true ∧ b.name = x := by
  have yes := List.find?_some (p := fun r : Binding => r.forwarded && r.name == x) found
  exact ⟨List.mem_of_find?_eq_some found,by simpa using yes⟩

theorem import_is_local (found : m.localImport x = some b) :
    b ∈ m.bindings ∧ b.forwarded = false ∧ b.name = x := by
  have yes := List.find?_some (p := fun r : Binding => !r.forwarded && r.name == x) found
  exact ⟨List.mem_of_find?_eq_some found,by simpa using yes⟩

theorem forwarding_alone (noImport : ∀ r ∈ m.bindings, r.name = x → r.forwarded = true) :
    m.localImport x = none := by
  apply List.find?_eq_none.mpr
  intro r hr ok
  simp at ok
  exact Bool.false_ne_true (ok.1.symm.trans (noImport r hr ok.2))

theorem available_iff :
    available modules b = true ↔
      ∃ dep ref, findModule modules b.file = some dep ∧ Route modules dep b.imported.toList ref := by
  cases found : findModule modules b.file with
  | none => simp [available,found]
  | some dep => simp [available,found,Option.isSome_iff_exists,select_iff]

theorem Ordered.distinct (h : Ordered modules entry) : (modules.map Module.name).Nodup := by
  have ok := h.2.2.1
  rw [nodes,List.map_map] at ok
  exact ok

theorem Ordered.dependency (h : Ordered modules entry) (hm : m ∈ modules) (used : b ∈ m.bindings) :
    ∃ dep ∈ modules, dep.name = b.file ∧ findModule modules b.file = some dep ∧
      rank modules dep < rank modules m ∧ ∀ d ∈ modules, d.name = b.file → d = dep := by
  have hm' : m.graphNode ∈ nodes modules := List.mem_map_of_mem hm
  have used' : b.request ∈ m.graphNode.imports := List.mem_map_of_mem used
  obtain ⟨_,mem,_,name,earlier,_⟩ := h.2.request hm' used'
  obtain ⟨owner,listed,rfl⟩ := List.mem_map.mp mem
  change owner.name = b.file at name
  have only : ∀ d ∈ modules, d.name = b.file → d = owner :=
    fun _ hd eq => Project.unique_name h.distinct hd listed (eq.trans name.symm)
  refine ⟨owner,listed,name,?_,earlier,only⟩
  cases found : findModule modules b.file with
  | none => exact (List.find?_eq_none.mp found owner listed (beq_iff_eq.mpr name)).elim
  | some d =>
    have eq := beq_iff_eq.mp (List.find?_some (p := fun u : Module => u.name == b.file) found)
    rw [only d (List.mem_of_find?_eq_some found) eq]

theorem Route.earlier (route : Route modules m path ref) (h : Ordered modules entry)
    (hm : m ∈ modules) :
    ref.owner ∈ modules ∧ rank modules ref.owner ≤ rank modules m := by
  induction path generalizing m with
  | nil =>
    rw [Route] at route
    subst ref
    exact ⟨hm,Nat.le_refl _⟩
  | cons x tail ih =>
    rcases route with ⟨_,_,_,_,_,_,rfl⟩ | ⟨b,d,forward,found,more⟩
    · exact ⟨hm,Nat.le_refl _⟩
    obtain ⟨dep,inside,_,ok,prior,_⟩ := h.dependency hm (forward_is_export forward).1
    obtain rfl := Option.some.inj (ok.symm.trans found)
    obtain ⟨mem,le⟩ := ih more inside
    exact ⟨mem,Nat.le_trans le (Nat.le_of_lt prior)⟩

theorem Route.terminal {e : Entry} (route : Route modules m path ref) (result : ref.value = some e) :
    ∃ x tail root, ref.route = x :: tail ∧ lookup ref.owner.table [] x = some root ∧
      root.exported = true ∧ Assignment.Published ref.owner.table root tail e := by
  induction path generalizing m with
  | nil =>
    rw [Route] at route
    subst ref
    contradiction
  | cons x tail ih =>
    rcases route with ⟨_,root,selected,found,visible,published,rfl⟩ | ⟨_,_,_,_,more⟩
    · cases result
      exact ⟨x,tail,root,rfl,found,visible,published⟩
    exact ih more

end ECMA.Namespaces.Export

namespace ECMA.Namespaces.Export
open Source

/- Static calls cannot mutate a module namespace, a class, a binding or
   a prototype in this fragment. Resolve each import relative to its own
   file. A path in the executable table is admitted only after checking
   lookup against that original per-module resolution. -/
def through (modules : List Module) (b : Binding) (tail : List Ident) : Option Reference := do
  let dep ← findModule modules b.file
  select modules dep (b.imported.toList ++ tail)

def mapPath (modules : List Module) (m : Module) : List Ident → List Ident
  | [] => []
  | x :: tail =>
    match m.localImport x with
    | none => x :: tail
    | some b =>
      match through modules b tail with
      | none => []
      | some ref => ref.owner.key :: ref.route

mutual
  def mapExpr (modules : List Module) (m : Module) : Expr → Expr
    | .literal n => .literal n
    | .variable x => .variable x
    | .binary op a b => .binary op (mapExpr modules m a) (mapExpr modules m b)
    | .call path args => .call (mapPath modules m path) (mapArgs modules m args)

  def mapArgs (modules : List Module) (m : Module) : Arguments → Arguments
    | .nil => .nil
    | .cons x xs => .cons (mapExpr modules m x) (mapArgs modules m xs)
end

def relocate (modules : List Module) (m : Module) (e : Entry) : Entry :=
  {e with scope := e.scope ++ [m.key]
          fn := e.fn.map fun f => {f with body := mapExpr modules m f.body}}

-- The scope marker has a period in its name. It cannot be supplied as
-- a lexical identifier. A forwarding module introduces no new function.
def frame (modules : List Module) (m : Module) :=
  Project.marker m.key :: m.table.map (relocate modules m)

def combined (modules : List Module) : Table := modules.flatMap (frame modules)

def destination (modules : List Module) (m : Module) (scope : Scope) (params : List Ident)
    (path : List Ident) : Option (Module × Entry) := do
  let x :: tail := path | none
  _root_.guard (!params.contains x)
  match m.localImport x with
  | none => return (m,← target m.table scope params path)
  | some b =>
    let ref ← through modules b tail
    return (ref.owner,← ref.value)

def agrees (modules : List Module) (t : Table) (m : Module) (scope : Scope) (params path : List Ident) :
    Bool :=
  match destination modules m scope params path with
  | none => false
  | some (d,e) => e.implementation && decide
    (target t (scope ++ [m.key]) params (mapPath modules m path) = some (relocate modules d e))

def callSites (modules : List Module) (t : Table) (m : Module) (e : Entry) : Bool :=
  match e.fn with
  | none => true
  | some f => (Project.calls f.body).all (agrees modules t m e.scope f.params)

def linked (modules : List Module) (t : Table) (m : Module) : Bool :=
  m.bindings.all (available modules) && m.table.all (callSites modules t m)

def prepare (modules : List Module) : Option Table := do
  let entry ← modules.getLast?
  _root_.guard (decide (Ordered modules entry))
  let t := combined modules
  _root_.guard (modules.all (linked modules t))
  return t

variable {modules : List Module} {t : Table} {m entry : Module} {e : Entry} {f : Function}
  {params path : List Ident} {scope : Scope}

theorem prepare_iff : prepare modules = some t ↔
    (∃ entry, Ordered modules entry) ∧ t = combined modules ∧
      ∀ m ∈ modules, linked modules t m = true := by
  constructor
  · intro ok
    obtain ⟨entry,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,order,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,all,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    simp [_root_.guard,failure] at order all
    exact ⟨⟨entry,order⟩,rfl,all⟩
  · rintro ⟨⟨entry,order⟩,rfl,all⟩
    simp [prepare,order.1,order,List.all_eq_true.mpr all,_root_.guard]

theorem relocate_implementation (modules : List Module) (m : Module) (e : Entry) :
    (relocate modules m e).implementation = e.implementation := by
  cases fn : e.fn <;> simp [Entry.implementation,relocate,fn]

theorem implementations (modules : List Module) :
    (combined modules).filter Entry.implementation =
      modules.flatMap fun m => (m.table.filter Entry.implementation).map (relocate modules m) := by
  have each (m : Module) :
      (frame modules m).filter Entry.implementation =
        (m.table.filter Entry.implementation).map (relocate modules m) := by
    have skip : (Project.marker m.key).implementation = false := rfl
    simp only [frame,List.filter_cons,skip,Bool.false_eq_true,ite_false]
    generalize m.table = rows
    induction rows with
    | nil => rfl
    | cons e rest ih =>
      cases h : e.implementation <;> simp [relocate_implementation,h,ih]
  unfold combined
  suffices ∀ xs : List Module, (xs.flatMap (frame modules)).filter Entry.implementation =
      xs.flatMap fun m => (m.table.filter Entry.implementation).map (relocate modules m) from this modules
  intro xs
  induction xs with
  | nil => rfl
  | cons a rest ih => rw [List.flatMap_cons,List.filter_append,each,ih,List.flatMap_cons]

theorem agrees_iff :
    agrees modules t m scope params path = true ↔
      ∃ owner e, destination modules m scope params path = some (owner,e) ∧ e.implementation = true ∧
        target t (scope ++ [m.key]) params (mapPath modules m path) =
          some (relocate modules owner e) := by
  cases h : destination modules m scope params path with
  | none => simp [agrees,h]
  | some v =>
    cases v
    simp [agrees,h,and_assoc]

theorem linked_calls (ok : linked modules t m = true)
    (mem : e ∈ m.table) (body : e.fn = some f) (site : path ∈ Project.calls f.body) :
    agrees modules t m e.scope f.params path = true := by
  have all := List.all_eq_true.mp ((Bool.and_eq_true ..).mp ok).2 _ mem
  rw [callSites,body] at all
  exact List.all_eq_true.mp all _ site

theorem imported_call {x : Ident} {b : Binding} {tail : List Ident}
    (order : Ordered modules entry) (hm : m ∈ modules) (ok : linked modules t m = true)
    (mem : e ∈ m.table) (body : e.fn = some f) (requested : m.localImport x = some b)
    (site : x :: tail ∈ Project.calls f.body) :
    ∃ dep ∈ modules, dep.name = b.file ∧ ∃ ref result,
      Route modules dep (b.imported.toList ++ tail) ref ∧ ref.value = some result ∧
      ref.owner ∈ modules ∧ rank modules ref.owner < rank modules m ∧ result.implementation = true ∧
      mapPath modules m (x :: tail) = ref.owner.key :: ref.route ∧
      target t (e.scope ++ [m.key]) f.params (ref.owner.key :: ref.route) =
        some (relocate modules ref.owner result) := by
  obtain ⟨dep,inside,key,found,prior,_⟩ := order.dependency hm (import_is_local requested).1
  obtain ⟨owner,result,dest,impl,reached⟩ := agrees_iff.mp (linked_calls ok mem body site)
  simp [destination,requested,through,found,bind,Option.bind_eq_some_iff,_root_.guard,failure] at dest
  obtain ⟨_,ref,selected,value,rfl⟩ := dest
  have rewrite : mapPath modules m (x :: tail) = ref.owner.key :: ref.route := by
    simp [mapPath,requested,through,found,selected]
  rw [rewrite] at reached
  have route := select_iff.mp selected
  obtain ⟨memberOf,le⟩ := route.earlier order inside
  exact ⟨dep,inside,key,ref,result,route,value,memberOf,Nat.lt_of_le_of_lt le prior,impl,rewrite,reached⟩

theorem local_call {x : Ident} {tail : List Ident}
    (ok : linked modules t m = true) (mem : e ∈ m.table) (body : e.fn = some f)
    (localName : m.localImport x = none) (site : x :: tail ∈ Project.calls f.body) :
    ∃ result, target m.table e.scope f.params (x :: tail) = some result ∧
      result.implementation = true ∧
      target t (e.scope ++ [m.key]) f.params (x :: tail) = some (relocate modules m result) := by
  obtain ⟨_,result,dest,impl,reached⟩ := agrees_iff.mp (linked_calls ok mem body site)
  simp [destination,localName,bind,Option.bind_eq_some_iff,_root_.guard,failure] at dest
  obtain ⟨_,selected,rfl⟩ := dest
  exact ⟨result,selected,impl,by simpa [mapPath,localName] using reached⟩

end ECMA.Namespaces.Export
