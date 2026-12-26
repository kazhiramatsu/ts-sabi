import NamespaceExportIdentity
import NamespaceProjectDirect


namespace ECMA.Namespaces.Export.Direct
open Source

/- The original ES module interpreter retains the module in each call
   frame and resolves dependencies by following star-as references at
   call time. Reuse the arithmetic, argument stack and return transitions
   of the direct CommonJS evaluator. Only call dispatch differs. -/
abbrev State := Project.Direct.State
abbrev Context := Project.Direct.Context
abbrev Callee := Project.Direct.Callee
abbrev Pending := Project.Direct.Pending
abbrev result := Project.Direct.result

def context (m : Module) (scope : Scope) (params : List Ident) (xs : List Int) : Context :=
  ⟨m.graphNode,scope,params,xs⟩

def closure (m : Module) (scope : Scope) (fn : Function) : Callee := ⟨m.graphNode,scope,fn⟩

def dispatch (modules : List Module) (env : Context) (path : List Ident) : Option Callee := do
  let current ← findModule modules env.owner.name
  let (owner,e) ← destination modules current env.scope env.params path
  let some fn := e.fn | none
  _root_.guard fn.result.isNone
  return closure owner e.scope fn

def advance (modules : List Module) : State → Option State
  | .enter env (.call path args) stack => do
    let callee ← dispatch modules env path
    _root_.guard (callee.fn.params.length == args.length)
    match args with
    | .nil => return .enter (callee.enter []) callee.fn.body stack
    | .cons x xs => return .enter env x (.args env callee [] xs :: stack)
  | s => Project.Direct.advance [] s

def execute (modules : List Module) : Nat → State → Option Int
  | 0, s => result s
  | n+1, s =>
    match result s with
    | some v => some v
    | none => (advance modules s).bind (execute modules n)

def Evaluates (modules : List Module) (m : Module) (scope : Scope) (fn : Function)
    (xs : List Int) (v : Int) : Prop :=
  ∃ n, execute modules n (.enter (context m scope fn.params xs) fn.body []) = some v

def translated (modules : List Module) (m : Module) (fn : Function) :=
  {fn with body := mapExpr modules m fn.body}

def Bound (f : File) (m : Module) (scope : Scope) (params : List Ident)
    (sites : List (List Ident)) : Prop :=
  m ∈ f.modules ∧ ∀ path ∈ sites, agrees f.modules f.table m scope params path = true

variable {f : File} {ts js : Sources} {m d : Module} {e : Entry} {scope : Scope}
  {params path : List Ident} {xs ys : List (List Ident)}

theorem Bound.append (ok : Bound f m scope params (xs ++ ys)) :
    Bound f m scope params xs ∧ Bound f m scope params ys :=
  ⟨⟨ok.1,fun _ mem => ok.2 _ (List.mem_append_left _ mem)⟩,
   ⟨ok.1,fun _ mem => ok.2 _ (List.mem_append_right _ mem)⟩⟩

theorem Bound.cons (ok : Bound f m scope params (path :: xs)) :
    agrees f.modules f.table m scope params path = true ∧ Bound f m scope params xs :=
  ⟨ok.2 _ List.mem_cons_self,ok.1,fun _ mem => ok.2 _ (List.mem_cons_of_mem _ mem)⟩

theorem bound_body {fn : Function} (h : Corresponds ts js f) (hm : m ∈ f.modules)
    (mem : e ∈ m.table) (body : e.fn = some fn) :
    Bound f m e.scope fn.params (Project.calls fn.body) :=
  ⟨hm,fun _ => linked_calls (h.linked hm) mem body⟩

theorem loaded (h : Corresponds ts js f) (hm : m ∈ f.modules) :
    findModule f.modules m.name = some m := by
  cases found : findModule f.modules m.name with
  | none => exact (List.find?_eq_none.mp found m hm (by simp)).elim
  | some k =>
    have eq := beq_iff_eq.mp (List.find?_some (p := fun u : Module => u.name == m.name) found)
    rw [Project.unique_name h.sources.2.2 (List.mem_of_find?_eq_some found) hm eq]

theorem destination_mem (h : Corresponds ts js f) (hm : m ∈ f.modules)
    (ok : destination f.modules m scope params path = some (d,e)) :
    d ∈ f.modules ∧ e ∈ d.table := by
  cases path with
  | nil => contradiction
  | cons x tail =>
    cases which : m.localImport x with
    | none =>
      simp [destination,which,bind,Option.bind_eq_some_iff,_root_.guard,failure] at ok
      obtain ⟨_,found,rfl⟩ := ok
      exact ⟨hm,Project.Direct.target_mem found⟩
    | some b =>
      simp [destination,which,bind,Option.bind_eq_some_iff,_root_.guard,failure] at ok
      obtain ⟨_,ref,chosen,value,rfl⟩ := ok
      obtain ⟨dep,found,selected⟩ := Option.bind_eq_some_iff.mp chosen
      obtain ⟨_,order⟩ := h.order
      have route := select_iff.mp selected
      exact ⟨(route.earlier order (List.mem_of_find?_eq_some found)).1,route.member value⟩

theorem dispatch_linked (h : Corresponds ts js f) (hm : m ∈ f.modules)
    (checked : agrees f.modules f.table m scope params path = true) (values : List Int) :
    ∃ d s fn, dispatch f.modules (context m scope params values) path = some (closure d s fn) ∧
      resolve f.table (scope ++ [m.key]) params (mapPath f.modules m path) =
        some (s ++ [d.key],translated f.modules d fn) ∧ Bound f d s fn.params (Project.calls fn.body) := by
  obtain ⟨owner,target,chosen,impl,reached⟩ := agrees_iff.mp checked
  obtain ⟨listed,mem⟩ := destination_mem h hm chosen
  cases body : target.fn with
  | none => simp [Entry.implementation,body] at impl
  | some fn =>
    simp [Entry.implementation,body] at impl
    refine ⟨owner,target.scope,fn,?_,?_,bound_body h listed mem body⟩
    · simp [dispatch,context,Module.graphNode,loaded h hm,chosen,body,impl,_root_.guard]
    · simp [resolve,reached,relocate,body,translated,impl,_root_.guard]

theorem arg_count (modules : List Module) (m : Module) :
    ∀ args : Arguments, (mapArgs modules m args).length = args.length
  | .nil => rfl
  | .cons _ xs => by rw [mapArgs,Arguments.length,Arguments.length,arg_count modules m xs]

/- A pending argument remembers both the callee's module and the caller
   in which later arguments must run. Every suspended expression carries
   a witness for all nested call sites. -/
inductive Aligned (f : File) : List Pending → List (Frame Int) → Prop
  | nil : Aligned f [] []
  | left {m scope params values op rhs pending frames}
      (safe : Bound f m scope params (Project.calls rhs)) (tail : Aligned f pending frames) :
      Aligned f (.left (context m scope params values) op rhs :: pending)
        (.left ⟨scope ++ [m.key],params,values⟩ op (mapExpr f.modules m rhs) :: frames)
  | right {op x pending frames} (tail : Aligned f pending frames) :
      Aligned f (.right op x :: pending) (.right op x :: frames)
  | args {m scope params values d s} {fn : Function} {rev args pending frames}
      (callee : Bound f d s fn.params (Project.calls fn.body))
      (safe : Bound f m scope params (Project.argumentCalls args)) (tail : Aligned f pending frames) :
      Aligned f (.args (context m scope params values) (closure d s fn) rev args :: pending)
        (.args ⟨scope ++ [m.key],params,values⟩ (s ++ [d.key]) (translated f.modules d fn)
          rev (mapArgs f.modules m args) :: frames)

inductive Related (f : File) : State → Machine Int → Prop
  | enter {m scope params values expr pending frames}
      (safe : Bound f m scope params (Project.calls expr)) (stack : Aligned f pending frames) :
      Related f (.enter (context m scope params values) expr pending)
        (.enter ⟨scope ++ [m.key],params,values⟩ (mapExpr f.modules m expr) frames)
  | leave {x pending frames} (stack : Aligned f pending frames) :
      Related f (.leave x pending) (.leave x frames)

variable {s : State} {machine : Machine Int}

theorem Related.result_eq (same : Related f s machine) : result s = completed machine := by
  cases same with
  | enter => rfl
  | leave stack => cases stack <;> rfl

theorem Related.step_eq (same : Related f s machine) (h : Corresponds ts js f) :
    Option.Rel (Related f) (advance f.modules s) (step concrete f.table machine) := by
  cases same with
  | @enter m scope params values expr pending frames safe stack =>
    cases expr with
    | literal => exact .some (.leave stack)
    | «variable» x =>
      cases hit : values[params.idxOf x]? <;>
        simp only [advance,Project.Direct.advance,step,context,mapExpr,hit]
      · exact .none
      · exact .some (.leave stack)
    | binary op a b =>
      have pair := Bound.append (xs := Project.calls a) (ys := Project.calls b) safe
      exact .some (.enter pair.1 (.left pair.2 stack))
    | call path args =>
      obtain ⟨site,rest⟩ := Bound.cons (path := path) (xs := Project.argumentCalls args) safe
      obtain ⟨owner,parent,fn,found,callee,body⟩ := dispatch_linked h safe.1 site values
      rw [advance,mapExpr,step]
      simp only [found,callee,Option.bind_eq_bind,Option.bind_some,closure,translated,arg_count]
      by_cases size : fn.params.length = args.length
      · simp only [beq_iff_eq.mpr size,_root_.guard,↓reduceIte,pure,Option.bind_some]
        cases args with
        | nil => exact .some (.enter body stack)
        | cons x xs =>
          have pair := Bound.append (xs := Project.calls x) (ys := Project.argumentCalls xs) rest
          exact .some (.enter pair.1 (.args body pair.2 stack))
      · simp [size,_root_.guard,failure]
  | @leave x pending frames stack =>
    cases stack with
    | nil => exact .none
    | left safe rest => exact .some (.enter safe (.right rest))
    | right rest => exact .some (.leave rest)
    | @args m scope params values d parent fn rev args pending frames callee safe rest =>
      cases args with
      | nil => exact .some (.enter callee rest)
      | cons a tail =>
        have pair := Bound.append (xs := Project.calls a) (ys := Project.argumentCalls tail) safe
        exact .some (.enter pair.1 (.args callee pair.2 rest))

theorem execute_eq (h : Corresponds ts js f) (same : Related f s machine) (n : Nat) :
    execute f.modules n s = run concrete f.table n machine := by
  induction n generalizing s machine with
  | zero => exact same.result_eq
  | succ n ih =>
    rw [execute,run,same.result_eq]
    cases done : completed machine with
    | some v => rfl
    | none =>
      have moves := same.step_eq h
      generalize advance f.modules s = first at moves ⊢
      generalize step concrete f.table machine = second at moves ⊢
      cases moves with
      | none => rfl
      | some next => exact ih next

theorem evaluates_iff {fn : Function} {args : List Int} {v : Int}
    (h : Corresponds ts js f) (hm : m ∈ f.modules)
    (mem : e ∈ m.table) (body : e.fn = some fn) :
    Evaluates f.modules m e.scope fn args v ↔
      Returns f.table (e.scope ++ [m.key]) (translated f.modules m fn) args v := by
  let initial : State := .enter (context m e.scope fn.params args) fn.body []
  let emitted := start (e.scope ++ [m.key]) (translated f.modules m fn) args
  have same : Related f initial emitted := .enter (bound_body h hm mem body) .nil
  unfold Evaluates Returns
  apply exists_congr
  intro n
  exact iff_of_eq (congrArg (· = some v) (execute_eq h same n))

end ECMA.Namespaces.Export.Direct


namespace ECMA.Namespaces.Export.Direct
open Source

/- Each accepted call and contract has an origin in the individual
   module's table. Recover the exact source declarations from the
   compiled pair and interpret both directly on the module graph. -/
def Fulfills (modules : List Module) (m : Module) (e : Entry) : Prop :=
  ∃ body post, Contract m.table e body post ∧
    ∀ xs : List Int, xs.length = body.params.length →
      ∃ v, Evaluates modules m e.scope body xs v ∧ Evaluates modules m e.scope post xs v

def Correct (modules : List Module) : Prop :=
  ∀ m ∈ modules, ∀ e ∈ m.table, e.implementation = true → Fulfills modules m e

def Replays (modules : List Module) (m : Module) (e : Entry) (w : Witness) : Prop :=
  ∃ body post, Contract m.table e body post ∧ m.key ++ [46] ++ e.qualified = w.name ∧
    w.inputs.length = body.params.length ∧ Evaluates modules m e.scope body w.inputs w.returned ∧
    Evaluates modules m e.scope post w.inputs w.wanted ∧ w.returned ≠ w.wanted

variable {modules : List Module} {ts js : Sources} {f : File} {m : Module} {t : Table} {e : Entry}
  {body post : Function} {w : Witness}

theorem qualified (modules : List Module) (m : Module) (e : Entry) :
    (relocate modules m e).qualified = m.key ++ [46] ++ e.qualified := by
  have eq : (relocate modules m e).key = e.key ++ [m.key] := rfl
  have nonempty : e.key.reverse ≠ [] := by simp [Entry.key]
  rw [Entry.qualified,eq,List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.intercalate_cons_of_ne_nil nonempty]
  simp [Entry.qualified]

theorem original_slot {x : Ident} {scope : Scope} {d : Entry}
    (h : Corresponds ts js f) (hm : m ∈ f.modules)
    (listed : d ∈ f.table) (key : d.key = x :: (scope ++ [m.key])) :
    ∃ original, lookup m.table scope x = some original ∧ relocate f.modules m original = d := by
  obtain ⟨_,table,_⟩ := prepare_iff.mp h.initialized
  rw [table,combined] at listed
  obtain ⟨owner,mem,slot⟩ := List.mem_flatMap.mp listed
  rcases List.mem_cons.mp slot with rfl | internal
  · have len := congrArg List.length key
    simp [Project.marker,Entry.key] at len
  obtain ⟨original,here,rfl⟩ := List.mem_map.mp internal
  have sameKey : original.key ++ [owner.key] = (x :: scope) ++ [m.key] := key
  have sameName : owner.name = m.name :=
    List.append_cancel_right (List.singleton_inj.mp (List.append_inj_right' sameKey rfl))
  obtain rfl := Project.unique_name h.sources.2.2 mem hm sameName
  have localKey : original.key = x :: scope := List.append_cancel_right sameKey
  obtain ⟨name,parent⟩ := List.cons.inj localKey
  have valid := (h.origin mem).1
  simp only [Module.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have visible := Project.Direct.local_lookup valid.1.1.1.2 here
  rw [name,parent] at visible
  exact ⟨original,visible,rfl⟩

theorem source_contract (h : Corresponds ts js f) (hm : m ∈ f.modules)
    (pair : Contract f.table (relocate f.modules m e) body post) :
    ∃ b p, Contract m.table e b p ∧ translated f.modules m b = body ∧
      translated f.modules m p = post := by
  obtain ⟨d,listed,key,fn,_⟩ := pair.origin
  obtain ⟨original,visible,rfl⟩ := original_slot (scope := e.scope)
    (x := e.name ++ Effect.ensures) h hm listed key
  have actual : e.fn.map (translated f.modules m) = some body := pair.1
  have expected : original.fn.map (translated f.modules m) = some post := fn
  obtain ⟨a,readA,rfl⟩ := Option.map_eq_some_iff.mp actual
  obtain ⟨b,readB,rfl⟩ := Option.map_eq_some_iff.mp expected
  obtain ⟨_,noResult,_,_,_,hasResult,arity⟩ := pair
  exact ⟨a,b,⟨readA,noResult,original,visible,readB,hasResult,arity⟩,rfl,rfl⟩

theorem aligned (h : Corresponds ts js f) (hm : m ∈ f.modules) (mem : e ∈ m.table)
    (impl : e.implementation = true) :
    ∃ b p, Contract m.table e b p ∧
      Contract f.table (relocate f.modules m e) (translated f.modules m b) (translated f.modules m p) := by
  have listed : relocate f.modules m e ∈ f.tasks.map Task.entry := by
    rw [h.allImplementations]
    exact List.mem_flatMap.mpr ⟨m,hm,List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,impl⟩)⟩
  obtain ⟨q,task,same⟩ := List.mem_map.mp listed
  have pair := (h.checked q task).1.1
  rw [same] at pair
  obtain ⟨b,p,source,one,two⟩ := source_contract h hm pair
  exact ⟨b,p,source,by rw [one,two]; exact pair⟩

theorem interpreted (h : Corresponds ts js f) (hm : m ∈ f.modules) (mem : e ∈ m.table)
    (pair : Contract m.table e body post) :
    (∀ xs v, Evaluates f.modules m e.scope body xs v ↔
      Returns f.table (e.scope ++ [m.key]) (translated f.modules m body) xs v) ∧
    (∀ xs v, Evaluates f.modules m e.scope post xs v ↔
      Returns f.table (e.scope ++ [m.key]) (translated f.modules m post) xs v) := by
  obtain ⟨d,here,same,actual,_⟩ := pair.origin
  have scope : d.scope = e.scope := (List.cons.inj same).2
  refine ⟨fun _ _ => evaluates_iff h hm mem pair.1,?_⟩
  intro xs v
  simpa only [scope] using (evaluates_iff (args := xs) (v := v) h hm here actual)

theorem fulfills_iff (h : Corresponds ts js f) (hm : m ∈ f.modules) (mem : e ∈ m.table)
    (impl : e.implementation = true) :
    Satisfies f.table (relocate f.modules m e) ↔ Fulfills f.modules m e := by
  obtain ⟨b,p,source,combined⟩ := aligned h hm mem impl
  obtain ⟨actual,expected⟩ := interpreted h hm mem source
  constructor
  · rintro ⟨_,_,other,calls⟩
    obtain ⟨rfl,rfl⟩ := combined.unique other
    refine ⟨b,p,source,?_⟩
    intro xs arity
    obtain ⟨v,got,want⟩ := calls xs arity
    exact ⟨v,(actual xs v).mpr got,(expected xs v).mpr want⟩
  · rintro ⟨_,_,other,calls⟩
    obtain ⟨rfl,rfl⟩ := source.unique other
    refine ⟨_,_,combined,?_⟩
    intro xs arity
    obtain ⟨v,got,want⟩ := calls xs arity
    exact ⟨v,(actual xs v).mp got,(expected xs v).mp want⟩

theorem replay (h : Corresponds ts js f) (hm : m ∈ f.modules) (mem : e ∈ m.table)
    (bad : Reproduces f.table (relocate f.modules m e) w) : Replays f.modules m e w := by
  obtain ⟨_,_,pair,name,n,got,want,ne⟩ := bad
  obtain ⟨b,p,source,rfl,rfl⟩ := source_contract h hm pair
  obtain ⟨actual,expected⟩ := interpreted h hm mem source
  rw [qualified] at name
  exact ⟨b,p,source,name,n,(actual _ _).mpr got,(expected _ _).mpr want,ne⟩

theorem correct_iff (h : Corresponds ts js f) :
    f.decideAll = true ↔ Correct f.modules := by
  rw [h.full]
  exact ⟨fun valid m hm e mem impl => (fulfills_iff h hm mem impl).mp (valid m hm e mem impl),
    fun valid m hm e mem impl => (fulfills_iff h hm mem impl).mpr (valid m hm e mem impl)⟩

/- Results are indexed by the original per-module declaration order.
   Their witnesses can be replayed on unmodified local bodies. -/
def bodies (modules : List Module) : List (Module × Entry) :=
  modules.flatMap fun m => (m.table.filter Entry.implementation).map (Prod.mk m)

variable {ts js : Sources} {f : File} {i : Nat} {w : Witness} {m : Module}
  {e root : Entry} {path : List Ident} {xs : List Int} {out : Int}

theorem source_index (h : Corresponds ts js f)
    (at_i : (f.table.filter Entry.implementation)[i]? = some e) :
    ∃ c ∈ f.modules, ∃ original ∈ c.table, original.implementation = true ∧
      (bodies f.modules)[i]? = some (c,original) ∧ relocate f.modules c original = e := by
  have same : f.table.filter Entry.implementation =
      (bodies f.modules).map (fun p => relocate f.modules p.1 p.2) := by
    rw [← h.coverage,h.allImplementations,bodies,List.map_flatMap]
    simp [Function.comp_def]
  rw [same,List.getElem?_map] at at_i
  obtain ⟨⟨owner,original⟩,slot,eq⟩ := Option.map_eq_some_iff.mp at_i
  obtain ⟨c,mem,inside⟩ := List.mem_flatMap.mp (List.mem_of_getElem? slot)
  obtain ⟨d,listed,found⟩ := List.mem_map.mp inside
  cases found
  obtain ⟨here,impl⟩ := List.mem_filter.mp listed
  exact ⟨_,mem,_,here,impl,slot,eq⟩

theorem approved (good : CorrectAt ts js f i) :
    ∃ c original, (bodies f.modules)[i]? = some (c,original) ∧
      f.names[i]? = some (c.key ++ [46] ++ original.qualified) ∧ Fulfills f.modules c original := by
  obtain ⟨h,_,slot,name,correct⟩ := good
  obtain ⟨owner,mem,decl,listed,impl,position,rfl⟩ := source_index h slot
  rw [qualified] at name
  exact ⟨owner,decl,position,name,(fulfills_iff h mem listed impl).mp correct⟩

theorem refuted (bad : CounterexampleAt ts js f i w) :
    ∃ c original, (bodies f.modules)[i]? = some (c,original) ∧ f.names[i]? = some w.name ∧
      Replays f.modules c original w ∧ ¬ Fulfills f.modules c original := by
  obtain ⟨h,_,slot,name,failed⟩ := bad
  obtain ⟨owner,mem,decl,listed,impl,position,rfl⟩ := source_index h slot
  exact ⟨owner,decl,position,name,replay h mem listed failed,
    fun ok => failed.refutes ((fulfills_iff h mem listed impl).mpr ok)⟩

theorem program (h : Corresponds ts js f) :
    ProgramCorrect ts js ↔ Correct f.modules :=
  (program_iff (readPair_iff.mpr h)).symm.trans (correct_iff h)

def Observed (modules : List Module) (path : List Ident) (xs : List Int) (out : Int) : Prop :=
  ∃ entry ref e body post, modules.getLast? = some entry ∧ Route modules entry path ref ∧
    ref.value = some e ∧ Contract ref.owner.table e body post ∧ xs.length = body.params.length ∧
    Evaluates modules ref.owner e.scope body xs out ∧
      (Correct modules → Evaluates modules ref.owner e.scope post xs out)

theorem invoked (h : Corresponds ts js f) (call : f.invoke path xs = some out) :
    Observed f.modules path xs out := by
  obtain ⟨entry,ref,e,_,_,last,route,value,pair,arity,got,want⟩ := h.invoked call
  obtain ⟨source,order⟩ := h.order
  obtain rfl := Option.some.inj (order.1.symm.trans last)
  have hm := (route.earlier order (List.mem_of_getLast? order.1)).1
  obtain ⟨b,p,localPair,rfl,rfl⟩ := source_contract h hm pair
  obtain ⟨actual,expected⟩ := interpreted h hm (route.member value) localPair
  exact ⟨_,ref,e,b,p,order.1,route,value,localPair,arity,(actual _ _).mpr got,
    fun valid => (expected _ _).mpr (want (h.checkedAll ((correct_iff h).mpr valid)))⟩

theorem main_returns (h : Corresponds ts js f) (call : f.main = some out) :
    Observed f.modules [letters "main"] [] out := invoked h call

theorem shared {entry : Module} {a b : List Ident} {left right : Reference}
    (h : Corresponds ts js f) (last : f.modules.getLast? = some entry)
    (p : Route f.modules entry a left) (q : Route f.modules entry b right)
    (same : left.identity = right.identity) (tail : List Ident)
    (call : f.invoke (a ++ tail) xs = some out) :
    Observed f.modules (a ++ tail) xs out ∧ Observed f.modules (b ++ tail) xs out := by
  have other := h.shared last p q same tail xs
  exact ⟨invoked h call,invoked h (other.symm.trans call)⟩

end ECMA.Namespaces.Export.Direct
