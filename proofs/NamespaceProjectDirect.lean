import NamespaceProject

namespace ECMA.Namespaces.Project.Direct
open Source

/- Direct evaluation keeps each module's own table and follows a
   require reference when the callee is selected. It never looks up the
   synthetic wrapper scope used by the symbolic checker. -/
structure Callee where
  owner : Chunk
  scope : Scope
  fn : Function

def dispatch (chunks : List Chunk) (m : Chunk) (scope : Scope) (params path : List Ident) :
    Option Callee := do
  let (d,e) ← destination chunks m scope params path
  let some fn := e.fn | none
  _root_.guard fn.result.isNone
  return ⟨d,e.scope,fn⟩

def translated (chunks : List Chunk) (m : Chunk) (fn : Function) :=
  {fn with body := rewriteExpr chunks m fn.body}

def Bound (chunks : List Chunk) (t : Table) (m : Chunk) (scope : Scope) (params : List Ident)
    (sites : List (List Ident)) : Prop :=
  m ∈ chunks ∧ ∀ path ∈ sites, agrees chunks t m scope params path = true

def Callee.Bound (chunks : List Chunk) (t : Table) (c : Callee) :=
  Direct.Bound chunks t c.owner c.scope c.fn.params (calls c.fn.body)

variable {chunks : List Chunk} {m d : Chunk} {t : Table} {scope : Scope} {e root : Entry}
  {x : Ident} {params path : List Ident} {xs ys : List (List Ident)}

theorem lexical_mem (ok : lexical t x scope = some e) : e ∈ t := by
  induction scope with
  | nil => exact (lookup_here ok).1
  | cons k rest ih =>
    cases found : lookup t (k :: rest) x with
    | none => exact ih (by simpa [lexical,found] using ok)
    | some o =>
      have eq : o = e := by simpa [lexical,found] using ok
      exact eq ▸ (lookup_here found).1

theorem selected_mem (start : root ∈ t) (ok : Assignment.Published t root path e) : e ∈ t := by
  induction path generalizing root with
  | nil =>
    have eq : root = e := ok
    exact eq ▸ start
  | cons _ _ ih =>
    obtain ⟨_,_,found,_,later⟩ := ok
    exact ih (lookup_here found).1 later

theorem target_mem (ok : target t scope params path = some e) : e ∈ t := by
  cases path with
  | nil => contradiction
  | cons _ tail =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨obj,found,ok⟩ := Option.bind_eq_some_iff.mp ok
    exact selected_mem (lexical_mem found) ((Assignment.select_iff (path := tail)).mp ok)

theorem destination_mem (hm : m ∈ chunks)
    (ok : destination chunks m scope params path = some (d,e)) :
    d ∈ chunks ∧ e ∈ d.image.table := by
  cases path with
  | nil => contradiction
  | cons x tail =>
    cases which : m.request x with
    | none =>
      simp [destination,which,bind,Option.bind_eq_some_iff,_root_.guard,failure] at ok
      obtain ⟨_,found,rfl⟩ := ok
      exact ⟨hm,target_mem found⟩
    | some r =>
      simp [destination,which,bind,Option.bind_eq_some_iff,_root_.guard,failure] at ok
      obtain ⟨_,owner,selected,obj,assigned,found,rfl⟩ := ok
      simp [Assignment.Image.assigned,bind,Option.bind_eq_some_iff,_root_.guard,failure] at assigned
      exact ⟨List.mem_of_find?_eq_some selected,
        selected_mem (target_mem assigned.1) (Assignment.select_iff.mp found)⟩

theorem Bound.append (ok : Bound chunks t m scope params (xs ++ ys)) :
    Bound chunks t m scope params xs ∧ Bound chunks t m scope params ys :=
  ⟨⟨ok.1,fun _ mem => ok.2 _ (List.mem_append_left _ mem)⟩,
   ⟨ok.1,fun _ mem => ok.2 _ (List.mem_append_right _ mem)⟩⟩

theorem Bound.cons (ok : Bound chunks t m scope params (path :: xs)) :
    agrees chunks t m scope params path = true ∧ Bound chunks t m scope params xs :=
  ⟨ok.2 _ List.mem_cons_self,ok.1,fun _ mem => ok.2 _ (List.mem_cons_of_mem _ mem)⟩

theorem bound_body {fn : Function} (all : ∀ m ∈ chunks, linked chunks t m = true)
    (hm : m ∈ chunks) (mem : e ∈ m.image.table) (body : e.fn = some fn) :
    Bound chunks t m e.scope fn.params (calls fn.body) :=
  ⟨hm,fun _ => linked_calls (all m hm) mem body⟩

-- This covers local calls and calls crossing one or more namespace
-- members of a required object, including a directly exported function.
theorem dispatch_linked (all : ∀ m ∈ chunks, linked chunks t m = true)
    (hm : m ∈ chunks) (checked : agrees chunks t m scope params path = true) :
    ∃ c, dispatch chunks m scope params path = some c ∧
      resolve t (scope ++ [m.key]) params (rewritePath chunks m path) =
        some (c.scope ++ [c.owner.key],translated chunks c.owner c.fn) ∧ c.Bound chunks t := by
  obtain ⟨owner,result,chosen,impl,reached⟩ := agrees_iff.mp checked
  obtain ⟨listed,mem⟩ := destination_mem hm chosen
  cases body : result.fn with
  | none => simp [Entry.implementation,body] at impl
  | some fn =>
    simp [Entry.implementation,body] at impl
    refine ⟨⟨owner,result.scope,fn⟩,?_,?_,bound_body all listed mem body⟩
    · simp [dispatch,chosen,body,impl,_root_.guard]
    · simp [resolve,reached,relocate,body,translated,impl,_root_.guard]

theorem argument_count (chunks : List Chunk) (m : Chunk) :
    ∀ args : Arguments, (rewriteArgs chunks m args).length = args.length
  | .nil => rfl
  | .cons _ xs => by rw [rewriteArgs,Arguments.length,Arguments.length,argument_count chunks m xs]

/- Paths in this machine are the ones read from the module. A frame
   for a pending argument retains the caller's environment alongside the
   resolved callee. This matters for calls such as A.f(B.g(x),C.h(x)). -/
structure Context where
  owner : Chunk
  scope : Scope
  params : List Ident
  values : List Int

def Callee.enter (c : Callee) (xs : List Int) : Context :=
  ⟨c.owner,c.scope,c.fn.params,xs⟩

inductive Pending where
  | left (env : Context) (op : Operator) (rhs : Expr)
  | right (op : Operator) (value : Int)
  | args (env : Context) (callee : Callee) (rev : List Int) (rest : Arguments)

inductive State where
  | enter (env : Context) (expr : Expr) (stack : List Pending)
  | leave (v : Int) (stack : List Pending)

def advance (chunks : List Chunk) : State → Option State
  | .enter _ (.literal n) stack => some (.leave n stack)
  | .enter env (.variable x) stack => do
      let v ← env.values[env.params.idxOf x]?
      return .leave v stack
  | .enter env (.binary op a b) stack => some (.enter env a (.left env op b :: stack))
  | .enter env (.call path args) stack => do
      let fn ← dispatch chunks env.owner env.scope env.params path
      _root_.guard (fn.fn.params.length == args.length)
      match args with
      | .nil => return .enter (fn.enter []) fn.fn.body stack
      | .cons arg rest => return .enter env arg (.args env fn [] rest :: stack)
  | .leave _ [] => none
  | .leave x (.left env op rhs :: rest) => some (.enter env rhs (.right op x :: rest))
  | .leave y (.right op x :: rest) => some (.leave (op.apply x y) rest)
  | .leave v (.args _ fn rev .nil :: rest) =>
      some (.enter (fn.enter (v :: rev).reverse) fn.fn.body rest)
  | .leave v (.args env fn rev (.cons x xs) :: rest) =>
      some (.enter env x (.args env fn (v :: rev) xs :: rest))

def result : State → Option Int
  | .leave x [] => some x
  | _ => none

def execute (chunks : List Chunk) : Nat → State → Option Int
  | 0, s => result s
  | n + 1, s =>
    match result s with
    | some v => some v
    | none => (advance chunks s).bind (execute chunks n)

def Evaluates (chunks : List Chunk) (m : Chunk) (scope : Scope) (fn : Function)
    (xs : List Int) (v : Int) : Prop :=
  ∃ n, execute chunks n (.enter ⟨m,scope,fn.params,xs⟩ fn.body []) = some v

/- Translation is for the simulation proof only. The direct execution
   above performs neither call rewriting nor flat-table resolution. -/
def Context.erase (env : Context) : Env Int :=
  ⟨env.scope ++ [env.owner.key],env.params,env.values⟩

def Pending.erase (chunks : List Chunk) : Pending → Frame Int
  | .left env op rhs => .left env.erase op (rewriteExpr chunks env.owner rhs)
  | .right op x => .right op x
  | .args env c rev xs => .args env.erase (c.scope ++ [c.owner.key])
      (translated chunks c.owner c.fn) rev (rewriteArgs chunks env.owner xs)

def State.erase (chunks : List Chunk) : State → Machine Int
  | .enter env e stack =>
      .enter env.erase (rewriteExpr chunks env.owner e) (stack.map (Pending.erase chunks))
  | .leave v stack => .leave v (stack.map (Pending.erase chunks))

def Context.Bound (chunks : List Chunk) (t : Table) (env : Context) (sites : List (List Ident)) :=
  Direct.Bound chunks t env.owner env.scope env.params sites

def Pending.Bound (chunks : List Chunk) (t : Table) : Pending → Prop
  | .left env _ rhs => env.Bound chunks t (calls rhs)
  | .right _ _ => True
  | .args env c _ xs => c.Bound chunks t ∧ env.Bound chunks t (argumentCalls xs)

def StackBound (chunks : List Chunk) (t : Table) : List Pending → Prop
  | [] => True
  | k :: rest => k.Bound chunks t ∧ StackBound chunks t rest

def State.Bound (chunks : List Chunk) (t : Table) : State → Prop
  | .enter env e stack => env.Bound chunks t (calls e) ∧ StackBound chunks t stack
  | .leave _ stack => StackBound chunks t stack

variable {chunks : List Chunk} {t : Table} {s next : State}

theorem erased_result (chunks : List Chunk) (s : State) :
    completed (s.erase chunks) = result s := by
  cases s with
  | enter => rfl
  | leave _ stack => cases stack <;> rfl

theorem advance_bound (all : ∀ m ∈ chunks, linked chunks t m = true)
    (safe : s.Bound chunks t) (move : advance chunks s = some next) : next.Bound chunks t := by
  cases s with
  | enter env e stack =>
    obtain ⟨inside,rest⟩ := safe
    cases e with
    | literal => cases move; exact rest
    | «variable» x =>
      rw [advance] at move
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp move
      cases eq
      exact rest
    | binary op a b =>
      cases move
      have pair := Bound.append (xs := calls a) (ys := calls b) inside
      exact ⟨pair.1,pair.2,rest⟩
    | call path args =>
      obtain ⟨site,tail⟩ := Bound.cons (path := path) (xs := argumentCalls args) inside
      obtain ⟨c,found,_,callee⟩ := dispatch_linked all inside.1 site
      rw [advance,found] at move
      obtain ⟨_,same,move⟩ := Option.bind_eq_some_iff.mp move
      cases same
      obtain ⟨_,_,move⟩ := Option.bind_eq_some_iff.mp move
      cases args with
      | nil => cases move; exact ⟨callee,rest⟩
      | cons x xs =>
        cases move
        have pair := Bound.append (xs := calls x) (ys := argumentCalls xs) tail
        exact ⟨pair.1,⟨callee,pair.2⟩,rest⟩
  | leave value stack =>
    cases stack with
    | nil => contradiction
    | cons k rest =>
      obtain ⟨first,remaining⟩ := safe
      cases k with
      | left => cases move; exact ⟨first,True.intro,remaining⟩
      | right => cases move; exact remaining
      | args env c rev pending =>
        obtain ⟨callee,args⟩ := first
        cases pending with
        | nil => cases move; exact ⟨callee,remaining⟩
        | cons x xs =>
          cases move
          have pair := Bound.append (xs := calls x) (ys := argumentCalls xs) args
          exact ⟨pair.1,⟨callee,pair.2⟩,remaining⟩

theorem erased_step (all : ∀ m ∈ chunks, linked chunks t m = true) (safe : s.Bound chunks t) :
    step concrete t (s.erase chunks) = (advance chunks s).map (State.erase chunks) := by
  cases s with
  | enter env e stack =>
    cases e with
    | literal | binary => rfl
    | «variable» x =>
      cases hit : env.values[env.params.idxOf x]? <;>
        simp [State.erase,Context.erase,rewriteExpr,step,advance,hit]
    | call path args =>
      obtain ⟨site,tail⟩ := Bound.cons (path := path) (xs := argumentCalls args) safe.1
      obtain ⟨c,found,callee,_⟩ := dispatch_linked all tail.1 site
      by_cases arity : c.fn.params.length = args.length <;> cases args <;>
        simp [State.erase,Context.erase,step,advance,rewriteExpr,rewriteArgs,
          callee,found,translated,Callee.enter,Arguments.length,argument_count,_root_.guard,failure] at arity ⊢ <;>
          simp [arity] <;> rfl
  | leave value stack =>
    cases stack with
    | nil => rfl
    | cons k rest =>
      cases k with
      | left | right => rfl
      | args _ _ _ pending => cases pending <;> rfl

theorem execute_eq (all : ∀ m ∈ chunks, linked chunks t m = true)
    (safe : s.Bound chunks t) (n : Nat) :
    execute chunks n s = run concrete t n (s.erase chunks) := by
  induction n generalizing s with
  | zero => exact (erased_result chunks s).symm
  | succ n ih =>
    rw [execute,run,erased_result,erased_step all safe]
    cases done : result s with
    | some v => rfl
    | none =>
      cases move : advance chunks s with
      | none => rfl
      | some next => exact ih (advance_bound all safe move)

theorem evaluates_iff {m : Chunk} {fn : Function} {e : Entry} {xs : List Int} {v : Int}
    (all : ∀ m ∈ chunks, linked chunks t m = true) (hm : m ∈ chunks)
    (mem : e ∈ m.image.table) (body : e.fn = some fn) :
    Evaluates chunks m e.scope fn xs v ↔
      Returns t (e.scope ++ [m.key]) (translated chunks m fn) xs v := by
  let initial := State.enter ⟨m,e.scope,fn.params,xs⟩ fn.body []
  have safe : initial.Bound chunks t := ⟨bound_body all hm mem body,True.intro⟩
  unfold Evaluates Returns
  apply exists_congr
  intro n
  exact iff_of_eq (congrArg (· = some v) (execute_eq all safe n))

/- Each accepted call and contract has an origin in the individual
   wrapper's table. Recover the exact source declarations from the
   compiled pair and interpret both directly on the module graph. -/
def Fulfills (chunks : List Chunk) (m : Chunk) (e : Entry) : Prop :=
  ∃ body post, Contract m.image.table e body post ∧
    ∀ xs : List Int, xs.length = body.params.length →
      ∃ v, Evaluates chunks m e.scope body xs v ∧ Evaluates chunks m e.scope post xs v

def Correct (chunks : List Chunk) : Prop :=
  ∀ m ∈ chunks, ∀ e ∈ m.image.table, e.implementation = true → Fulfills chunks m e

def Replays (chunks : List Chunk) (m : Chunk) (e : Entry) (w : Witness) : Prop :=
  ∃ body post, Contract m.image.table e body post ∧ m.key ++ [46] ++ e.qualified = w.name ∧
    w.inputs.length = body.params.length ∧ Evaluates chunks m e.scope body w.inputs w.returned ∧
    Evaluates chunks m e.scope post w.inputs w.wanted ∧ w.returned ≠ w.wanted

variable {chunks : List Chunk} {ts js : Sources} {f : File} {m : Chunk} {t : Table} {e : Entry}
  {body post : Function} {w : Witness}

theorem local_lookup (unique : (t.map Entry.key).Nodup) (mem : e ∈ t) :
    lookup t e.scope e.name = some e := by
  induction t with
  | nil => cases mem
  | cons a rest ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp mem with rfl | later
    · simp [lookup,Entry.key]
    · have distinct : a.key ≠ e.name :: e.scope :=
        fun eq => unique.1 (List.mem_map.mpr ⟨e,later,eq.symm⟩)
      simpa [lookup,distinct] using ih unique.2 later

theorem qualified (chunks : List Chunk) (m : Chunk) (e : Entry) :
    (relocate chunks m e).qualified = m.key ++ [46] ++ e.qualified := by
  have eq : (relocate chunks m e).key = e.key ++ [m.key] := rfl
  have nonempty : e.key.reverse ≠ [] := by simp [Entry.key]
  rw [Entry.qualified,eq,List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.intercalate_cons_of_ne_nil nonempty]
  simp [Entry.qualified]

theorem original_slot {x : Ident} {scope : Scope} {d : Entry}
    (h : Corresponds ts js f) (hm : m ∈ f.chunks)
    (listed : d ∈ f.table) (key : d.key = x :: (scope ++ [m.key])) :
    ∃ original, lookup m.image.table scope x = some original ∧ relocate f.chunks m original = d := by
  obtain ⟨_,order,assembled,_⟩ := assemble_iff.mp h.initialized
  have table : f.table = combined f.chunks := congrArg Assignment.Image.table assembled
  rw [table,combined] at listed
  obtain ⟨owner,mem,slot⟩ := List.mem_flatMap.mp listed
  rcases List.mem_cons.mp slot with rfl | internal
  · have len := congrArg List.length key
    simp [marker,Entry.key] at len
  obtain ⟨original,here,rfl⟩ := List.mem_map.mp internal
  have sameKey : original.key ++ [owner.key] = (x :: scope) ++ [m.key] := key
  have sameName : owner.name = m.name :=
    List.append_cancel_right (List.singleton_inj.mp (List.append_inj_right' sameKey rfl))
  obtain rfl := order.unique mem hm sameName
  have localKey : original.key = x :: scope := List.append_cancel_right sameKey
  obtain ⟨name,parent⟩ := List.cons.inj localKey
  have valid := (h.origin mem).1
  simp only [Chunk.valid,Assignment.Image.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have visible := local_lookup valid.1.2.1.1.1.1.2 here
  rw [name,parent] at visible
  exact ⟨original,visible,rfl⟩

theorem source_contract (h : Corresponds ts js f) (hm : m ∈ f.chunks)
    (pair : Contract f.table (relocate f.chunks m e) body post) :
    ∃ b p, Contract m.image.table e b p ∧ translated f.chunks m b = body ∧
      translated f.chunks m p = post := by
  obtain ⟨d,listed,key,fn,_⟩ := pair.origin
  obtain ⟨original,visible,rfl⟩ := original_slot (scope := e.scope)
    (x := e.name ++ Effect.ensures) h hm listed key
  have actual : e.fn.map (translated f.chunks m) = some body := pair.1
  have expected : original.fn.map (translated f.chunks m) = some post := fn
  obtain ⟨a,readA,rfl⟩ := Option.map_eq_some_iff.mp actual
  obtain ⟨b,readB,rfl⟩ := Option.map_eq_some_iff.mp expected
  obtain ⟨_,noResult,_,_,_,hasResult,arity⟩ := pair
  exact ⟨a,b,⟨readA,noResult,original,visible,readB,hasResult,arity⟩,rfl,rfl⟩

theorem aligned (h : Corresponds ts js f) (hm : m ∈ f.chunks) (mem : e ∈ m.image.table)
    (impl : e.implementation = true) :
    ∃ b p, Contract m.image.table e b p ∧
      Contract f.table (relocate f.chunks m e) (translated f.chunks m b) (translated f.chunks m p) := by
  have listed : relocate f.chunks m e ∈ f.tasks.map Task.entry := by
    rw [h.allImplementations]
    exact List.mem_flatMap.mpr ⟨m,hm,List.mem_map_of_mem (List.mem_filter.mpr ⟨mem,impl⟩)⟩
  obtain ⟨q,task,same⟩ := List.mem_map.mp listed
  have pair := (h.checked q task).1.1
  rw [same] at pair
  obtain ⟨b,p,source,one,two⟩ := source_contract h hm pair
  exact ⟨b,p,source,by rw [one,two]; exact pair⟩

theorem interpreted (h : Corresponds ts js f) (hm : m ∈ f.chunks) (mem : e ∈ m.image.table)
    (pair : Contract m.image.table e body post) :
    (∀ xs v, Evaluates f.chunks m e.scope body xs v ↔
      Returns f.table (e.scope ++ [m.key]) (translated f.chunks m body) xs v) ∧
    (∀ xs v, Evaluates f.chunks m e.scope post xs v ↔
      Returns f.table (e.scope ++ [m.key]) (translated f.chunks m post) xs v) := by
  have all : ∀ origin ∈ f.chunks, linked f.chunks f.table origin = true := fun _ => h.linked
  obtain ⟨d,here,same,actual,_⟩ := pair.origin
  have scope : d.scope = e.scope := (List.cons.inj same).2
  refine ⟨fun _ _ => evaluates_iff all hm mem pair.1,?_⟩
  intro xs v
  simpa only [scope] using (evaluates_iff (xs := xs) (v := v) all hm here actual)

theorem fulfills_iff (h : Corresponds ts js f) (hm : m ∈ f.chunks) (mem : e ∈ m.image.table)
    (impl : e.implementation = true) :
    Satisfies f.table (relocate f.chunks m e) ↔ Fulfills f.chunks m e := by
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

theorem replay (h : Corresponds ts js f) (hm : m ∈ f.chunks) (mem : e ∈ m.image.table)
    (bad : Reproduces f.table (relocate f.chunks m e) w) : Replays f.chunks m e w := by
  obtain ⟨_,_,pair,name,n,got,want,ne⟩ := bad
  obtain ⟨b,p,source,rfl,rfl⟩ := source_contract h hm pair
  obtain ⟨actual,expected⟩ := interpreted h hm mem source
  rw [qualified] at name
  exact ⟨b,p,source,name,n,(actual _ _).mpr got,(expected _ _).mpr want,ne⟩

theorem correct_iff (h : Corresponds ts js f) :
    f.decideAll = true ↔ Correct f.chunks := by
  rw [h.full]
  exact ⟨fun valid m hm e mem impl => (fulfills_iff h hm mem impl).mp (valid m hm e mem impl),
    fun valid m hm e mem impl => (fulfills_iff h hm mem impl).mpr (valid m hm e mem impl)⟩

/- Results are indexed by the original per-module declaration order.
   Their witnesses can be replayed on unmodified local bodies. -/
def bodies (chunks : List Chunk) : List (Chunk × Entry) :=
  chunks.flatMap fun m => (m.image.table.filter Entry.implementation).map (Prod.mk m)

variable {ts js : Sources} {f : File} {i : Nat} {w : Witness} {m : Chunk}
  {e root : Entry} {path : List Ident} {xs : List Int} {out : Int}

theorem source_index (h : Corresponds ts js f)
    (at_i : (f.table.filter Entry.implementation)[i]? = some e) :
    ∃ c ∈ f.chunks, ∃ original ∈ c.image.table, original.implementation = true ∧
      (bodies f.chunks)[i]? = some (c,original) ∧ relocate f.chunks c original = e := by
  have same : f.table.filter Entry.implementation =
      (bodies f.chunks).map (fun p => relocate f.chunks p.1 p.2) := by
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
    ∃ c original, (bodies f.chunks)[i]? = some (c,original) ∧
      f.names[i]? = some (c.key ++ [46] ++ original.qualified) ∧ Fulfills f.chunks c original := by
  obtain ⟨h,_,slot,name,correct⟩ := good
  obtain ⟨owner,mem,decl,listed,impl,position,rfl⟩ := source_index h slot
  rw [qualified] at name
  exact ⟨owner,decl,position,name,(fulfills_iff h mem listed impl).mp correct⟩

theorem refuted (bad : CounterexampleAt ts js f i w) :
    ∃ c original, (bodies f.chunks)[i]? = some (c,original) ∧ f.names[i]? = some w.name ∧
      Replays f.chunks c original w ∧ ¬ Fulfills f.chunks c original := by
  obtain ⟨h,_,slot,name,failed⟩ := bad
  obtain ⟨owner,mem,decl,listed,impl,position,rfl⟩ := source_index h slot
  exact ⟨owner,decl,position,name,replay h mem listed failed,
    fun ok => failed.refutes ((fulfills_iff h mem listed impl).mpr ok)⟩

theorem program (h : Corresponds ts js f) :
    ProgramCorrect ts js ↔ Correct f.chunks :=
  (program_iff (readPair_iff.mpr h)).symm.trans (correct_iff h)

-- Consumer paths must be reachable from the entry module's own
-- assigned reference. Every property below it was actually exported.
theorem original_publication (h : Corresponds ts js f) (hm : m ∈ f.chunks)
    (visible : Assignment.Published f.table (relocate f.chunks m root) path e) :
    ∃ d, Assignment.Published m.image.table root path d ∧ relocate f.chunks m d = e := by
  induction path generalizing root with
  | nil => exact ⟨root,rfl,visible⟩
  | cons x rest ih =>
    obtain ⟨child,space,found,publicName,remaining⟩ := visible
    obtain ⟨mem,key⟩ := lookup_here found
    obtain ⟨d,localBinding,rfl⟩ := original_slot (scope := root.key) (x := x) h hm mem key
    have noFn : root.fn = none := Option.map_eq_none_iff.mp space
    have owner : d.scope = root.key := (List.cons.inj (lookup_here localBinding).2).2
    have exported : d.exported = true := by
      simpa [relocate,owner,Entry.key] using publicName
    obtain ⟨original,publication,same⟩ := ih remaining
    exact ⟨original,⟨d,noFn,localBinding,exported,publication⟩,same⟩

def Observed (chunks : List Chunk) (pick : Entry → List Ident) (xs : List Int) (out : Int) : Prop :=
  ∃ entry root e body post, Ordered chunks entry ∧ entry.image.assigned = some root ∧
    Assignment.Published entry.image.table root (pick root) e ∧ Contract entry.image.table e body post ∧
    xs.length = body.params.length ∧ Evaluates chunks entry e.scope body xs out ∧
    (Correct chunks → Evaluates chunks entry e.scope post xs out)

theorem observe (h : Corresponds ts js f) (pick : Entry → List Ident)
    (stable : ∀ m e, pick (relocate f.chunks m e) = pick e)
    (call : f.invoke (pick f.program.root) xs = some out) : Observed f.chunks pick xs out := by
  obtain ⟨entry,base,order,_,assigned,rootEq⟩ := h.entrypoint
  have main := List.mem_of_getLast? order.1
  obtain ⟨_,_,_,_,visible,pair,arity,called⟩ := h.invoked call
  rw [rootEq,stable] at visible
  obtain ⟨original,publication,rfl⟩ := original_publication h main visible
  obtain ⟨a,b,source,rfl,rfl⟩ := source_contract h main pair
  have target := assigned
  simp [Assignment.Image.assigned,bind,Option.bind_eq_some_iff,_root_.guard,failure] at target
  have listed := selected_mem (target_mem target.1) publication
  obtain ⟨actual,_⟩ := interpreted h main listed source
  refine ⟨entry,base,original,a,b,order,assigned,publication,source,arity,(actual _ _).mpr called,?_⟩
  intro valid
  obtain ⟨_,_,other,returns⟩ := valid entry main original listed source.implementation
  obtain ⟨rfl,rfl⟩ := source.unique other
  obtain ⟨v,body,post⟩ := returns xs arity
  have same := ((actual _ _).mp body).unique called
  exact same ▸ post

theorem invoked (h : Corresponds ts js f) (call : f.invoke path xs = some out) :
    Observed f.chunks (fun _ => path) xs out := observe h (fun _ => path) (fun _ _ => rfl) call

def entryRoute (e : Entry) : List Ident := if e.fn.isSome then [] else [letters "main"]

theorem main_returns (h : Corresponds ts js f) (call : f.main = some out) :
    Observed f.chunks entryRoute [] out := by
  apply observe h entryRoute _ call
  intro owner decl
  simp [entryRoute,relocate]

end ECMA.Namespaces.Project.Direct
