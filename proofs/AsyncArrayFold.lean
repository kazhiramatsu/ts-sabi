import ForAwaitLaws
import NativeArray

/- Dense ordinary arrays under the intrinsic Array iterator. The source
   array and its prototypes are fixed throughout the async call, there
   are no proxies, holes, accessors, user iterator methods or concurrent
   jobs. Array values are bigints. The host implements the native Array
   iterator cursor in a private cell. Each call reads xs[i]? once and
   creates a fresh ordinary result. A second fresh result is produced by
   the actual ForAwait.Adapter after PromiseResolve and the value await.
   The final done result supplies undefined to that await. -/
namespace ECMA.AsyncArrayFold
open Objects
open ForAwait (Config Visit)
open AsyncFunctions (Body)
open GeneratorDelegate (nextKey doneKey valueKey)

def raw (i : Nat) := 100 + i
def wrapper (n remaining : Nat) := 101 + n + remaining
def base (n : Nat) := 200 + n + n
def pair (n : Nat) : Promises.Resolver := ⟨base n,0⟩

theorem references {i rem n : Nat} (index : i ≤ n) (remaining : rem ≤ n+1) :
    21 < raw i ∧ raw i < wrapper n rem ∧ wrapper n rem < base n := by
  unfold raw wrapper base
  omega

theorem raw_unique {i j : Nat} : raw i = raw j ↔ i = j := Nat.add_left_cancel_iff

theorem wrapper_unique {i j n : Nat} : wrapper n i = wrapper n j ↔ i = j :=
  Nat.add_left_cancel_iff

def cursorCell (i : Nat) : Obj := {privates := [(i,.field .undef)]}

def index (h : Heap) : Option Nat := (h 16).privates.head?.map Prod.fst

def heap : Heap
  | 10 => {props := [(.sym 0,⟨.data (.ref 20) true,true,true⟩)]}
  | 11 => {props := [(nextKey,⟨.data (.ref 21) true,true,true⟩)]}
  | 16 => cursorCell 0
  | _ => {}

def value : Option Int → Primitive.Value
  | none => .undef
  | some x => .big x

def result (item : Option Int) := ForAwait.Adapter.result (.prim (value item)) item.isNone

def pulled (h : Heap) (i : Nat) (item : Option Int) :=
  put (put h 16 (cursorCell (i+1))) (raw i) (result item)

def hooks (xs : List Int) : Hooks
  | 20,.ref 10,[] => ret (.ref 11)
  | 21,.ref 11,[] => fun h => do
    let i ← index h
    return ⟨pulled h i xs[i]?,.ok (.ref (raw i)),[]⟩
  | _,_,_ => unsupported

def config (xs : List Int) : Config :=
  {host := {fuel := 1,hooks := hooks xs,callable := fun f => f == 20 || f == 21}
   wrapper := wrapper xs.length}

def cursor : GeneratorDelegate.Cursor := ⟨11,.ref 21⟩
def record : ForAwait.Record := ⟨cursor,true⟩

def visit (step : Int → Int → Int) (a : Int) : Val → Visit Int
  | .prim (.big x) => .more (step a x)
  | _ => .statement (.perform unsupported .ret) (fun _ => .leave a)

def finish (a : Int) : Body := .ret (.big a)
def body (xs : List Int) (step : Int → Int → Int) (a : Int) : Body :=
  ForAwait.forAwait (config xs) 10 (xs.length+1) a (visit step) finish

def initial (n : Nat) : AsyncFunctions.State := {world := {heap},fresh := base n}
def execute (xs : List Int) (step : Int → Int → Int) (a : Int) (jobs : Nat) :=
  AsyncFunctions.run (config xs).host (body xs step a) jobs (initial xs.length)

def turns (n : Nat) := 2*(n+1)

def cursorCalls (s : AsyncFunctions.State) :=
  s.world.events.filterMap fun
    | .object (.call fn (.ref receiver) []) => some (fn,receiver)
    | _ => none

theorem cursor_advanced (h : Heap) (i : Nat) (item : Option Int) :
    index (pulled h i item) = some (i+1) := by
  have ne : 16 ≠ raw i := by unfold raw; omega
  simp [index,pulled,ne,cursorCell]

theorem read_next {xs : List Int} {h : Heap} {i : Nat} {item : Option Int}
    (position : index h = some i) (found : xs[i]? = item) :
    ForAwait.callNext (config xs) cursor h =
      some ⟨pulled h i item,.ok (.ref (raw i)),[.call 21 (.ref 11) []]⟩ := by
  have hnext : hooks xs 21 (.ref 11) [] h = some ⟨pulled h i item,.ok (.ref (raw i)),[]⟩ := by
    change (index h).bind (fun k => some (⟨pulled h k xs[k]?,.ok (.ref (raw k)),[]⟩ : Finish Val)) = _
    rw [position, Option.bind_some,found]
  exact call_result hnext

theorem unchanged (s : AsyncFunctions.State) :
    ForAwait.changed s s.world.heap [] = s := by simp [ForAwait.changed]

theorem read_done {xs : List Int} {h : Heap} {r : Ref} {v : Val} {done : Bool}
    (atResult : h r = ForAwait.Adapter.result v done) :
    ForAwait.get (config xs) r doneKey h = some ⟨h,.ok (.bool done),[]⟩ := by
  simp [ForAwait.get,GeneratorDelegate.get,config,ForAwait.Config.protocol,ordinaryGet,
    Bind.bind,bindAction,current,atResult]
  rfl

theorem read_value {xs : List Int} {h : Heap} {r : Ref} {v : Val} {done : Bool}
    (atResult : h r = ForAwait.Adapter.result v done) :
    ForAwait.get (config xs) r valueKey h = some ⟨h,.ok v,[]⟩ := by
  simp [ForAwait.get,GeneratorDelegate.get,config,ForAwait.Config.protocol,ordinaryGet,
    Bind.bind,bindAction,current,atResult]
  rfl

theorem missing_then {xs : List Int} {h : Heap} {r : Ref} {v : Val} {done : Bool}
    (atResult : h r = ForAwait.Adapter.result v done) :
    ordinaryGet (config xs).host.hooks (config xs).host.fuel r Promises.thenKey (.ref r) h =
      some ⟨h,.ok .undef,[]⟩ := by
  simp [config,ordinaryGet,Bind.bind,bindAction,current,atResult]
  rfl

end ECMA.AsyncArrayFold
