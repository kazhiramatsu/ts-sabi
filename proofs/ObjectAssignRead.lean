import ObjectAssignLaws
import EffectRead

/- A complete module whose one exported function returns Object.assign.
   The realm provides the unmodified Object.assign and undefined bindings.
   JavaScript and TypeScript calls are decoded from their own tokens.
   Static cell annotations do not establish run-time property descriptors.
   The value-level theorem below makes that precondition explicit. -/
namespace ECMA.Objects.Assign
open Source

inductive Input where
  | param (name : Ident)
  | null
  | undef
  deriving DecidableEq

structure File where
  name : Ident
  target : Ident
  parameters : List Ident
  sources : List Input
  deriving DecidableEq

namespace Reader

private def binding (name : Ident) :=
  Effect.Reader.binding name && name != letters "Object"

private def field (expected : String) : List Item → Bool
  | [.word key, .punct 58, .word scalar] => key == letters expected && scalar == letters "bigint"
  | _ => false

private def cell : List Item → Option (List Item)
  | .word keyword :: .word name :: .group 123 body :: rest => do
    _root_.guard (keyword == letters "interface" && name == letters "Cell")
    let [first, last, []] := body.splitOnP (Item.atCode 59) | none
    _root_.guard ((field "x" first && field "y" last) || (field "y" first && field "x" last))
    some rest
  | _ => none

private def parameter (typed : Bool) (raw : List Item) : Option Ident := do
  let .word name :: rest := raw | none
  _root_.guard (binding name)
  if typed then
    let [.punct 58, .word kind] := rest | none
    _root_.guard (kind == letters "Cell")
  else _root_.guard rest.isEmpty
  some name

private def input (params : List Ident) : List Item → Option Input
  | [.word name] => do
    if name == letters "undefined" then return .undef
    if name == letters "null" then return .null
    _root_.guard (params.contains name)
    some (.param name)
  | _ => none

def read (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  let tokens ← lex text
  let raw ← group [] [] tokens
  let .word pub :: .word fn :: .word name :: .group 40 args :: rest ←
    if typed then cell raw else some raw | none
  _root_.guard (pub == letters "export" && fn == letters "function" && binding name)
  let params ← (args.splitOnP (Item.atCode 44)).mapM (parameter typed)
  let target :: _ := params | none
  _root_.guard params.Nodup
  let rest ← if typed then do
      let .punct 58 :: .word ty :: more := rest | none
      _root_.guard (ty == letters "Cell")
      some more
    else some rest
  let [.group 123 [.word ret, .word obj, .punct 46, .word method, .group 40 callArgs,
      .punct 59]] := rest | none
  _root_.guard (ret == letters "return" && obj == letters "Object" && method == letters "assign")
  let [.word dst] :: parts := callArgs.splitOnP (Item.atCode 44) | none
  _root_.guard (dst == target)
  let sources ← parts.mapM (input params)
  some ⟨name, target, params, sources⟩

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) := readTS ts = some f ∧ readJS js = some f

abbrev Env := Ident → Ref

def Input.value (env : Env) : Input → Val
  | .param name => .ref (env name)
  | .null => .prim .null
  | .undef => .undef

def File.invoke (f : File) (methods : Methods) (env : Env) : Action Val :=
  objectAssign methods (env f.target) (f.sources.map (Input.value env))

def runFile (reading : Option File) (name : Ident) (methods : Methods) (env : Env) : Action Val :=
  match reading with
  | some f => if f.name = name then f.invoke methods env else unsupported
  | none => unsupported

variable {f : File} {ts js : List Nat}

-- This also covers failing calls, including effects committed before a
-- throwing getter or setter, and every supported proxy dispatch.
theorem Corresponds.run_eq (matched : Corresponds ts js f) (name : Ident) (m : Methods) (env : Env) :
    runFile (readTS ts) name m env = runFile (readJS js) name m env := by
  rw [matched.1, matched.2]

def x : Key := .str [120]
def y : Key := .str [121]
abbrev Values := Int × Int

def data (v : Int) (configurable : Bool) : Descriptor := ⟨.data (.big v) true, true, configurable⟩

-- The structural precondition requires exactly the two own, enumerable,
-- writable data fields. Their order is independent of the interface.
structure Layout where
  reverse : Bool := false
  configX : Bool := true
  configY : Bool := true
  proto : Option Ref := none
  extensible : Bool := true
  privates : List (PrivateName × Priv) := []

def Layout.cell (l : Layout) (v : Values) : Obj :=
  let a := (x, data v.1 l.configX)
  let b := (y, data v.2 l.configY)
  ⟨l.proto, l.extensible, if l.reverse then [b,a] else [a,b], l.privates⟩

def Layout.keys (l : Layout) := if l.reverse then [y,x] else [x,y]

theorem Layout.own_keys (l : Layout) (v : Values) : (l.cell v).ownKeys = l.keys := by
  cases l with
  | mk reverse _ _ _ _ _ => cases reverse <;> rfl'

theorem Layout.x (l : Layout) (v : Values) :
    (l.cell v).own Assign.x = some (data v.1 l.configX) := by
  cases l with
  | mk reverse _ _ _ _ _ => cases reverse <;> rfl'

theorem Layout.y (l : Layout) (v : Values) :
    (l.cell v).own Assign.y = some (data v.2 l.configY) := by
  cases l with
  | mk reverse _ _ _ _ _ => cases reverse <;> rfl'

private theorem collapse (s : Heap) (i : Ref) (a b : Obj) : put (put s i a) i b = put s i b := by
  funext j
  by_cases same : j = i <;> simp [put, same]

variable {s : Heap} {src dst : Ref} {k j : Key} {v prior : Int} {sc dc : Bool}

private theorem copy (h : Hooks)
    (get : (s src).own k = some (data v sc)) (set : (s dst).own k = some (data prior dc)) :
    copyKey (ordinary h 1) dst src k s =
      some ⟨put s dst ((s dst).define k (data v dc)), .ok (),
        [.inspect src k, .define dst k (.big v)]⟩ := by
  have read : ordinaryGet h 1 src k (.ref src) s = some ⟨s, .ok (.big v), []⟩ := by
    rw [(Resolves.own get).get (extra := 0)]
    rfl
  have ok : dataDescriptor (s dst) k (.big v) = some (data v dc) := by
    simp [dataDescriptor, set, data]
  have write := (Resolves.own set).writable (hooks := h) rfl ok 0
  have strict : requireSet (ordinarySet h 1 dst k (.big v) (.ref dst)) s =
      some ⟨put s dst ((s dst).define k (data v dc)), .ok (), [.define dst k (.big v)]⟩ :=
    bind_ok (ys := []) write rfl
  exact copy_after_get get rfl read strict

-- The first write leaves the other key alone, including when src = dst.
private theorem other (s : Heap) (i dst : Ref) (d : Descriptor) (ne : j ≠ k) :
    (put s dst ((s dst).define k d) i).own j = (s i).own j := by
  by_cases same : i = dst
  · subst i
    rw [put_here]
    exact Obj.own_other _ ne
  · rw [put_other _ _ same]

private theorem pair (h : Hooks) {u old : Int} {sc' dc' : Bool} (ne : j ≠ k)
    (read : (s src).own k = some (data v sc)) (write : (s dst).own k = some (data prior dc))
    (read' : (s src).own j = some (data u sc')) (write' : (s dst).own j = some (data old dc')) :
    copyKeys (ordinary h 1) dst src [k,j] s =
      some ⟨put s dst (((s dst).define k (data v dc)).define j (data u dc')), .ok (),
        [.inspect src k, .define dst k (.big v), .inspect src j, .define dst j (.big u)]⟩ := by
  have second := copy h ((other s src dst (data v dc) ne).trans read')
    ((other s dst dst (data v dc) ne).trans write')
  simp only [put_here, collapse] at second
  apply Copies.sound
  exact .next (copy h read write) (.next second .done)

def Layout.events (l : Layout) (dst src : Ref) (v : Values) : List Event :=
  let a := [Event.inspect src Assign.x, .define dst Assign.x (.big v.1)]
  let b := [Event.inspect src Assign.y, .define dst Assign.y (.big v.2)]
  .keys src l.keys :: if l.reverse then b ++ a else a ++ b

theorem assign_one (h : Hooks) {ld ls : Layout} {old fresh : Values}
    (target : s dst = ld.cell old) (source : s src = ls.cell fresh) :
    assignOne (ordinary h 1) dst (.ref src) s =
      some ⟨put s dst (ld.cell fresh), .ok (), ls.events dst src fresh⟩ := by
  have order : (s src).ownKeys = ls.keys := by rw [source, Layout.own_keys]
  have rx := (congrArg (fun o : Obj => o.own x) source).trans (ls.x fresh)
  have ry := (congrArg (fun o : Obj => o.own y) source).trans (ls.y fresh)
  have wx := (congrArg (fun o : Obj => o.own x) target).trans (ld.x old)
  have wy := (congrArg (fun o : Obj => o.own y) target).trans (ld.y old)
  rw [Layout.events, ← order]
  apply assign_snapshot
  rw [order, Layout.keys]
  split
  · have copied := pair h (by decide : x ≠ y) ry wy rx wx
    rw [target] at copied
    cases ld with
    | mk reverse _ _ _ _ _ => cases reverse <;> exact copied
  · have copied := pair h (by decide : y ≠ x) rx wx ry wy
    rw [target] at copied
    cases ld with
    | mk reverse _ _ _ _ _ => cases reverse <;> exact copied

structure Prediction where
  values : Values
  events : List Event

-- Ignore null and undefined. Every alias of the destination observes
-- the data from the preceding assignment, even if that data is no longer
-- equal to the destination's initial values.
def predict (env : Env) (shape : Ref → Layout) (initial : Ref → Values) (dst : Ref) :
    Values → List Input → Prediction
  | current, [] => ⟨current, []⟩
  | current, .null :: more | current, .undef :: more => predict env shape initial dst current more
  | current, .param id :: more =>
    let src := env id
    let next := if src = dst then current else initial src
    let later := predict env shape initial dst next more
    ⟨later.values, (shape src).events dst src next ++ later.events⟩

theorem assign_many (h : Hooks) (env : Env) (shape : Ref → Layout) (initial : Ref → Values)
    (inputs : List Input) (current : Values)
    (target : s dst = (shape dst).cell current)
    (sources : ∀ id, .param id ∈ inputs → env id ≠ dst →
      s (env id) = (shape (env id)).cell (initial (env id))) :
    let expected := predict env shape initial dst current inputs
    objectAssign (ordinary h 1) dst (inputs.map (Input.value env)) s =
      some ⟨put s dst ((shape dst).cell expected.values), .ok (.ref dst), expected.events⟩ := by
  induction inputs generalizing s current with
  | nil =>
    have self : put s dst ((shape dst).cell current) = s := by
      rw [← target]
      funext i
      by_cases eq : i = dst <;> simp [put, eq]
    simp [predict, self, objectAssign, ret]
  | cons input rest ih =>
    have tail := fun id present => sources id (List.mem_cons_of_mem input present)
    cases input with
    | null | undef =>
      simp only [List.map_cons, Input.value, objectAssign, assignOne, Val.undef, ret_bind, predict]
      exact ih current target tail
    | param name =>
      let src := env name
      let next := if src = dst then current else initial src
      have source : s src = (shape src).cell next := by
        unfold next
        split
        · rename_i eq
          rw [eq]
          exact target
        · exact sources name (by simp) (by assumption)
      have first := assign_one h target source
      have later := ih next (put_here s dst ((shape dst).cell next)) (by
        intro id found diff
        rw [put_other _ _ diff]
        exact tail id found diff)
      simp only [collapse] at later
      simp only [List.map_cons, objectAssign, Input.value, predict]
      exact bind_ok first later

def Input.elsewhere (env : Env) (dst : Ref) : Input → Option Ref
  | .param id => if env id = dst then none else some (env id)
  | _ => none

-- A value-level postcondition independent of the execution algorithm.
-- The last source distinct from the destination wins. If there is none,
-- the destination retains both original values.
def lastValues (env : Env) (initial : Ref → Values) (dst : Ref) (start : Values)
    (inputs : List Input) : Values :=
  let latest := (inputs.filterMap (Input.elsewhere env dst)).getLast?
  (latest.map initial).getD start

theorem prediction_values (env : Env) (shape : Ref → Layout) (initial : Ref → Values)
    (dst : Ref) (current : Values) (inputs : List Input) :
    (predict env shape initial dst current inputs).values =
      lastValues env initial dst current inputs := by
  induction inputs generalizing current with
  | nil => rfl
  | cons input rest ih =>
    cases input with
    | null | undef => exact ih _
    | param name =>
      simp only [predict, ih, lastValues, List.filterMap_cons, Input.elsewhere]
      split
      · rfl
      · cases rest.filterMap (Input.elsewhere env dst) <;> rfl

def Admitted (f : File) (env : Env) (shape : Ref → Layout) (initial : Ref → Values) (s : Heap) :=
  let dst := env f.target
  s dst = (shape dst).cell (initial dst) ∧
  ∀ id, .param id ∈ f.sources → env id ≠ dst →
    s (env id) = (shape (env id)).cell (initial (env id))

def File.outcome (f : File) (env : Env) (shape : Ref → Layout) (initial : Ref → Values) (s : Heap) :
    Finish Val :=
  let dst := env f.target
  let final := lastValues env initial dst (initial dst) f.sources
  let expected := predict env shape initial dst (initial dst) f.sources
  ⟨put s dst ((shape dst).cell final), .ok (.ref dst), expected.events⟩

variable {env : Env} {shape : Ref → Layout} {initial : Ref → Values}

theorem File.correct (h : Hooks) (ok : Admitted f env shape initial s) :
    f.invoke (ordinary h 1) env s = some (f.outcome env shape initial s) := by
  have result := assign_many h env shape initial f.sources (initial (env f.target)) ok.1 ok.2
  simpa only [File.invoke, File.outcome, prediction_values] using result

theorem File.frame {other : Ref} (different : other ≠ env f.target) :
    (f.outcome env shape initial s).heap other = s other := by
  exact put_other _ _ different

theorem File.values :
    let dst := env f.target
    let final := lastValues env initial dst (initial dst) f.sources
    let target := (f.outcome env shape initial s).heap dst
    target.own x = some (data final.1 (shape dst).configX) ∧
    target.own y = some (data final.2 (shape dst).configY) ∧
    target.ownKeys = (shape dst).keys ∧ target.proto = (shape dst).proto ∧
    target.extensible = (shape dst).extensible ∧ target.privates = (shape dst).privates := by
  simp [File.outcome, Layout.x, Layout.y, Layout.own_keys]
  exact ⟨rfl, rfl, rfl⟩

theorem Corresponds.call (matched : Corresponds ts js f) (m : Methods) (env : Env) :
    runFile (readTS ts) f.name m env = f.invoke m env ∧
    runFile (readJS js) f.name m env = f.invoke m env := by
  rw [matched.1, matched.2]
  simp [runFile]

theorem Corresponds.private_name (matched : Corresponds ts js f) {name : Ident}
    (hidden : name ≠ f.name) (m : Methods) (env : Env) :
    runFile (readTS ts) name m env = unsupported ∧ runFile (readJS js) name m env = unsupported := by
  rw [matched.1, matched.2]
  simp [runFile, Ne.symm hidden]

-- The identity result needs no descriptor assumptions, even for proxies.
theorem Corresponds.returns (matched : Corresponds ts js f) {m : Methods} {out : Heap}
    {result : Val} {trace : List Event}
    (ran : runFile (readJS js) f.name m env s = some ⟨out, .ok result, trace⟩) :
    result = .ref (env f.target) := by
  rw [(matched.call _ _).2] at ran
  exact returns_target ran

theorem Corresponds.total (matched : Corresponds ts js f) (h : Hooks)
    (ok : Admitted f env shape initial s) :
    runFile (readTS ts) f.name (ordinary h 1) env s = some (f.outcome env shape initial s) ∧
    runFile (readJS js) f.name (ordinary h 1) env s = some (f.outcome env shape initial s) := by
  rw [(matched.call _ _).1, (matched.call _ _).2]
  exact ⟨File.correct h ok, File.correct h ok⟩

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ f, Corresponds ts js f ∧
    ∀ (h : Hooks) (env : Env) (shape : Ref → Layout) (initial : Ref → Values) (s : Heap),
      Admitted f env shape initial s →
      runFile (readTS ts) f.name (ordinary h 1) env s = some (f.outcome env shape initial s) ∧
      runFile (readJS js) f.name (ordinary h 1) env s = some (f.outcome env shape initial s)

theorem Corresponds.correct (matched : Corresponds ts js f) : ProgramCorrect ts js :=
  ⟨f, matched, fun h _ _ _ _ ok => matched.total h ok⟩

def readPair (ts js : List Nat) : Option File :=
  match readTS ts, readJS js with
  | some left, some right => if left = right then some left else none
  | _, _ => none

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  unfold readPair Corresponds
  cases readTS ts with
  | none => simp
  | some a =>
    cases readJS js with
    | none => simp
    | some b =>
      by_cases eq : a = b
      · subst b
        simp
      · simp [eq]
        rintro rfl rfl
        exact eq rfl

theorem program_iff : (readPair ts js).isSome = true ↔ ProgramCorrect ts js := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨_, hit⟩
    exact (readPair_iff.mp hit).correct
  · rintro ⟨f, matched, _⟩
    exact ⟨f, readPair_iff.mpr matched⟩

end ECMA.Objects.Assign
