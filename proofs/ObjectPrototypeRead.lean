import ObjectPrototype
import EffectRead

/- A closed module invokes the intrinsic setPrototypeOf operations.
   Reserving Object, Reflect and undefined prevents source-level
   shadowing. The realm is assumed to provide the original intrinsics.
   The exported Object variant reads value only after a successful
   update. The Reflect variant returns the success flag directly. -/
namespace ECMA.Objects.Prototypes
open Source

inductive Mode where
  | read | reflect
  deriving DecidableEq

structure Decl where
  name : Ident
  item : Ident
  parent : Ident
  mode : Mode
  deriving DecidableEq

structure File where
  first : Decl
  rest : List Decl
  deriving DecidableEq

def File.all (f : File) := f.first :: f.rest

namespace Reader

private def binding (id : Ident) : Bool :=
  Effect.Reader.binding id && id != letters "Reflect" && id != letters "Object"

private def cell : List Item → Option (List Item)
  | .word kw :: .word name :: .group 123 [.word field, .punct 63, .punct 58, .word ty,
      .punct 59] :: tail => do
    _root_.guard (kw == letters "interface" && name == letters "Cell" &&
      field == letters "value" && ty == letters "bigint")
    some tail
  | _ => none

private def args (typed : Bool) (params : List Item) : Option (Ident × Ident) := do
  let names ← if typed then do
      let [.word item, .punct 58, .word t, .punct 44, .word parent, .punct 58, .word p,
        .punct 124, .word nullWord] := params | none
      _root_.guard (t == letters "Cell" && p == t && nullWord == letters "null")
      some (item, parent)
    else do
      let [.word item, .punct 44, .word parent] := params | none
      some (item, parent)
  _root_.guard (binding names.1 && binding names.2 && names.1 != names.2)
  some names

private def command (item parent : Ident) (body : List Item) : Option Mode := do
  let direct := body.head?.any (Item.named "return")
  let .word owner :: .punct 46 :: .word method ::
      .group 40 [.word dst, .punct 44, .word candidate] :: .punct 59 :: rest :=
    if direct then body.drop 1 else body | none
  _root_.guard (method == letters "setPrototypeOf" && dst == item && parent == candidate)
  if direct then
    _root_.guard (owner == letters "Reflect" && rest.isEmpty)
    return .reflect
  let [.word ret, .word obj, .punct 46, .word key, .punct 59] := rest | none
  _root_.guard (owner == letters "Object" && ret == letters "return" &&
    obj == item && key == letters "value")
  some .read

private def functions (typed : Bool) : Nat → List Item → Option (List Decl)
  | _, [] => some []
  | fuel + 1, .word pub :: .word fn :: .word name :: .group 40 raw :: rest => do
    _root_.guard (pub == letters "export" && fn == letters "function" && binding name)
    let (item, parent) ← args typed raw
    let (annotation, more) := rest.span fun t => match t with | .group 123 _ => false | _ => true
    let .group 123 body :: tail := more | none
    let mode ← command item parent body
    if typed then
      match mode, annotation with
      | .reflect, [.punct 58, .word t] => _root_.guard (t == letters "boolean")
      | .read, [.punct 58, .word t, .punct 124, .word u] =>
        _root_.guard (t == letters "bigint" && u == letters "undefined")
      | _, _ => none
    else _root_.guard annotation.isEmpty
    some (⟨name, item, parent, mode⟩ :: (← functions typed fuel tail))
  | _, _ => none

private def decode (typed : Bool) (text : List Nat) : Option File := do
  _root_.guard (text.all fun c => c < 128 && ![34,35,39,47,92,96].contains c)
  let tokens ← lex text
  let raw ← group [] [] tokens
  let body ← if typed then cell raw else some raw
  let f :: fs ← functions typed text.length body | none
  some ⟨f,fs⟩

def read (typed : Bool) (text : List Nat) : Option File := do
  let f ← decode typed text
  if (f.all.map Decl.name).Nodup then some f else none

theorem no_duplicates {typed : Bool} {text : List Nat} {file : File}
    (found : read typed text = some file) : (file.all.map Decl.name).Nodup := by
  obtain ⟨f, _, hit⟩ := Option.bind_eq_some_iff.mp found
  split at hit
  · cases hit
    assumption
  contradiction

end Reader

def readTS := Reader.read true
def readJS := Reader.read false

def Corresponds (ts js : List Nat) (f : File) := readTS ts = some f ∧ readJS js = some f

def key : Key := .str [118,97,108,117,101] -- value

def Mode.invoke (m : Mode) (h : Hooks) (fuel : Nat) (x : Ref) (p : Option Ref) : Action Val :=
  match m with
  | .reflect => do return .bool (← ordinarySetPrototypeOf fuel x p)
  | .read => do
    let _ ← objectSetPrototypeOf fuel x p
    ordinaryGet h (fuel + 1) x key (.ref x)

def runFile (reading : Option File) (name : Ident) (h : Hooks) (fuel : Nat)
    (x : Ref) (p : Option Ref) : Action Val :=
  match reading.bind (fun f => f.all.find? (fun d => d.name == name)) with
  | some decl => decl.mode.invoke h fuel x p
  | none => unsupported

-- The length witness covers the candidate chain only. No global depth
-- cap is required. It includes every visited object but excludes null.
inductive Depth (s : Heap) : Option Ref → Nat → Prop where
  | root : Depth s none 0
  | next (tail : Depth s (s i).proto n) : Depth s (some i) (n + 1)

variable {s t : Heap} {p : Option Ref} {x : Ref} {n fuel : Nat}

theorem Depth.checked (path : Depth s p n) (enough : n ≤ fuel) (x : Ref) :
    ∃ ok, safeParent s x fuel p = some ok := by
  induction path generalizing fuel with
  | root => exact ⟨true, by cases fuel <;> rfl⟩
  | @next i n _ ih =>
    cases fuel with
    | zero => contradiction
    | succ m =>
      rw [safeParent]
      split
      · exact ⟨false, rfl⟩
      · exact ih (Nat.le_of_succ_le_succ enough)

theorem Depth.reparented (path : Depth s p n) (clear : ¬Reach s x p) :
    Depth (reparent s x p) p n := by
  -- Generalize the installed prototype to preserve the induction hypothesis.
  suffices ∀ q, Depth (reparent s x q) p n from this p
  induction path with
  | root => exact fun _ => .root
  | @next i n _ ih =>
    have ne : i ≠ x := by rintro rfl; exact clear .here
    intro q
    apply Depth.next
    rw [parent_other ne]
    exact ih (fun hit => clear (.step hit)) q

theorem Depth.lookup (path : Depth s (some x) n) (k : Key) :
    ∃ count desc, count ≤ n ∧ Resolves s k x count desc := by
  induction n generalizing x with
  | zero => cases path
  | succ n ih =>
    cases own : (s x).own k with
    | some d => exact ⟨_, _, Nat.succ_le_succ (Nat.zero_le n), .own own⟩
    | none =>
      cases parent : (s x).proto with
      | none => exact ⟨_, _, Nat.succ_le_succ (Nat.zero_le n), .missing own parent⟩
      | some y =>
        cases path with
        | next tail =>
          rw [parent] at tail
          obtain ⟨count, desc, bound, found⟩ := ih tail
          exact ⟨_, _, Nat.succ_le_succ bound, .parent own parent found⟩

-- Independent specification of the requested change. In particular,
-- a non-extensible object may keep the same prototype.
inductive Change (s : Heap) (x : Ref) (p : Option Ref) : Heap → Bool → List Event → Prop where
  | same (equal : (s x).proto = p) : Change s x p s true []
  | locked (different : (s x).proto ≠ p) (closed : (s x).extensible = false) :
      Change s x p s false []
  | cycle (different : (s x).proto ≠ p) (openObj : (s x).extensible) (loop : Reach s x p) :
      Change s x p s false []
  | moved (different : (s x).proto ≠ p) (openObj : (s x).extensible) (safe : ¬Reach s x p) :
      Change s x p (reparent s x p) true [.prototype x p]

variable {ok : Bool} {events : List Event}

theorem decide_change (s : Heap) (x : Ref) (p : Option Ref) :
    ∃ t ok events, Change s x p t ok events := by
  by_cases same : (s x).proto = p
  · exact ⟨_, _, _, .same same⟩
  cases state : (s x).extensible
  · exact ⟨_, _, _, .locked same state⟩
  by_cases loop : Reach s x p
  · exact ⟨_, _, _, .cycle same state loop⟩
  · exact ⟨_, _, _, .moved same state loop⟩

theorem Change.run (c : Change s x p t ok events) (path : Depth s p n) (enough : n ≤ fuel) :
    ordinarySetPrototypeOf fuel x p s = some ⟨t, .ok ok, events⟩ := by
  obtain ⟨answer, checked⟩ := path.checked enough x
  cases c with
  | same eq => exact same_parent eq
  | locked diff closed => exact locked_parent diff closed
  | cycle diff _ loop =>
    cases answer
    · exact cycle_denied diff checked
    · exact (safe_clear checked loop).elim
  | moved diff extensible safe =>
    cases answer
    · exact (safe (unsafe_reaches checked)).elim
    · exact parent_changed diff extensible checked

theorem Change.chain (c : Change s x p t true events) (path : Depth s p n) :
    Depth t (some x) (n+1) := by
  cases c with
  | same eq => apply Depth.next; rw [eq]; exact path
  | moved _ _ safe => apply Depth.next; rw [parent_here]; exact path.reparented safe

-- The frame applies immediately after the update, before a getter can
-- run arbitrary code in the resulting heap.
theorem Change.frame (c : Change s x p t ok events) (valid : Acyclic s) :
    Acyclic t ∧ (∀ y, (t y).props = (s y).props ∧ (t y).privates = (s y).privates ∧
      (t y).extensible = (s y).extensible) ∧ ∀ y, y ≠ x → t y = s y := by
  cases c with
  | same | locked | cycle => exact ⟨valid, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  | moved _ _ clear =>
    refine ⟨valid.reparent clear, ?_, fun _ ne => parent_other ne⟩
    intro y
    by_cases same : y = x <;> simp [reparent, put, same]

theorem Change.object_ok (c : Change s x p t true events) (path : Depth s p n)
    (enough : n ≤ fuel) :
    objectSetPrototypeOf fuel x p s = some ⟨t, .ok (.ref x), events⟩ := by
  have strict : requireSet (ordinarySetPrototypeOf fuel x p) s = some ⟨t, .ok (), events⟩ := by
    have result := bind_ok (next := fun b => if b then ret () else typeError)
      (ys := []) (u := t) (r := .ok ()) (c.run path enough) rfl
    rw [List.append_nil] at result
    exact result
  have result := bind_ok (next := fun _ => ret (Val.ref x)) (ys := []) (u := t)
    (r := .ok (.ref x)) strict rfl
  rw [List.append_nil] at result
  exact result

theorem Change.object_denied (c : Change s x p t false events) (path : Depth s p n)
    (enough : n ≤ fuel) :
    objectSetPrototypeOf fuel x p s = some ⟨t, .error (.error .typeError), events⟩ := by
  have strict : requireSet (ordinarySetPrototypeOf fuel x p) s =
      some ⟨t, .error (.error .typeError), events⟩ := by
    have result := bind_ok (next := fun b => if b then ret () else typeError)
      (ys := []) (u := t) (r := .error (.error .typeError)) (c.run path enough) rfl
    rw [List.append_nil] at result
    exact result
  exact bind_error strict _

-- An executable hook is required only for a getter actually selected
-- after a successful Object update. It may return or throw, with effects.
def Supported (m : Mode) (h : Hooks) (s : Heap) (x : Ref) (p : Option Ref) : Prop :=
  m = .read → ∀ t events count getter setter enumerable configurable,
    Change s x p t true events →
    Resolves t key x count (some ⟨.accessor (some getter) setter, enumerable, configurable⟩) →
    ∃ result, h getter (.ref x) [] t = some result

inductive Observation (h : Hooks) (s : Heap) (x : Ref) (p : Option Ref) :
    Mode → Finish Val → Prop where
  | reflect {t : Heap} {ok : Bool} {events : List Event} (change : Change s x p t ok events) :
      Observation h s x p .reflect ⟨t, .ok (.bool ok), events⟩
  | denied {t : Heap} {events : List Event} (change : Change s x p t false events) :
      Observation h s x p .read ⟨t, .error (.error .typeError), events⟩
  | read {t : Heap} {events : List Event} {count : Nat} {desc : Option Descriptor}
      {u : Heap} {result : Except Abrupt Val} {effects : List Event}
      (change : Change s x p t true events) (lookup : Resolves t key x count desc)
      (reply : readDescriptor h (.ref x) desc t = some ⟨u, result, effects⟩) :
      Observation h s x p .read ⟨u, result, events ++ effects⟩

variable {h : Hooks} {m : Mode} {out : Finish Val} {count : Nat}

theorem Observation.getter {fn : Ref} {setter : Option Ref} {enumerable configurable : Bool}
    {u : Heap} {result : Except Abrupt Val} {effects : List Event}
    (change : Change s x p t true events)
    (lookup : Resolves t key x count
      (some ⟨.accessor (some fn) setter, enumerable, configurable⟩))
    (reply : h fn (.ref x) [] t = some ⟨u, result, effects⟩) :
    Observation h s x p .read ⟨u, result, events ++ .call fn (.ref x) [] :: effects⟩ :=
  .read change lookup (call_result reply)

theorem Observation.data {v : Val} {writable enumerable configurable : Bool}
    (change : Change s x p t true events)
    (lookup : Resolves t key x count (some ⟨.data v writable, enumerable, configurable⟩)) :
    Observation h s x p .read ⟨t, .ok v, events⟩ := by
  have result := Observation.read (h := h) (u := t) (result := .ok v) (effects := [])
    change lookup rfl
  rwa [List.append_nil] at result

theorem Observation.missing (change : Change s x p t true events)
    (lookup : Resolves t key x count none) :
    Observation h s x p .read ⟨t, .ok .undef, events⟩ := by
  have result := Observation.read (h := h) (u := t) (result := .ok .undef) (effects := [])
    change lookup rfl
  rwa [List.append_nil] at result

private theorem read_total (ready : Supported .read h s x p)
    (change : Change s x p t true events) {desc : Option Descriptor}
    (lookup : Resolves t key x count desc) :
    ∃ reply, readDescriptor h (.ref x) desc t = some reply := by
  cases desc with
  | none => exact ⟨_, rfl⟩
  | some desc =>
    obtain ⟨kind, enumerable, configurable⟩ := desc
    cases kind with
    | data => exact ⟨_, rfl⟩
    | accessor getter setter =>
      cases getter with
      | none => exact ⟨_, rfl⟩
      | some fn =>
        obtain ⟨⟨u, result, trace⟩, ran⟩ := ready rfl _ _ _ _ _ _ _ change lookup
        exact ⟨_, call_result ran⟩

theorem observe (path : Depth s p n) (ready : Supported m h s x p) :
    ∃ out, Observation h s x p m out := by
  obtain ⟨t, accepted, events, change⟩ := decide_change s x p
  cases m with
  | reflect => exact ⟨_, .reflect change⟩
  | read =>
    cases accepted with
    | false => exact ⟨_, .denied change⟩
    | true =>
      obtain ⟨_, _, _, lookup⟩ := (change.chain path).lookup key
      obtain ⟨⟨u, result, effects⟩, reply⟩ := read_total ready change lookup
      exact ⟨_, .read change lookup reply⟩

-- Every larger traversal budget produces exactly the same observation.
theorem Observation.run (observed : Observation h s x p m out)
    (path : Depth s p n) (enough : n ≤ fuel) :
    m.invoke h fuel x p s = some out := by
  cases observed with
  | @reflect t ok events change =>
    have result := bind_ok (next := fun b => ret (Val.bool b)) (ys := []) (u := t)
      (r := .ok (.bool ok)) (change.run path enough) rfl
    rw [List.append_nil] at result
    exact result
  | denied change => exact bind_error (change.object_denied path enough) _
  | @read t events count desc u result effects change lookup reply =>
    obtain ⟨_, _, bound, found⟩ := (change.chain path).lookup key
    have limit : count ≤ fuel + 1 := by
      rw [(lookup.unique found).1]
      exact Nat.le_trans bound (Nat.succ_le_succ enough)
    have read : ordinaryGet h (fuel + 1) x key (.ref x) t = some ⟨u, result, effects⟩ := by
      rw [← Nat.add_sub_of_le limit, lookup.get]
      exact reply
    exact bind_ok (change.object_ok path enough) read

theorem Observation.unique {other : Finish Val} (path : Depth s p n)
    (left : Observation h s x p m out) (right : Observation h s x p m other) :
    out = other := by
  exact Option.some.inj ((left.run path (Nat.le_refl _)).symm.trans (right.run path (Nat.le_refl _)))

theorem rejected (h : Hooks) (change : Change s x p s false []) (path : Depth s p n)
    (enough : n ≤ fuel) :
    Mode.reflect.invoke h fuel x p s = some ⟨s, .ok (.bool false), []⟩ ∧
    Mode.read.invoke h fuel x p s = some ⟨s, .error (.error .typeError), []⟩ :=
  ⟨(Observation.reflect change).run path enough, (Observation.denied change).run path enough⟩

private theorem named {decl : Decl} {ds : List Decl} (distinct : (ds.map Decl.name).Nodup)
    (member : decl ∈ ds) :
    ds.find? (fun d => d.name == decl.name) = some decl := by
  induction ds with
  | nil => contradiction
  | cons head tail ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp member with eq | rest
    · subst head
      simp
    · have different : head.name ≠ decl.name := by
        intro same
        exact distinct.1 (List.mem_map.mpr ⟨decl, rest, same.symm⟩)
      simp [different, ih distinct.2 rest]

variable {ts js : List Nat} {file : File} {decl : Decl}

theorem Corresponds.run_eq (matched : Corresponds ts js file) (name : Ident) (h : Hooks)
    (fuel : Nat) (x : Ref) (p : Option Ref) :
    runFile (readTS ts) name h fuel x p = runFile (readJS js) name h fuel x p := by
  rw [matched.1, matched.2]

theorem Corresponds.execute (matched : Corresponds ts js file) (member : decl ∈ file.all)
    (observed : Observation h s x p decl.mode out) (path : Depth s p n) (enough : n ≤ fuel) :
    runFile (readTS ts) decl.name h fuel x p s = some out ∧
    runFile (readJS js) decl.name h fuel x p s = some out := by
  have found := named (Reader.no_duplicates matched.1) member
  rw [matched.1, matched.2]
  simp [runFile, found, observed.run path enough]

theorem Corresponds.total (matched : Corresponds ts js file) (member : decl ∈ file.all)
    (path : Depth s p n) (ready : Supported decl.mode h s x p) :
    ∃ answer, Observation h s x p decl.mode answer ∧ ∀ budget ≥ n,
      runFile (readTS ts) decl.name h budget x p s = some answer ∧
      runFile (readJS js) decl.name h budget x p s = some answer := by
  obtain ⟨answer, observed⟩ := observe path ready
  exact ⟨answer, observed, fun _ enough => matched.execute member observed path enough⟩

def ProgramCorrect (ts js : List Nat) : Prop :=
  ∃ file, Corresponds ts js file ∧ ∀ decl ∈ file.all,
    ∀ (s : Heap) (x : Ref) (p : Option Ref) (n : Nat) (h : Hooks),
      Depth s p n → Supported decl.mode h s x p →
      ∃ answer, Observation h s x p decl.mode answer ∧ ∀ budget ≥ n,
        runFile (readTS ts) decl.name h budget x p s = some answer ∧
        runFile (readJS js) decl.name h budget x p s = some answer

theorem Corresponds.correct (matched : Corresponds ts js file) : ProgramCorrect ts js :=
  ⟨file, matched, fun _ member _ _ _ _ _ path ready => matched.total member path ready⟩

variable {f : File}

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

-- Optional value-level guarantee. TS annotations alone do not establish
-- the run-time type of an inherited property or a getter's result.
def MaybeBig : Val → Prop
  | .prim .undef | .prim (.big _) => True
  | _ => False

def Cells (s : Heap) : Prop := ∀ i v w e c,
  (s i).own key = some ⟨.data v w,e,c⟩ → MaybeBig v

def GetterValues (h : Hooks) : Prop := ∀ fn self s t v events,
  h fn (.ref self) [] s = some ⟨t, .ok v, events⟩ → MaybeBig v

def Mode.typed : Mode → Except Abrupt Val → Prop
  | .reflect, .ok (.prim (.bool _)) => True
  | .reflect, _ => False
  | .read, .error _ => True
  | .read, .ok v => MaybeBig v

private theorem cells_after (cells : Cells s) (change : Change s x p t ok events) : Cells t := by
  cases change with
  | same | cycle | locked => exact cells
  | moved =>
    intro i v w e c hit
    apply cells i v w e c
    by_cases eq : i = x
    · subst i
      simpa [reparent, Obj.own] using hit
    · rwa [parent_other eq] at hit

private theorem selected {k : Key} {d : Descriptor}
    (route : Resolves t k x count (some d)) : ∃ owner, (t owner).own k = some d := by
  generalize eq : some d = desc at route
  induction route with
  | own hit => cases eq; exact ⟨_, hit⟩
  | missing => contradiction
  | parent _ _ _ ih => exact ih eq

theorem Observation.typed (observed : Observation h s x p m out)
    (cells : Cells s) (getters : GetterValues h) : m.typed out.result := by
  cases observed with
  | reflect | denied => trivial
  | @read t events count desc u result effects change route reply =>
    cases desc with
    | none => cases reply; trivial
    | some d =>
      obtain ⟨owner, hit⟩ := selected route
      obtain ⟨kind, enumerable, configurable⟩ := d
      cases kind with
      | data v w =>
        cases reply
        exact cells_after cells change owner v w enumerable configurable hit
      | accessor getter setter =>
        cases getter with
        | none => cases reply; trivial
        | some fn =>
          change call h fn (.ref x) [] t = _ at reply
          cases body : h fn (.ref x) [] t with
          | none =>
            change bindAction (emit (.call fn (.ref x) [])) (fun _ => h fn (.ref x) []) t = _ at reply
            simp [bindAction, emit, body] at reply
          | some answer =>
            obtain ⟨heap, completion, trace⟩ := answer
            rw [call_result body] at reply
            cases reply
            cases result with
            | error => trivial
            | ok v => exact getters fn x t u v trace body

end ECMA.Objects.Prototypes
