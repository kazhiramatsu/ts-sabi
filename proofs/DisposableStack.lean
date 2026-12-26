import ResourceDispose

/- ECMA-262 draft §§27.3–4. A handle is identified by its object
   reference, and its brand by the appropriate internal state slot.
   A pending stack owns its entries. Move transfers ownership to a
   fresh object. Disposal marks the handle before exposing any callback.
   The runtime supplies fresh object and callback references. A failed
   freshness check is unsupported, never a JavaScript exception. -/
namespace ECMA.DisposableStacks
open Objects
open Resources (Hint Method Binding Entry)

inductive Callback (α : Type) where
  | method (code : α)
  | adopt (value : Val) (code : α)
  | defer (code : α)

abbrev Entries (α : Type) := Resources.Stack (Callback α)
abbrev Registered (α : Type) := Binding (Callback α)

-- For defer and adopt the stored reference is an internal registration
-- key. The actual callback receives undefined as this. Adopt's built-in
-- closure supplies the single captured value.
def receiver (b : Registered α) : Val :=
  match b.code with
  | .method _ => .ref b.receiver
  | _ => .undef

def arguments (b : Registered α) : List Val :=
  match b.code with
  | .adopt v _ => [v]
  | _ => []

def call (hooks : Hooks) (b : Registered α) :=
  Objects.call hooks b.method (receiver b) (arguments b)

structure Cell (α : Type) where
  mode : Hint
  owned : Option (Entries α)

abbrev Store (α : Type) := Ref → Option (Cell α)
def empty : Store α := fun _ => none
def put (s : Store α) (r : Ref) (c : Cell α) : Store α :=
  fun q => if q = r then some c else s q

@[simp] theorem put_same (s : Store α) (r : Ref) (c : Cell α) : put s r c r = some c := by
  simp [put]

@[simp] theorem put_other (s : Store α) (r : Ref) (c : Cell α) {q : Ref} (ne : q ≠ r) :
    put s r c q = s q := by simp [put,ne]

def create (s : Store α) (mode : Hint) (r : Ref) : Option (Store α) := do
  _root_.guard (s r).isNone
  return put s r ⟨mode,some []⟩

def slot (s : Store α) (mode : Hint) (r : Ref) : Except Abrupt (Option (Entries α)) := do
  let some c := s r | throw (.error .typeError)
  if c.mode = mode then return c.owned
  throw (.error .typeError)

def disposed (s : Store α) (mode : Hint) (r : Ref) : Except Abrupt Bool := do
  let owner ← slot s mode r
  return owner.isNone

def pending (s : Store α) (mode : Hint) (r : Ref) : Except Abrupt (Entries α) := do
  let some stack ← slot s mode r | throw (.error .referenceError)
  return stack

-- GetMethod may read ordinary objects, invoke accessors and proxies,
-- or throw. This operation does not model stack mutation by a getter.
def useResource (s : Store α) (mode : Hint) (r : Ref) (symbols : Resources.Symbols)
    (d : Proxy.Dispatch) (code : Ref → α) (value : Val) : Action (Store α × Val) :=
  match pending s mode r with
  | .error e => abrupt e
  | .ok entries => do
    let added ← Resources.acquire symbols d (fun f => .method (code f)) mode value entries
    ret (put s r ⟨mode,some added⟩,value)

def cleanupKind : Hint → Method
  | .sync => .sync
  | .async => .async

def register (s : Store α) (mode : Hint) (r : Ref) (callable : Ref → Bool)
    (code : Ref → Callback α) (fn result : Val) : Except Abrupt (Store α × Val) := do
  let entries ← pending s mode r
  let .ref f := fn | throw (.error .typeError)
  if !callable f then throw (.error .typeError)
  let b : Registered α := ⟨f,f,cleanupKind mode,code f⟩
  return (put s r ⟨mode,some (.resource b :: entries)⟩,result)

def adopt (s : Store α) (mode : Hint) (r : Ref) (callable : Ref → Bool) (code : Ref → α)
    (value fn : Val) :=
  register s mode r callable (fun f => .adopt value (code f)) fn value

def defer (s : Store α) (mode : Hint) (r : Ref) (callable : Ref → Bool) (code : Ref → α)
    (fn : Val) :=
  register s mode r callable (fun f => .defer (code f)) fn .undef

def moved (s : Store α) (mode : Hint) (r fresh : Ref) (entries : Entries α) :=
  put (put s r ⟨mode,none⟩) fresh ⟨mode,some entries⟩

def move (s : Store α) (mode : Hint) (r fresh : Ref) :
    Option (Except Abrupt (Store α × Val)) :=
  match pending s mode r with
  | .error e => some (.error e)
  | .ok entries => do
    _root_.guard (s fresh).isNone
    return .ok (moved s mode r fresh entries,.ref fresh)

-- This transition precedes the first call, and therefore also any
-- reentrant access. A repeated dispose sees no resources to release.
def beginDispose (s : Store α) (mode : Hint) (r : Ref) :
    Except Abrupt (Store α × Entries α) := do
  let some entries ← slot s mode r | return (s,[])
  return (put s r ⟨mode,none⟩,entries)

def dispose (s : Store α) (mode : Hint) (r : Ref)
    (callbacks : Store α → Resources.Handlers (Callback α) σ) (state : σ) :
    Except Abrupt (Store α × Resources.Disposal σ Unit) := do
  let (marked,entries) ← beginDispose s mode r
  return (marked,Resources.dispose (callbacks marked) entries state (.ok ()))

end ECMA.DisposableStacks
