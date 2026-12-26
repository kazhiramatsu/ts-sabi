import EffectHeap

/- A whole module with one public operation on two cells and one private
   predicate. The first predicate argument is identity equality. The next
   five are the amount, the two old balances and the two new balances.
   Both files must supply their own bindings, actions and predicate. -/
namespace ECMA.Effect.Heap
open Primitive Source

inductive Change where
  | addLeft | subLeft | addRight | subRight
  deriving DecidableEq, Repr

structure File where
  name : Ident
  left : Ident
  right : Ident
  amount : Ident
  code : List Change
  postArgs : List Ident
  post : Expr

namespace Reader

-- Restrict source spelling to unescaped ASCII. A space or comment
-- between the sign and '=' must not turn separate tokens into += or -=.
private def clean : List Token → Bool
  | [] => true
  | .gap :: .punct 61 :: _ => false
  | .word w :: ts =>
    let decimal := w == letters "0n" ||
      (w.head? != some 48 && w.getLast? == some 110 && w.dropLast.all decimalDigit)
    (!numberHead w || decimal) && clean ts
  | _ :: ts => clean ts

private def cell : List Item → Option (List Item)
  | .word kw :: .word name :: .group 123
      [.word field, .punct 58, .word ty, .punct 59] :: rest => do
    _root_.guard (kw == letters "interface" && name == letters "Cell" &&
      field == letters "balance" && ty == letters "bigint")
    some rest
  | _ => none

private def params (typed : Bool) (types : List String) (raw : List Item) :
    Option (List Ident) := do
  let parts := raw.splitOnP (Item.atCode 44)
  _root_.guard (parts.length == types.length)
  let names ← (parts.zip types).mapM fun (part, expected) => do
    let .word x :: rest := part | none
    _root_.guard (Effect.Reader.binding x)
    if typed then
      let [.punct 58, .word ty] := rest | none
      _root_.guard (ty == letters expected)
    else _root_.guard rest.isEmpty
    return x
  _root_.guard names.Nodup
  some names

private structure Function where
  name : Ident
  args : List Ident
  body : List Item

private def fn (typed : Bool) (types : List String) (result : String)
    (items : List Item) : Option (Function × List Item) := do
  let .word kw :: .word name :: .group 40 raw :: rest := items | none
  _root_.guard (kw == letters "function" && Effect.Reader.binding name)
  let args ← params typed types raw
  let rest ← if typed then do
      let .punct 58 :: .word ty :: remaining := rest | none
      _root_.guard (ty == letters result)
      some remaining
    else some rest
  let .group 123 body :: tail := rest | none
  some (⟨name, args, body⟩, tail)

private def actions (left right amount : Ident) : List Item → Option (List Change)
  | [] => some []
  | .word base :: .punct 46 :: .word field :: .punct op :: .punct 61 ::
      .word rhs :: .punct 59 :: ts => do
    _root_.guard (field == letters "balance" && rhs == amount)
    _root_.guard (base == left || base == right)
    let step ← match op with
      | 43 => some (if base == left then Change.addLeft else .addRight)
      | 45 => some (if base == left then Change.subLeft else .subRight)
      | _ => none
    some (step :: (← actions left right amount ts))
  | _ => none

private inductive ScalarType where
  | int | bool
  deriving DecidableEq

-- Keep the predicate read-only and closed over its six scalar arguments.
-- No object method, property, assignment or call is an accepted formula.
private def formula (same : Ident) (ints : List Ident) :
    Scalar.Expr → Option (ScalarType × Expr)
  | .bool b => some (.bool, .lit (.bool b))
  | .big n => some (.int, .lit (.big n))
  | .var x => do
    if x == same then return (.bool, .var x)
    _root_.guard (ints.contains x)
    return (.int, .var x)
  | .grouped e => formula same ints e
  | .binary op a b => do
    let (ka, l) ← formula same ints a
    let (kb, r) ← formula same ints b
    _root_.guard (ka == kb)
    let k ← match op with
      | .add | .sub => do _root_.guard (ka == .int); some ScalarType.int
      | .eq | .ne => some .bool
      | .andOp | .orOp => do _root_.guard (ka == .bool); some .bool
      | _ => none
    some (k, .bin op l r)
  | .branch c y n => do
    let (.bool, test) ← formula same ints c | none
    let (ky, yes) ← formula same ints y
    let (kn, no) ← formula same ints n
    _root_.guard (ky == kn)
    some (ky, .cond test yes no)
  | _ => none

def read (typed : Bool) (text : Ident) : Option File := do
  _root_.guard (text.all (fun c => c < 128 && c != 92))
  let tokens ← lex text
  _root_.guard (clean tokens)
  let raw ← group [] [] tokens
  let .word pub :: items ← if typed then cell raw else some raw | none
  _root_.guard (pub == letters "export")
  let (main, tail) ← fn typed ["Cell", "Cell", "bigint"] "void" items
  let [l, r, n] := main.args | none
  _root_.guard (!specName main.name)
  let code ← actions l r n main.body
  _root_.guard (!code.isEmpty)
  let (post, []) ← fn typed ["boolean", "bigint", "bigint", "bigint", "bigint", "bigint"]
    "boolean" tail | none
  _root_.guard (post.name == main.name ++ ensures)
  let same :: ints := post.args | none
  let .word ret :: values := post.body | none
  _root_.guard (ret == letters "return")
  let (term, [.punct 59]) ← Scalar.parse text.length 1 values | none
  let (.bool, expr) ← formula same ints term | none
  some ⟨main.name, l, r, n, code, post.args, expr⟩

end Reader

def readTS (text : Ident) := Reader.read true text
def readJS (text : Ident) := Reader.read false text

def Corresponds (ts js : Ident) (f : File) :=
  readTS ts = some f ∧ readJS js = some f

def balance (base : Location) : Ref := ⟨base, letters "balance"⟩

def Change.target (l r : Location) : Change → Ref
  | .addLeft | .subLeft => balance l
  | .addRight | .subRight => balance r

def Change.op : Change → Scalar.Binary
  | .addLeft | .addRight => .add
  | .subLeft | .subRight => .sub

def Change.update (old n : Int) : Change → Int
  | .addLeft | .addRight => old + n
  | .subLeft | .subRight => old - n

def block (amount : Ident) (l r : Location) : List Change → Block
  | [] => .ret .undef
  | x :: xs => .compound (x.target l r) x.op (.arg amount) (block amount l r xs)

def File.body (f : File) (l r : Location) := block f.amount l r f.code

def File.args (f : File) (n : Int) : Locals := [(f.amount, .big n)]

def File.invoke (f : File) (h : Memory) (l r : Location) (n : Int) :=
  run (f.args n) h (f.body l r)

def File.postLocals (f : File) (same : Bool) (n x y : Int) (after : Int × Int) : Locals :=
  parameters f.postArgs [.bool same, .big n, .big x, .big y, .big after.1, .big after.2]

def File.test (f : File) (same : Bool) (n x y : Int) (after : Int × Int) :=
  evaluate [] (f.postLocals same n x y after) (fun _ => 0) f.post

def observe (h : Memory) (l r : Location) := (h.data (balance l), h.data (balance r))

def File.check (f : File) (h : Memory) (l r : Location) (n : Int) (out : Outcome) :=
  f.test (l == r) n (h.data (balance l)) (h.data (balance r)) (observe out.heap l r)

def Correct (f : File) :=
  ∀ (h : Memory) (l r : Location) (n : Int), balance l ∈ h.own → balance r ∈ h.own →
    ∃ out, f.invoke h l r n = some out ∧ out.result = .ok .undef ∧
      f.check h l r n out = some (.ok (.bool true))

def ProgramCorrect (ts js : Ident) := ∃ f, Corresponds ts js f ∧ Correct f

-- A two-component model suffices even with further properties in the
-- heap. Each write to a shared location changes both projections.
def advance (same : Bool) (n : Int) (old : Int × Int) (x : Change) : Int × Int :=
  match x with
  | .addLeft | .subLeft =>
    let v := x.update old.1 n
    (v, if same then v else old.2)
  | .addRight | .subRight =>
    let v := x.update old.2 n
    (if same then v else old.1, v)

def File.probe (f : File) (same : Bool) (n x y : Int) :=
  f.test same n x y (f.code.foldl (advance same n) (x, y))

variable {h : Memory} {l r : Location} {ts js : Ident} {f : File} {n : Int}

private theorem changed (x : Change) (h : Memory) (l r : Location) (n : Int) :
    observe (h.replace (x.target l r) (x.update (h.data (x.target l r)) n)) l r =
      advance (l == r) n (observe h l r) x := by
  by_cases same : l = r
  · subst r
    cases x <;> simp [observe, Memory.replace, Change.target, advance]
  · cases x <;> simp [observe, Memory.replace, Change.target, advance, balance,
      same, Ne.symm same]

private theorem compute (x : Change) (amount : Ident) (n : Int)
    (mem : x.target l r ∈ h.own) :
    Term.eval h [(amount, .big n)] (.bin x.op (.read (x.target l r)) (.arg amount)) =
      some (.ok (.big (x.update (h.data (x.target l r)) n))) := by
  rw [eval_bin, eval_read _ mem, eval_arg (x := amount) h List.lookup_cons_self]
  cases x <;> rfl'

private theorem simulate (xs : List Change) (amount : Ident) (n : Int)
    (left : balance l ∈ h.own) (right : balance r ∈ h.own) :
    ∃ out, run [(amount, .big n)] h (block amount l r xs) = some out ∧
      out.result = .ok .undef ∧ observe out.heap l r = xs.foldl (advance (l == r) n) (observe h l r) := by
  induction xs generalizing h with
  | nil =>
    refine ⟨halt h (.ok .undef), ?_, rfl, rfl⟩
    exact run_return (rhs := .undef) (by simp [Term.Supported, Term.reads]) (by rfl')
  | cons x xs ih =>
    have mem : x.target l r ∈ h.own := by cases x <;> first | exact left | exact right
    let updated := h.replace (x.target l r) (x.update (h.data (x.target l r)) n)
    obtain ⟨out, rest, normal, after⟩ := ih (h := updated) left right
    have step : observe updated l r = advance (l == r) n (observe h l r) x := changed x h l r n
    rw [step] at after
    exact ⟨_, run_write mem (by simp [Term.Supported, Term.reads, mem])
      (compute x amount n mem) rest, normal, after⟩

theorem File.simulate (f : File) (n : Int) (left : balance l ∈ h.own) (right : balance r ∈ h.own) :
    ∃ out, f.invoke h l r n = some out ∧ out.result = .ok .undef ∧
      observe out.heap l r = f.code.foldl (advance (l == r) n) (observe h l r) :=
  Heap.simulate f.code f.amount n left right

theorem File.check_eq {out : Outcome} (left : balance l ∈ h.own) (right : balance r ∈ h.own)
    (ran : f.invoke h l r n = some out) :
    f.check h l r n out = f.probe (l == r) n (h.data (balance l)) (h.data (balance r)) := by
  obtain ⟨other, actual, _, after⟩ := f.simulate n left right
  obtain rfl := Option.some.inj (actual.symm.trans ran)
  rw [File.check, after]
  rfl

theorem Correct.probe (ok : Correct f) (n : Int) (left : balance l ∈ h.own)
    (right : balance r ∈ h.own) :
    f.probe (l == r) n (h.data (balance l)) (h.data (balance r)) = some (.ok (.bool true)) := by
  obtain ⟨_, ran, _, accepted⟩ := ok h l r n left right
  exact (File.check_eq left right ran).symm.trans accepted

-- The equality case has one independent initial balance. Two distinct
-- locations permit all initial pairs, even two equal values.
theorem File.correct_iff (f : File) : Correct f ↔
    (∀ n x : Int, f.probe true n x x = some (.ok (.bool true))) ∧
    (∀ n x y : Int, f.probe false n x y = some (.ok (.bool true))) := by
  constructor
  · intro ok
    constructor
    · intro n x
      let h : Memory := ⟨[balance 0], fun _ => x⟩
      exact ok.probe (h := h) (l := 0) (r := 0) n List.mem_cons_self List.mem_cons_self
    · intro n x y
      let h : Memory := ⟨[balance 0, balance 1], fun p => if p.base = 0 then x else y⟩
      exact ok.probe (h := h) (l := 0) (r := 1) n List.mem_cons_self
        (List.mem_cons_of_mem _ List.mem_cons_self)
  · rintro ⟨shared, separate⟩ h l r n left right
    obtain ⟨out, ran, normal, _⟩ := f.simulate n left right
    refine ⟨out, ran, normal, ?_⟩
    rw [File.check_eq left right ran]
    by_cases same : l = r
    · subst r
      rw [beq_self_eq_true]
      exact shared n _
    · rw [beq_eq_false_iff_ne.mpr same]
      exact separate n _ _

def runFile (reading : Option File) (name : Ident) (h : Memory)
    (l r : Location) (n : Int) : Option Outcome := do
  let m ← reading
  if name = m.name ∧ balance l ∈ h.own ∧ balance r ∈ h.own then
    m.invoke h l r n
  else none

theorem hidden {name : Ident} (different : name ≠ f.name) :
    runFile (some f) name h l r n = none := by
  simp [runFile, different]

theorem Corresponds.unique {other : File} (pair : Corresponds ts js f)
    (also : Corresponds ts js other) : f = other := Option.some.inj (pair.1.symm.trans also.1)

theorem Corresponds.correct (pair : Corresponds ts js f) :
    ProgramCorrect ts js ↔ Correct f := by
  constructor
  · rintro ⟨other, same, ok⟩
    exact same.unique pair ▸ ok
  · exact fun ok => ⟨_, pair, ok⟩

theorem Corresponds.refuted (pair : Corresponds ts js f) (same : Bool) (n x y : Int)
    (possible : same = true → x = y)
    (failed : f.probe same n x y = some (.ok (.bool false))) : ¬ ProgramCorrect ts js := by
  intro ok
  obtain ⟨shared, separate⟩ := f.correct_iff.mp (pair.correct.mp ok)
  cases same with
  | true =>
    obtain rfl := possible rfl
    rw [shared] at failed
    cases failed
  | false =>
    rw [separate] at failed
    cases failed

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (h : Memory)
    (l r : Location) (n : Int) :
    runFile (readTS ts) name h l r n = runFile (readJS js) name h l r n := by
  rw [pair.1, pair.2]

-- Predicate evaluation takes only the snapshots and creates no writes.
def Verified (f : File) (h : Memory) (l r : Location) (n : Int) (out : Outcome) : Prop :=
  Exec [] (f.postLocals (l == r) n (h.data (balance l)) (h.data (balance r))
    (observe out.heap l r)) out.heap.store (.ret f.post)
      (stop out.heap.store (.ok (.bool true)))

private theorem targets (xs : List Change) (amount : Ident) (l r : Location) :
    ∀ p ∈ (block amount l r xs).targets, p = balance l ∨ p = balance r := by
  induction xs with
  | nil => simp [block, Block.targets]
  | cons x xs ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | later
    · cases x <;> first | exact .inl rfl | exact .inr rfl
    · exact ih p later

theorem Corresponds.call (pair : Corresponds ts js f) (ok : Correct f)
    (n : Int) (left : balance l ∈ h.own) (right : balance r ∈ h.own) :
    ∃ out, runFile (readTS ts) f.name h l r n = some out ∧
      runFile (readJS js) f.name h l r n = some out ∧
      Runs (f.args n) h (f.body l r) out ∧ out.result = .ok .undef ∧
      Verified f h l r n out ∧ replay h out.writes = some out.heap ∧
      ∀ p, p ≠ balance l → p ≠ balance r → out.heap.read p = h.read p := by
  obtain ⟨out, ran, normal, checked⟩ := ok h l r n left right
  have actual := run_sound ran
  have target : runFile (some f) f.name h l r n = some out := by
    simpa [runFile, left, right] using ran
  refine ⟨out, by rw [pair.1]; exact target, by rw [pair.2]; exact target, actual,
    normal, .ret (evaluate_sound checked), actual.replay, ?_⟩
  intro p a b
  exact actual.frame p (fun hp => (targets _ _ _ _ p hp).elim a b)

end ECMA.Effect.Heap
