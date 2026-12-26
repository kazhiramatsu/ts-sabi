import GenericCall
import GenericModuleRead

/- The two readers keep the original forwarding names. Erasing a type
   argument or checking the type of the forwarded value is separate from
   finding the actual target of a JavaScript call. -/
namespace ECMA.GenericCalls
open Source
open ECMA.Assertions (Input)
open ECMA.GenericFunctions (Refinement Within)

namespace Reader

-- In a forwarding body, extract just the callee and its one bare argument.
-- The existing parser checks the unmodified signature, return boundary,
-- parameter reference and optional trailing TS assertions. Its temporary
-- argument expression is discarded. Evaluation uses the saved call node.
private def forwarding (raw : List Item) : Option (List Nat × List Nat × List Item) := do
  let (head, [.group 123 (.word ret :: .word callee :: .group 40 [.word x] :: tail)]) :=
    raw.span (fun t => match t with | .group 123 _ => false | _ => true) | none
  _root_.guard (ret == letters "return" && Assertions.Reader.binding callee && callee != x)
  _root_.guard (tail.head?.any fun t => t.atCode 59 || t.named "as")
  return (callee, x, head ++ [.group 123 (.word ret :: .word x :: tail)])

private def make (f : Function) (body : Code) : Declaration :=
  ⟨⟨f.body.name, f.body.input, body⟩, f.parameter, f.upper, f.argument, f.result⟩

def declaration (fuel : Nat) (block : List Item) : Option Declaration := do
  if let some [fn] := GenericFunctions.Reader.typed fuel 1 block then
    return make fn (.direct fn.body.body)
  let (target, arg, signature) ← forwarding block
  let [fn] ← GenericFunctions.Reader.typed fuel 1 signature | none
  _root_.guard (fn.body.input == arg && fn.body.body == .output (.literal .argument))
  return make fn (.call target)

def definition (fuel : Nat) (block : List Item) : Option Script := do
  if let some [s] := GenericFunctions.Reader.plain fuel 1 block then
    return ⟨s.name, s.input, .direct s.body⟩
  let (target, arg, header) ← forwarding block
  let [s] ← GenericFunctions.Reader.plain fuel 1 header | none
  _root_.guard (s.input == arg && s.body == .output (.literal .argument))
  return ⟨s.name, s.input, .call target⟩

def source := GenericModules.Reader.readAll declaration
def emitted := GenericModules.Reader.readAll definition

end Reader

def Script.closed (code : List Script) (s : Script) :=
  match s.code with
  | .direct b => GenericFunctions.pureBody b
  | .call _ => (leaf code code.length s).isSome

def accepted (code : List Script) :=
  decide (code.map Script.name).Nodup && code.any Script.delegates &&
    code.all (Script.closed code)

def assemble (text : List Nat) : Option File := do
  let ds ← Reader.source text
  let functions ← ds.mapM (Declaration.expand (ds.map Declaration.script))
  return ⟨ds, ⟨functions⟩⟩

def readTS (ts : List Nat) := (assemble ts).filter fun f =>
  accepted f.scripts && f.declarations.all (Declaration.safe f.declarations)
def readJS (js : List Nat) := (Reader.emitted js).filter accepted

def readPair (ts js : List Nat) : Option File := do
  let f ← readTS ts
  let code ← readJS js
  if f.scripts = code then some f else none

def typeCheck (ts : List Nat) := (readTS ts).any File.verify
def check (ts js : List Nat) := (readPair ts js).any File.verify

structure Parsed (ts : List Nat) (f : File) : Prop where
  source : Reader.source ts = some f.declarations
  linked : Linked f
  checked : accepted f.scripts = true
  safe : ∀ d ∈ f.declarations, d.safe f.declarations = true

variable {ts js : List Nat} {f g : File} {i : Nat} {w : Witness} {fn : Function}

private theorem assemble_iff :
    assemble ts = some f ↔ Reader.source ts = some f.declarations ∧ Linked f := by
  constructor
  · intro assembled
    obtain ⟨ds, read, rest⟩ := Option.bind_eq_some_iff.mp assembled
    obtain ⟨functions, done, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨read, done⟩
  · rintro ⟨read, done⟩
    unfold Linked File.scripts at done
    simp only [assemble, read, done, Option.bind_eq_bind, Option.bind_some]
    rfl

theorem readTS_iff : readTS ts = some f ↔ Parsed ts f := by
  simp only [readTS, Option.filter_eq_some_iff, assemble_iff, Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩,
    fun h => ⟨⟨h.source, h.linked⟩, h.checked, h.safe⟩⟩

theorem Parsed.same (src : Parsed ts f) (other : Parsed ts g) : f = g :=
  Option.some.inj ((readTS_iff.mpr src).symm.trans (readTS_iff.mpr other))

theorem Parsed.distinct (src : Parsed ts f) : (f.scripts.map Script.name).Nodup :=
  of_decide_eq_true ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp src.checked).1).1

theorem Parsed.forwarded (src : Parsed ts f) {d : Declaration} {target : List Nat}
    (member : d ∈ f.declarations) (call : d.script.code = .call target)
    {t : Refinement} {x : Input} (typed : d.typed t x) :
    ∃ callee, signature f.declarations target = some callee ∧
      lookup f.scripts target = some callee.script ∧ ∃ q, callee.typed q x :=
  compatible (src.safe d member) call typed

def TypeCorrect (ts : List Nat) :=
  ∃ f, Parsed ts f ∧ f.Valid

def TypeCorrectAt (ts : List Nat) (f : File) (i : Nat) :=
  Parsed ts f ∧ ∃ fn, f.functions[i]? = some fn ∧ f.names[i]? = some fn.body.name ∧ fn.Valid

def TypeCounterexampleAt (ts : List Nat) (f : File) (i : Nat) (w : Witness) :=
  Parsed ts f ∧
    ∃ fn, f.functions[i]? = some fn ∧ f.names[i]? = some fn.body.name ∧ fn.Reproduces w

def Corresponds (ts js : List Nat) (f : File) :=
  readTS ts = some f ∧ readJS js = some f.scripts

def Agrees (ts js : List Nat) :=
  ∀ name v, (readTS ts).bind (fun f => invoke f.scripts name v) =
    (readJS js).bind (fun code => invoke code name v)

def CorrectAt (ts js : List Nat) (f : File) (i : Nat) :=
  Corresponds ts js f ∧ Agrees ts js ∧ TypeCorrectAt ts f i

def CounterexampleAt (ts js : List Nat) (f : File) (i : Nat) (w : Witness) :=
  Corresponds ts js f ∧ Agrees ts js ∧ TypeCounterexampleAt ts f i w

def ProgramCorrect (ts js : List Nat) :=
  ∃ f, Corresponds ts js f ∧ Agrees ts js ∧ f.Valid

private theorem named {scripts : List Script} {p : Script}
    (distinct : (scripts.map Script.name).Nodup) (mem : p ∈ scripts) :
    (scripts.find? fun item => item.name == p.name) = some p := by
  induction scripts with
  | nil => contradiction
  | cons s rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp mem with rfl | inside
    · simp
    · have different : s.name ≠ p.name :=
        fun same => fresh (List.mem_map.mpr ⟨p, inside, same.symm⟩)
      simp [different, ih tail inside]

theorem Parsed.invoked (src : Parsed ts f) (member : fn ∈ f.functions) (v : Input) :
    (readTS ts).bind (fun file => invoke file.scripts fn.body.name v) = some (fn.body.execute v) := by
  obtain ⟨i, slot⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨s, loc, name, _, done⟩ := src.linked.entry slot
  have found : lookup f.scripts fn.body.name = some s := by
    rw [name]
    exact named src.distinct (List.mem_of_getElem? loc)
  simp only [readTS_iff.mpr src, invoke, found, Option.bind_eq_bind, Option.bind_some]
  exact leaf_executes done v

theorem Parsed.forwards (src : Parsed ts f) {s : Script} {target : List Nat}
    (member : s ∈ f.scripts) (call : s.code = .call target) (v : Input) :
    invoke f.scripts s.name v = invoke f.scripts target v := by
  have accepted := List.all_eq_true.mp ((Bool.and_eq_true ..).mp src.checked).2 s member
  rw [Script.closed, call] at accepted
  obtain ⟨body, done⟩ := Option.isSome_iff_exists.mp accepted
  obtain ⟨_, other, found, same⟩ := leaf_callee done call
  have first : lookup f.scripts s.name = some s := named src.distinct member
  simp only [invoke, first, found, Option.bind_eq_bind, Option.bind_some]
  rw [leaf_executes done v, leaf_executes same v]
  rfl

theorem Parsed.correctAt (src : Parsed ts f)
    (ok : f.verdicts[i]? = some none) : TypeCorrectAt ts f i := by
  obtain ⟨func, pos, good⟩ := File.verdict_at.mp ok
  exact ⟨src, func, pos, File.name_at pos, func.verdict_iff.mp good⟩

theorem Parsed.exposesAt (src : Parsed ts f)
    (hit : f.verdicts[i]? = some (some w)) : TypeCounterexampleAt ts f i w := by
  obtain ⟨func, pos, bad⟩ := File.verdict_at.mp hit
  exact ⟨src, func, pos, File.name_at pos, GenericFunctions.Function.reproduces bad⟩

theorem Parsed.refutedAt (src : Parsed ts f)
    (hit : f.verdicts[i]? = some (some w)) : ¬ TypeCorrectAt ts f i := by
  obtain ⟨_, func, here, _, bad⟩ := src.exposesAt hit
  rintro ⟨_, other, there, _, valid⟩
  obtain rfl := Option.some.inj (here.symm.trans there)
  exact bad.refutes valid

theorem Parsed.refutedProgram (src : Parsed ts f)
    (hit : f.verdicts[i]? = some (some w)) : ¬ TypeCorrect ts := by
  rintro ⟨file, other, valid⟩
  obtain rfl := src.same other
  obtain ⟨_, func, pos, _, bad⟩ := src.exposesAt hit
  exact bad.refutes (valid func (List.mem_of_getElem? pos))

theorem Parsed.allProved (src : Parsed ts f)
    (ok : f.verdicts.all Option.isNone = true) : TypeCorrect ts :=
  ⟨f, src, f.verify_iff.mp ok⟩

theorem type_iff : typeCheck ts = true ↔ TypeCorrect ts := by
  constructor
  · intro ok
    obtain ⟨file, parsed, valid⟩ := (Option.any_eq_true ..).mp ok
    exact (readTS_iff.mp parsed).allProved valid
  · rintro ⟨file, source, valid⟩
    exact (Option.any_eq_true ..).mpr ⟨file, readTS_iff.mpr source, file.verify_iff.mpr valid⟩

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f := by
  constructor
  · intro found
    obtain ⟨file, src, rest⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨scripts, out, eq⟩ := Option.bind_eq_some_iff.mp rest
    split at eq
    · cases eq
      subst scripts
      exact ⟨src, out⟩
    · contradiction
  · intro paired
    simp [readPair, paired.1, paired.2]

theorem Corresponds.parsed (pair : Corresponds ts js f) : Parsed ts f :=
  readTS_iff.mp pair.1

theorem Corresponds.agrees (pair : Corresponds ts js f) : Agrees ts js := by
  intro name v
  simp [pair.1, pair.2]

theorem Corresponds.correctAt (pair : Corresponds ts js f)
    (ok : f.verdicts[i]? = some none) : CorrectAt ts js f i :=
  ⟨pair, pair.agrees, pair.parsed.correctAt ok⟩

theorem Corresponds.exposesAt (pair : Corresponds ts js f)
    (hit : f.verdicts[i]? = some (some w)) : CounterexampleAt ts js f i w :=
  ⟨pair, pair.agrees, pair.parsed.exposesAt hit⟩

theorem Corresponds.refutedAt (pair : Corresponds ts js f)
    (hit : f.verdicts[i]? = some (some w)) : ¬ CorrectAt ts js f i :=
  fun valid => pair.parsed.refutedAt hit valid.2.2

theorem ProgramCorrect.typed (valid : ProgramCorrect ts js) : TypeCorrect ts := by
  obtain ⟨file, pair, _, good⟩ := valid
  exact ⟨file, pair.parsed, good⟩

theorem Corresponds.refutedProgram (pair : Corresponds ts js f)
    (hit : f.verdicts[i]? = some (some w)) : ¬ ProgramCorrect ts js :=
  fun ok => pair.parsed.refutedProgram hit ok.typed

theorem Corresponds.allProved (pair : Corresponds ts js f)
    (ok : f.verdicts.all Option.isNone = true) : ProgramCorrect ts js :=
  ⟨f, pair, pair.agrees, f.verify_iff.mp ok⟩

theorem program_iff : check ts js = true ↔ ProgramCorrect ts js := by
  constructor
  · intro ok
    obtain ⟨file, parsed, valid⟩ := (Option.any_eq_true ..).mp ok
    exact (readPair_iff.mp parsed).allProved valid
  · rintro ⟨file, pair, _, valid⟩
    exact (Option.any_eq_true ..).mpr ⟨file, readPair_iff.mpr pair, file.verify_iff.mpr valid⟩

theorem TypeCorrectAt.returns (ok : TypeCorrectAt ts f i) (pos : f.functions[i]? = some fn)
    (p : Refinement) (bound : Within fn.upper p) (v : Input) (typed : fn.argument.Accepts p v) :
    ∃ out, (readTS ts).bind (fun file => invoke file.scripts fn.body.name v) = some out ∧
      fn.result.Accepts p out := by
  obtain ⟨src, other, there, _, valid⟩ := ok
  obtain rfl := Option.some.inj (pos.symm.trans there)
  exact ⟨fn.body.execute v, src.invoked (List.mem_of_getElem? pos) v, valid p bound v typed⟩

theorem CorrectAt.returns (ok : CorrectAt ts js f i) (pos : f.functions[i]? = some fn)
    (p : Refinement) (bound : Within fn.upper p) (v : Input) (typed : fn.argument.Accepts p v) :
    ∃ out, (readTS ts).bind (fun file => invoke file.scripts fn.body.name v) = some out ∧
      (readJS js).bind (fun code => invoke code fn.body.name v) = some out ∧
      fn.result.Accepts p out := by
  obtain ⟨out, ran, result⟩ := ok.2.2.returns pos p bound v typed
  exact ⟨out, ran, (ok.2.1 _ _).symm.trans ran, result⟩

theorem CounterexampleAt.replay (bad : CounterexampleAt ts js f i w)
    (pos : f.functions[i]? = some fn) :
    Within fn.upper w.inst ∧ fn.argument.Accepts w.inst w.value ∧
    (readTS ts).bind (fun file => invoke file.scripts fn.body.name w.value) =
      some (w.returned.value w.value) ∧
    (readJS js).bind (fun code => invoke code fn.body.name w.value) =
      some (w.returned.value w.value) ∧
    ¬fn.result.Accepts w.inst (w.returned.value w.value) := by
  obtain ⟨_, agree, src, other, there, _, failed⟩ := bad
  obtain rfl := Option.some.inj (pos.symm.trans there)
  obtain ⟨allowed, inside, _, value, rejected⟩ := failed
  have actual := (src.invoked (List.mem_of_getElem? pos) w.value).trans (congrArg some value)
  exact ⟨allowed, inside, actual, (agree _ _).symm.trans actual, rejected⟩


theorem Corresponds.covered (pair : Corresponds ts js f) :
    GenericModules.Reader.Covered Reader.declaration ts f.declarations ∧
    GenericModules.Reader.Covered Reader.definition js f.scripts := by
  obtain ⟨read, _⟩ := Option.filter_eq_some_iff.mp pair.2
  exact ⟨GenericModules.Reader.covered pair.parsed.source, GenericModules.Reader.covered read⟩

theorem Corresponds.forwards (pair : Corresponds ts js f) {s : Script} {target : List Nat}
    (member : s ∈ f.scripts) (call : s.code = .call target) (v : Input) :
    (readJS js).bind (fun code => invoke code s.name v) =
      (readJS js).bind (fun code => invoke code target v) := by
  rw [pair.2]
  exact pair.parsed.forwards member call v

-- Identical argument and result specifications make the entire verdict,
-- including the first witness, invariant under an argument-preserving
-- call. Instantiating names may differ. A wider return type is checked
-- independently, using the same evaluated body.
theorem Parsed.same_body (src : Parsed ts f) {j : Nat} {caller callee : Function}
    (fromPos : f.functions[i]? = some caller) (toPos : f.functions[j]? = some callee)
    (call : f.scripts[i]?.map Script.code = some (.call callee.body.name)) :
    caller.body.body = callee.body.body := by
  obtain ⟨s, first, _, _, start⟩ := src.linked.entry fromPos
  obtain ⟨t, last, name, _, target⟩ := src.linked.entry toPos
  have edge : s.code = .call callee.body.name := by simpa [first] using call
  obtain ⟨_, located, found, done⟩ := leaf_callee start edge
  have lookupTarget : lookup f.scripts callee.body.name = some t := by
    rw [name]
    exact named src.distinct (List.mem_of_getElem? last)
  obtain rfl := Option.some.inj (found.symm.trans lookupTarget)
  exact Option.some.inj (done.symm.trans target)

theorem Parsed.propagates (src : Parsed ts f) {j : Nat} {caller callee : Function}
    (fromPos : f.functions[i]? = some caller) (toPos : f.functions[j]? = some callee)
    (call : f.scripts[i]?.map Script.code = some (.call callee.body.name))
    (upper : caller.upper = callee.upper) (arg : caller.argument = callee.argument)
    (ret : caller.result = callee.result) : f.verdicts[i]? = f.verdicts[j]? := by
  have body := src.same_body fromPos toPos call
  have issue : caller.issue = callee.issue := by
    funext t
    simp only [GenericFunctions.Function.issue, upper, arg, ret, Overloads.Script.execute, body]
  have observe : caller.observe = callee.observe := by
    funext t
    simp only [GenericFunctions.Function.observe, body]
  have left : f.verdicts[i]? = some caller.verdict := File.verdict_at.mpr ⟨_, fromPos, rfl⟩
  have right : f.verdicts[j]? = some callee.verdict := File.verdict_at.mpr ⟨_, toPos, rfl⟩
  simp only [left, right, GenericFunctions.Function.verdict, issue, observe]

end ECMA.GenericCalls
