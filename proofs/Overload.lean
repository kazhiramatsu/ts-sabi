import Assertions

/- Each unary overload signature is a separate return-type specification.
   The implementation signature is checked as well, without making it a
   public overload. One execution must satisfy every applicable signature.
   This handles overlapping domains without assuming a particular method
   of static overload selection. Object values have opaque identities and
   may be callable. This fragment does not inspect their properties. -/
namespace ECMA.Overloads
open ECMA.Assertions (Input Domain Sample Condition samples)

inductive Returned where
  | argument
  | text (units : List UInt16)
  | big (integer : Int)
  | bool (bit : Bool)
  | null | undef | zero | one
  deriving DecidableEq, Repr

def Returned.value (v : Input) : Returned → Input
  | .argument => v
  | .text s => .prim (.str s)
  | .big n => .prim (.big n)
  | .bool b => .prim (.bool b)
  | .null => .prim .null
  | .undef => .prim .undef
  | .zero => .prim (.num (.ord 0))
  | .one => .prim (.num (.ord 4607182418800017408))

-- The text format submitted to the certificate writer has only tags and
-- decimal numbers. A text value is a length followed by UTF-16 code units.
def Returned.tokens : Returned → String
  | .argument => "argument"
  | .text s => String.intercalate " "
      ("text" :: toString s.length :: s.map fun u => toString u.toNat)
  | .big n => "big " ++ toString n
  | .bool b => if b then "bool 1" else "bool 0"
  | .null => "null"
  | .undef => "undef"
  | .zero => "zero"
  | .one => "one"

inductive Answer where
  | literal (r : Returned)
  | typeof
  | truth (negate : Bool)
  | predicate (test : Primitive.Expr)
  deriving DecidableEq

private def typeUnits : Input → List UInt16
  | .prim v => typeName v
  | .obj _ => (Source.letters "object").map Nat.toUInt16
  | .fn _ => (Source.letters "function").map Nat.toUInt16

theorem typeof_matches (v : Input) :
    Source.nameTag ((typeUnits v).map UInt16.toNat) = some v.typeof := by
  cases v with
  | prim v => exact Assertions.primitive_typeof v
  | obj | fn => rfl

private theorem typeUnits_sample (v : Input) : typeUnits v.sample.value = typeUnits v := by
  cases v with
  | prim v =>
    cases v <;> simp only [Assertions.Input.sample] <;> first | rfl | split <;> rfl
  | obj | fn => rfl

def Answer.run (v : Input) : Answer → Returned
  | .literal r => r
  | .typeof => .text (typeUnits v)
  | .truth negate => .bool (if negate then !v.truth else v.truth)
  | .predicate test => .bool (Assertions.evaluate v test)

theorem Answer.stable (a : Answer) (v : Input) :
    a.run v.sample.value = a.run v := by
  cases a <;> simp [run, typeUnits_sample, Assertions.Input.sample_truth, Assertions.evaluate_stable]

inductive Body where
  | output (r : Answer)
  | branch (test : Condition) (yes no : Body)
  deriving DecidableEq

def Body.run (v : Input) : Body → Returned
  | .output r => r.run v
  | .branch test yes no =>
    if test.run (.lit false) v then yes.run v else no.run v

theorem Body.stable (b : Body) (v : Input) :
    b.run v.sample.value = b.run v := by
  induction b <;> simp_all [run, Answer.stable, Assertions.Condition.stable]

structure Script where
  name : List Nat
  input : List Nat
  body : Body
  deriving DecidableEq

def Script.execute (p : Script) (v : Input) := (p.body.run v).value v

def Script.invoke (p : Script) (key : List Nat) (v : Input) : Option Input :=
  if key = p.name then some (p.execute v) else none

theorem Script.returned_argument {p : Script} {v : Input} (returns : p.body.run v = .argument) :
    p.execute v = v := by simp [execute, returns, Returned.value]

-- The representative of an argument is enough to determine branches
-- and result types. Executing a return of the argument itself preserves
-- the original payload and object identity.
theorem Script.stable (p : Script) (v : Input) :
    (p.execute v.sample.value).tag = (p.execute v).tag := by
  rw [execute, execute, Body.stable]
  cases p.body.run v <;> first | rfl | exact v.sample_tag

structure Signature where
  argument : Domain
  result : Domain
  deriving DecidableEq

structure File where
  script : Script
  overloads : List Signature
  implementation : Signature
  deriving DecidableEq

def File.clauses (f : File) := f.overloads ++ [f.implementation]
def File.count (f : File) := f.clauses.length

def File.label (f : File) (i : Nat) :=
  f.script.name ++ [46] ++ Source.letters
    (if i < f.overloads.length then toString (i + 1) else "implementation")

def File.names (f : File) := (List.range f.count).map f.label

def File.exposed (f : File) (v : Input) : Prop :=
  ∃ s ∈ f.overloads, s.argument.Accepts v

def File.wellFormed (f : File) :=
  !f.overloads.isEmpty && f.overloads.all fun s =>
    s.argument.subset f.implementation.argument && samples.any (fun t => s.argument.holds t.value)

def File.Admissible (f : File) :=
  f.overloads ≠ [] ∧ ∀ s ∈ f.overloads,
    (∀ v, s.argument.Accepts v → f.implementation.argument.Accepts v) ∧
    ∃ v, s.argument.Accepts v

theorem File.wellFormed_iff (f : File) : f.wellFormed = true ↔ f.Admissible := by
  simp only [wellFormed, Admissible, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, Assertions.Domain.subset_iff, List.any_eq_true]
  refine and_congr_right fun _ => forall_congr' fun s => forall_congr' fun _ => and_congr_right fun _ =>
    ⟨?_, ?_⟩
  · rintro ⟨t, _, good⟩
    exact ⟨t.value, (s.argument.holds_iff _).mp good⟩
  · rintro ⟨v, good⟩
    exact ⟨v.sample, v.sample.mem, (s.argument.stable v).trans ((s.argument.holds_iff v).mpr good)⟩

theorem File.admits {f : File} {v : Input} (ok : f.Admissible) (caller : f.exposed v) :
    f.implementation.argument.Accepts v := by
  obtain ⟨s, mem, accepts⟩ := caller
  exact (ok.2 s mem).1 v accepts

def Signature.Valid (sig : Signature) (p : Script) :=
  ∀ v, sig.argument.Accepts v → sig.result.Accepts (p.execute v)

def Signature.issue (sig : Signature) (p : Script) (v : Input) :=
  sig.argument.holds v && !sig.result.holds (p.execute v)

theorem Signature.issue_iff (sig : Signature) (p : Script) (v : Input) :
    sig.issue p v = true ↔ sig.argument.Accepts v ∧ ¬sig.result.Accepts (p.execute v) := by
  simp [issue, ← Assertions.Domain.holds_iff]

private theorem same_type {v u : Input} (tag : v.tag = u.tag) (d : Domain) :
    d.holds v = d.holds u := by
  induction d <;> simp_all [Assertions.Domain.holds]

theorem Signature.stable (sig : Signature) (p : Script) (v : Input) :
    sig.issue p v.sample.value = sig.issue p v := by
  rw [issue, issue, sig.argument.stable, same_type (p.stable v)]

structure Witness where
  input : Sample
  returned : Returned
  deriving DecidableEq, Repr

def Signature.Reproduces (sig : Signature) (p : Script) (w : Witness) :=
  sig.argument.Accepts w.input.value ∧
    p.body.run w.input.value = w.returned ∧
    p.execute w.input.value = w.returned.value w.input.value ∧
    ¬sig.result.Accepts (w.returned.value w.input.value)

def Signature.verdict (sig : Signature) (p : Script) : Option Witness :=
  (samples.find? fun t => sig.issue p t.value).map (fun t => ⟨t, p.body.run t.value⟩)

theorem Signature.verdict_iff (sig : Signature) (p : Script) :
    sig.verdict p = none ↔ sig.Valid p := by
  simp only [verdict, Option.map_eq_none_iff, List.find?_eq_none, Bool.not_eq_true]
  constructor
  · intro good v inside
    have pass := (sig.stable p v).symm.trans (good v.sample v.sample.mem)
    simp [issue, (sig.argument.holds_iff _).mpr inside] at pass
    exact pass
  · intro good t _
    simpa [issue] using good t.value

variable {sig : Signature} {p : Script} {w : Witness} {f : File} {i : Nat}

theorem Signature.reproduces (hit : sig.verdict p = some w) : sig.Reproduces p w := by
  obtain ⟨t, found, eq⟩ := Option.map_eq_some_iff.mp hit
  subst w
  have flagged := List.find?_some found
  obtain ⟨admitted, fails⟩ := (sig.issue_iff p t.value).mp flagged
  exact ⟨admitted, rfl, rfl, fails⟩

theorem Signature.Reproduces.refutes (evidence : sig.Reproduces p w) : ¬sig.Valid p := by
  obtain ⟨inside, _, exactValue, fails⟩ := evidence
  intro valid
  exact fails (exactValue ▸ valid _ inside)

def File.verdicts (f : File) := f.clauses.map (fun s => s.verdict f.script)
def File.verify (f : File) := f.verdicts.all Option.isNone
def File.Valid (f : File) := ∀ sig ∈ f.clauses, sig.Valid f.script

theorem File.count_eq (f : File) : f.verdicts.length = f.count ∧ f.names.length = f.count := by
  simp [verdicts, names, count]

theorem File.name_at (pos : f.clauses[i]? = some sig) : f.names[i]? = some (f.label i) := by
  have lt : i < f.count := (List.getElem?_eq_some_iff.mp pos).choose
  simp [names, lt]

theorem File.verdict_at {answer : Option Witness} :
    f.verdicts[i]? = some answer ↔
    ∃ s, f.clauses[i]? = some s ∧ s.verdict f.script = answer := by
  rw [verdicts, List.getElem?_map, Option.map_eq_some_iff]

theorem File.verify_iff (f : File) : f.verify = true ↔ f.Valid := by
  simp [verify, verdicts, Valid, List.all_eq_true, Signature.verdict_iff]

theorem File.implementation_valid (ok : f.Valid) : f.implementation.Valid f.script :=
  ok _ (by simp [clauses])

theorem File.overload_valid (ok : f.Valid) (mem : sig ∈ f.overloads) : sig.Valid f.script :=
  ok _ (List.mem_append_left _ mem)

-- A broader implementation domain does not create a public signature.
-- Every applicable public overload constrains the very same runtime value.
theorem File.public_result (ok : f.Valid) (v : Input) (inside : f.exposed v) :
    ∃ u, f.script.invoke f.script.name v = some u ∧
      (∀ s ∈ f.overloads, s.argument.Accepts v → s.result.Accepts u) ∧
      ∃ s ∈ f.overloads, s.argument.Accepts v ∧ s.result.Accepts u := by
  obtain ⟨sig, mem, admitted⟩ := inside
  exact ⟨f.script.execute v, by simp [Script.invoke],
    fun _ m => File.overload_valid ok m v, sig, mem, admitted, File.overload_valid ok mem v admitted⟩

end ECMA.Overloads
