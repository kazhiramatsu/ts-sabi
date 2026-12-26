import OverloadRead

/- A source-only contract for each explicit unary signature. A call must
   satisfy every applicable overload, even if another one is listed first.
   The final implementation signature also applies to inputs outside the
   public domain. All domains are those of ECMA.Assertions.Input. -/
namespace ECMA.Overloads
open ECMA.Assertions (Input)

def typeCheck (ts : List Nat) := (readTS ts).any File.verify

def Parsed (ts : List Nat) (f : File) :=
  Reader.source ts = some f ∧ f.wellFormed = true

def TypeCorrect (ts : List Nat) :=
  ∃ f, Parsed ts f ∧ f.Valid

def TypeCorrectAt (ts : List Nat) (f : File) (i : Nat) :=
  Parsed ts f ∧ ∃ s, f.clauses[i]? = some s ∧ f.names[i]? = some (f.label i) ∧ s.Valid f.script

def TypeCounterexampleAt (ts : List Nat) (f : File) (i : Nat) (w : Witness) :=
  Parsed ts f ∧ ∃ s, f.clauses[i]? = some s ∧ f.names[i]? = some (f.label i) ∧
    s.Reproduces f.script w

variable {ts : List Nat} {f g : File} {i : Nat} {s : Signature} {w : Witness}

theorem readTS_iff : readTS ts = some f ↔ Parsed ts f := Option.filter_eq_some_iff

theorem Parsed.same (src : Parsed ts f) (other : Parsed ts g) : f = g :=
  Option.some.inj (src.1.symm.trans other.1)

theorem Parsed.admissible (src : Parsed ts f) : f.Admissible :=
  f.wellFormed_iff.mp src.2

-- The parser excludes empty overload domains and requires the implementation
-- to accept every public call. None of the resulting proofs is vacuous.
theorem Parsed.inhabited (src : Parsed ts f) (mem : s ∈ f.clauses) :
    ∃ v, s.argument.Accepts v := by
  have shape := src.admissible
  rcases List.mem_append.mp mem with declared | last
  · exact (shape.2 s declared).2
  · obtain rfl := List.mem_singleton.mp last
    obtain ⟨sig, declared⟩ := List.exists_mem_of_ne_nil f.overloads shape.1
    obtain ⟨within, v, input⟩ := shape.2 sig declared
    exact ⟨v, within v input⟩

structure Inventory (f : File) : Prop where
  names : f.names.length = f.overloads.length + 1
  verdicts : f.verdicts.length = f.overloads.length + 1
  last : f.clauses[f.overloads.length]? = some f.implementation
  indexed : ∀ i < f.count, f.names[i]? = some (f.label i)
  inhabited : ∀ s ∈ f.clauses, ∃ v, s.argument.Accepts v

theorem Parsed.inventory (src : Parsed ts f) : Inventory f := by
  have count : f.count = f.overloads.length + 1 := by simp [File.count, File.clauses]
  refine ⟨f.count_eq.2.trans count, f.count_eq.1.trans count, ?_, ?_, fun _ => src.inhabited⟩
  · simp [File.clauses]
  · intro j inside
    have lt : j < f.clauses.length := inside
    exact File.name_at (List.getElem?_eq_getElem lt)

theorem Parsed.correctAt (src : Parsed ts f)
    (ok : f.verdicts[i]? = some none) : TypeCorrectAt ts f i := by
  obtain ⟨sig, pos, good⟩ := File.verdict_at.mp ok
  exact ⟨src, sig, pos, File.name_at pos, (sig.verdict_iff _).mp good⟩

theorem Parsed.exposesAt (src : Parsed ts f)
    (hit : f.verdicts[i]? = some (some w)) : TypeCounterexampleAt ts f i w := by
  obtain ⟨sig, pos, bad⟩ := File.verdict_at.mp hit
  exact ⟨src, sig, pos, File.name_at pos, Signature.reproduces bad⟩

theorem TypeCounterexampleAt.refutes (bad : TypeCounterexampleAt ts f i w) :
    ¬ TypeCorrectAt ts f i := by
  obtain ⟨_, s, here, _, evidence⟩ := bad
  rintro ⟨_, t, there, _, valid⟩
  obtain rfl := Option.some.inj (here.symm.trans there)
  exact evidence.refutes valid

theorem TypeCounterexampleAt.refutesProgram (bad : TypeCounterexampleAt ts f i w) :
    ¬ TypeCorrect ts := by
  obtain ⟨src, s, pos, _, evidence⟩ := bad
  rintro ⟨file, other, valid⟩
  obtain rfl := src.same other
  exact evidence.refutes (valid s (List.mem_of_getElem? pos))

theorem Parsed.refutedAt (src : Parsed ts f)
    (hit : f.verdicts[i]? = some (some w)) : ¬ TypeCorrectAt ts f i :=
  (src.exposesAt hit).refutes

theorem Parsed.refutedProgram (src : Parsed ts f)
    (hit : f.verdicts[i]? = some (some w)) : ¬ TypeCorrect ts :=
  (src.exposesAt hit).refutesProgram

theorem Parsed.allProved (src : Parsed ts f)
    (ok : f.verdicts.all Option.isNone = true) : TypeCorrect ts :=
  ⟨f, src, f.verify_iff.mp ok⟩

theorem type_iff : typeCheck ts = true ↔ TypeCorrect ts := by
  constructor
  · intro ok
    obtain ⟨file, parsed, valid⟩ := (Option.any_eq_true ..).mp ok
    exact (readTS_iff.mp parsed).allProved valid
  · rintro ⟨file, src, valid⟩
    exact (Option.any_eq_true ..).mpr ⟨file, readTS_iff.mpr src, file.verify_iff.mpr valid⟩

-- Failed parsing is distinct from a checked counterexample.
theorem Parsed.refutation_iff (src : Parsed ts f) :
    ¬ TypeCorrect ts ↔ ∃ i w, TypeCounterexampleAt ts f i w := by
  constructor
  · intro failed
    apply Classical.byContradiction
    intro missing
    apply failed
    apply src.allProved
    rw [List.all_eq_true]
    intro verdict mem
    obtain ⟨j, pos⟩ := List.mem_iff_getElem?.mp mem
    cases verdict with
    | none => rfl
    | some w => exact False.elim (missing ⟨j, w, src.exposesAt pos⟩)
  · rintro ⟨_, _, bad⟩
    exact bad.refutesProgram

theorem Parsed.invoked (src : Parsed ts f) (v : Input) :
    (readTS ts).bind (fun a => a.script.invoke f.script.name v) = some (f.script.execute v) := by
  simp [readTS_iff.mpr src, Script.invoke]

theorem TypeCorrectAt.returns (ok : TypeCorrectAt ts f i) (pos : f.clauses[i]? = some s)
    (v : Input) (arg : s.argument.Accepts v) :
    ∃ u, (readTS ts).bind (fun a => a.script.invoke f.script.name v) = some u ∧
      s.result.Accepts u := by
  obtain ⟨src, t, here, _, valid⟩ := ok
  obtain rfl := Option.some.inj (here.symm.trans pos)
  exact ⟨_, src.invoked v, valid v arg⟩

theorem TypeCounterexampleAt.replay (bad : TypeCounterexampleAt ts f i w) :
    (readTS ts).bind (fun a => a.script.invoke f.script.name w.input.value) =
      some (w.returned.value w.input.value) := by
  obtain ⟨src, _, _, _, _, _, actual, _⟩ := bad
  exact (src.invoked _).trans (congrArg some actual)

-- Replaying the same branch on a different input returns that input's
-- own payload when the answer is the argument itself.
theorem TypeCounterexampleAt.replayClass (bad : TypeCounterexampleAt ts f i w)
    (v : Input) (same : v.sample = w.input) :
    ∃ s, f.clauses[i]? = some s ∧ s.argument.Accepts v ∧
      (readTS ts).bind (fun a => a.script.invoke f.script.name v) = some (w.returned.value v) ∧
      ¬ s.result.Accepts (w.returned.value v) := by
  obtain ⟨src, sig, pos, _, arg, term, actual, reject⟩ := bad
  have flagged := (sig.issue_iff f.script _).mpr ⟨arg, fun ok => reject (actual ▸ ok)⟩
  have fails : sig.issue f.script v = true := by rw [← sig.stable _ v, same, flagged]
  have run : f.script.body.run v = w.returned := by rw [← f.script.body.stable v, same, term]
  have result : f.script.execute v = w.returned.value v := by rw [Script.execute, run]
  obtain ⟨input, wrong⟩ := (sig.issue_iff f.script v).mp fails
  exact ⟨sig, pos, input, (src.invoked v).trans (congrArg some result), result ▸ wrong⟩

theorem Parsed.valid (src : Parsed ts f) (ok : TypeCorrect ts) : f.Valid := by
  obtain ⟨file, other, valid⟩ := ok
  exact (src.same other).symm ▸ valid

theorem Parsed.implementation_result (src : Parsed ts f) (ok : TypeCorrect ts)
    (v : Input) (arg : f.implementation.argument.Accepts v) :
    ∃ u, (readTS ts).bind (fun a => a.script.invoke f.script.name v) = some u ∧
      f.implementation.result.Accepts u :=
  ⟨_, src.invoked v, File.implementation_valid (src.valid ok) v arg⟩

theorem Parsed.public_result (src : Parsed ts f) (ok : TypeCorrect ts)
    (v : Input) (inside : f.exposed v) :
    ∃ u, (readTS ts).bind (fun a => a.script.invoke f.script.name v) = some u ∧
      f.implementation.result.Accepts u ∧
      ∀ sig ∈ f.overloads, sig.argument.Accepts v → sig.result.Accepts u := by
  have valid := src.valid ok
  exact ⟨_, src.invoked v, File.implementation_valid valid v (File.admits src.admissible inside),
    fun _ m => File.overload_valid valid m v⟩

end ECMA.Overloads
