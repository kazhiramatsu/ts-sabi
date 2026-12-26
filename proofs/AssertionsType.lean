import AssertionsRead

/- The source-only judgment uses the same declaration reader and
   all-input semantics as the emitted-code check. A successful guard
   means both branches classify their inputs. The assertion only makes
   a promise when it returns normally. -/
namespace ECMA.Assertions

-- A role together with its lexical file determines both its input
-- domain and its code, including the private guard called by the body.
structure Function where
  file : File
  role : Role

def File.functions (f : File) := f.roles.map (Function.mk f)

theorem File.function_at (f : File) (i : Nat) :
    f.functions[i]? = f.roles[i]?.map (Function.mk f) := List.getElem?_map

theorem File.function_names (f : File) :
    f.functions.map (fun fn => fn.file.nameOf fn.role) = f.names := by
  simp [functions, names, List.map_map, Function.comp_def]

def Function.HasInput (fn : Function) : Prop :=
  ∃ v, (fn.file.domainOf fn.role).Accepts v

def Function.hasInput (fn : Function) : Bool :=
  samples.any fun s => (fn.file.domainOf fn.role).holds s.value

theorem Function.hasInput_iff (fn : Function) : fn.hasInput = true ↔ fn.HasInput := by
  rw [hasInput, List.any_eq_true]
  constructor
  · rintro ⟨s, _, h⟩
    exact ⟨s.value, (Domain.holds_iff ..).mp h⟩
  · rintro ⟨v, h⟩
    exact ⟨v.sample, v.sample.mem, (Domain.stable _ v).trans ((Domain.holds_iff ..).mpr h)⟩

-- False is a normal return from a guard. Throwing an error, the input
-- itself, or a message is an abrupt completion of the assertion.
def Function.HasNormal (fn : Function) : Prop :=
  ∃ v result, (fn.file.domainOf fn.role).Accepts v ∧
    fn.file.script.execute fn.role v = .returned result

def Function.hasNormal (fn : Function) : Bool :=
  match fn.role with
  | .helper => fn.hasInput
  | .assertion => samples.any fun s =>
      fn.file.domain.holds s.value && fn.file.actual .assertion s.value

theorem Exit.return_iff (e : Exit) (v : Input) (result : Primitive.Value) :
    e.finish v = .returned result ↔ e = .returned ∧ result = .undef := by
  cases e with
  | returned => simp [finish, eq_comm]
  | threw r => cases r <;> simp [finish]

theorem Function.hasNormal_iff (fn : Function) : fn.hasNormal = true ↔ fn.HasNormal := by
  obtain ⟨f, role⟩ := fn
  cases role with
  | helper =>
    simp [hasNormal, hasInput_iff, HasNormal, HasInput, Script.execute]
  | assertion =>
    simp only [hasNormal, List.any_eq_true, Bool.and_eq_true, File.actual, beq_iff_eq,
      Domain.holds_iff, HasNormal, File.domainOf, Script.execute, Exit.return_iff]
    constructor
    · rintro ⟨s, _, inside, returned⟩
      exact ⟨s.value, .undef, inside, returned, rfl⟩
    · rintro ⟨v, _, inside, returned, _⟩
      refine ⟨v.sample, v.sample.mem, ?_, ?_⟩
      · exact (Domain.holds_iff ..).mp ((f.domain.stable v).trans ((Domain.holds_iff ..).mpr inside))
      · simpa only [Script.outcome, Body.stable] using returned

theorem Function.normal_input {fn : Function} (normal : fn.HasNormal) : fn.HasInput := by
  obtain ⟨v, _, inside, _⟩ := normal
  exact ⟨v, inside⟩

theorem Function.noNormal_valid {fn : Function} (absent : ¬fn.HasNormal) :
    fn.file.Valid fn.role := by
  obtain ⟨f, role⟩ := fn
  intro v inside
  cases role with
  | helper => exact False.elim (absent ⟨v, _, inside, rfl⟩)
  | assertion => exact fun returned => False.elim (absent ⟨v, _, inside, returned⟩)

def Parsed (ts : List Nat) (f : File) : Prop :=
  Reader.source ts = some f ∧ f.guardName ≠ some f.name

def typeCheck (ts : List Nat) := (readTS ts).any File.verify

def TypeCorrect (ts : List Nat) : Prop :=
  ∃ f, Parsed ts f ∧ ∀ r ∈ f.roles, f.Valid r

def TypeCorrectAt (ts : List Nat) (f : File) (i : Nat) : Prop :=
  Parsed ts f ∧ ∃ r, f.roles[i]? = some r ∧ f.names[i]? = some (f.nameOf r) ∧ f.Valid r

def TypeCounterexampleAt (ts : List Nat) (f : File) (i : Nat) (o : Observation) : Prop :=
  Parsed ts f ∧ ∃ r, f.roles[i]? = some r ∧ f.names[i]? = some (f.nameOf r) ∧
    o = f.observe r o.sample ∧ (f.domainOf r).Accepts o.sample.value ∧
    ¬f.Satisfies r o.sample.value

variable {ts js : List Nat} {f g : File} {i : Nat} {o : Observation}

theorem readTS_iff : readTS ts = some f ↔ Parsed ts f := by
  constructor
  · intro h
    obtain ⟨file, read, rest⟩ := Option.bind_eq_some_iff.mp h
    split at rest
    · contradiction
    · rename_i distinct
      cases rest
      exact ⟨read, by simpa using distinct⟩
  · rintro ⟨read, distinct⟩
    simp [readTS, read, distinct]

theorem Parsed.same (src : Parsed ts f) (other : Parsed ts g) : f = g :=
  Option.some.inj (src.1.symm.trans other.1)

theorem Parsed.distinct (src : Parsed ts f) : f.names.Nodup := by
  rw [File.names_eq]
  cases h : f.guardName with
  | none => simp
  | some name =>
    have different : name ≠ f.name := by simpa [h] using src.2
    simp [different]

theorem Parsed.hidden (src : Parsed ts f) {name : List Nat} (privateName : f.guardName = some name)
    (v : Input) : (readTS ts).bind (fun source => source.script.invoke name v) = none := by
  have distinct : name ≠ f.main.name := by simpa [privateName, File.name] using src.2
  simp [readTS_iff.mpr src, File.script, Script.invoke, distinct]

theorem Parsed.invoked (src : Parsed ts f) (v : Input) :
    (readTS ts).bind (fun source => source.script.invoke f.name v) =
      some (f.script.execute .assertion v) := by
  simp [readTS_iff.mpr src, File.script, File.name, Script.invoke]

theorem Parsed.correctAt (src : Parsed ts f)
    (ok : f.verdicts[i]? = some none) : TypeCorrectAt ts f i := by
  obtain ⟨r, here, good⟩ := File.verdict_at.mp ok
  exact ⟨src, r, here, File.name_at here, (f.verdict_iff r).mp good⟩

theorem Parsed.exposesAt (src : Parsed ts f)
    (hit : f.verdicts[i]? = some (some o)) : TypeCounterexampleAt ts f i o := by
  obtain ⟨r, here, bad⟩ := File.verdict_at.mp hit
  exact ⟨src, r, here, File.name_at here, File.issue_sound bad⟩

theorem Parsed.refutedAt (src : Parsed ts f)
    (hit : f.verdicts[i]? = some (some o)) : ¬TypeCorrectAt ts f i := by
  obtain ⟨_, r, here, _, _, inside, bad⟩ := src.exposesAt hit
  rintro ⟨_, s, there, _, valid⟩
  obtain rfl := Option.some.inj (here.symm.trans there)
  exact bad (valid _ inside)

theorem Parsed.refutedProgram (src : Parsed ts f)
    (hit : f.verdicts[i]? = some (some o)) : ¬TypeCorrect ts := by
  rintro ⟨g, other, all⟩
  obtain rfl := src.same other
  obtain ⟨r, here, bad⟩ := File.verdict_at.mp hit
  exact File.not_valid bad (all r (List.mem_of_getElem? here))

theorem Parsed.allProved (src : Parsed ts f)
    (ok : f.verdicts.all Option.isNone = true) : TypeCorrect ts := by
  refine ⟨f, src, f.verify_iff.mp ?_⟩
  simpa [File.verdicts, File.verify, Function.comp_def] using ok

theorem type_iff : typeCheck ts = true ↔ TypeCorrect ts := by
  constructor
  · intro ok
    obtain ⟨file, read, valid⟩ := (Option.any_eq_true ..).mp ok
    exact ⟨file, readTS_iff.mp read, file.verify_iff.mp valid⟩
  · rintro ⟨file, src, all⟩
    exact (Option.any_eq_true ..).mpr ⟨file, readTS_iff.mpr src, file.verify_iff.mpr all⟩

theorem TypeCorrectAt.returns (valid : TypeCorrectAt ts f i)
    (pos : f.roles[i]? = some .assertion) (v : Input) (inside : f.domain.Accepts v)
    {out : Primitive.Value}
    (returned : (readTS ts).bind (fun src => src.script.invoke f.name v) = some (.returned out)) :
    out = .undef ∧ f.claim.Accepts v := by
  obtain ⟨src, r, slot, _, good⟩ := valid
  obtain rfl := Option.some.inj (slot.symm.trans pos)
  rw [src.invoked] at returned
  obtain ⟨normal, result⟩ := (Exit.return_iff ..).mp (Option.some.inj returned)
  exact ⟨result, (File.assertion_iff f).mp good v inside normal⟩

theorem TypeCorrectAt.helper (valid : TypeCorrectAt ts f i)
    (pos : f.roles[i]? = some .helper) {guardFn : Helper} (entry : f.helper = some guardFn)
    (v : Input) (inside : guardFn.domain.Accepts v) :
    evaluate v guardFn.code.body = true ↔ guardFn.target.Accepts v := by
  obtain ⟨_, r, slot, _, good⟩ := valid
  obtain rfl := Option.some.inj (slot.symm.trans pos)
  exact (File.guard_iff entry).mp good v inside

-- Replay at the declared role. Private guards are evaluated in their
-- lexical scope and are never exposed as public entry points.
theorem TypeCounterexampleAt.replay (bad : TypeCounterexampleAt ts f i o) :
    ∃ r, f.roles[i]? = some r ∧ o.inGuard = (r == .helper) ∧
      (f.domainOf r).Accepts o.sample.value ∧
      (readTS ts).map (fun file => file.script.execute r o.sample.value) =
        some (.returned (if o.inGuard then .bool o.actual else .undef)) ∧
      ¬f.Satisfies r o.sample.value := by
  obtain ⟨src, r, pos, _, obs, inside, failed⟩ := bad
  have tag : o.inGuard = (r == .helper) := congrArg Observation.inGuard obs
  refine ⟨r, pos, tag, inside, ?_, failed⟩
  rw [readTS_iff.mpr src, Option.map_some]
  cases r with
  | helper =>
    have actual : o.actual = evaluate o.sample.value f.script.expression :=
      congrArg Observation.actual obs
    simp [tag, actual, Script.execute]
  | assertion =>
    have returned : f.script.execute .assertion o.sample.value = .returned .undef := by
      exact Classical.byContradiction fun other => failed (fun h => False.elim (other h))
    simp [tag, returned]

-- The source-only and paired judgments coincide whenever a separate
-- check establishes the correspondence with emitted JavaScript.
theorem Corresponds.parsed (pair : Corresponds ts js f) : Parsed ts f :=
  readTS_iff.mp pair.1

theorem Corresponds.typeAt_iff (pair : Corresponds ts js f) :
    TypeCorrectAt ts f i ↔ CorrectAt ts js f i := by
  constructor
  · rintro ⟨_, r, pos, name, good⟩
    exact ⟨r, pos, name, pair.agrees r, good⟩
  · rintro ⟨r, pos, name, _, good⟩
    exact ⟨pair.parsed, r, pos, name, good⟩

theorem Corresponds.typeCounterexample_iff (pair : Corresponds ts js f) :
    TypeCounterexampleAt ts f i o ↔ CounterexampleAt ts js f i o := by
  constructor
  · rintro ⟨_, r, pos, name, bad⟩
    exact ⟨r, pos, name, pair.agrees r, bad⟩
  · rintro ⟨r, pos, name, _, bad⟩
    exact ⟨pair.parsed, r, pos, name, bad⟩

theorem ProgramCorrect.typed (ok : ProgramCorrect ts js) : TypeCorrect ts := by
  obtain ⟨file, pair, valid⟩ := ok
  exact ⟨file, pair.parsed, fun r member => (valid r member).2⟩

theorem Corresponds.type_iff (pair : Corresponds ts js f) :
    TypeCorrect ts ↔ ProgramCorrect ts js := by
  constructor
  · rintro ⟨g, src, all⟩
    obtain rfl := pair.parsed.same src
    exact ⟨f, pair, fun r member => ⟨pair.agrees r, all r member⟩⟩
  · exact ProgramCorrect.typed

end ECMA.Assertions
