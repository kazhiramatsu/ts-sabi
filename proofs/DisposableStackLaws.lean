import DisposableStack

namespace ECMA.DisposableStacks
open Objects
open Resources (Hint)

section
variable {s t : Store α} {r fresh : Ref} {mode : Hint} {entries : Entries α}

theorem wrong_brand (absent : s r = none) (mode : Hint) :
    disposed s mode r = .error (.error .typeError) ∧
    beginDispose s mode r = .error (.error .typeError) := by
  simp only [disposed,beginDispose,slot,absent]
  exact ⟨rfl,rfl⟩

theorem wrong_mode {c : Cell α} (found : s r = some c) (other : c.mode ≠ mode) :
    slot s mode r = .error (.error .typeError) := by
  simp [slot,found,other]
  rfl

theorem opened (available : s r = none) (mode : Hint) :
    create s mode r = some (put s r ⟨mode,some []⟩) := by
  simp [create,available,_root_.guard]

theorem active (found : s r = some ⟨mode,some entries⟩) :
    pending s mode r = .ok entries ∧ disposed s mode r = .ok false ∧
    beginDispose s mode r = .ok (put s r ⟨mode,none⟩,entries) := by
  simp only [pending,disposed,beginDispose,slot,found,↓reduceIte]
  exact ⟨rfl,rfl,rfl⟩

theorem inactive (found : s r = some ⟨mode,none⟩) :
    pending s mode r = .error (.error .referenceError) ∧ disposed s mode r = .ok true ∧
    beginDispose s mode r = .ok (s,[]) := by
  simp only [pending,disposed,beginDispose,slot,found,↓reduceIte]
  exact ⟨rfl,rfl,rfl⟩

theorem no_additions (found : s r = some ⟨mode,none⟩) (callable : Ref → Bool)
    (code : Ref → α) (symbols : Resources.Symbols) (d : Proxy.Dispatch) (v fn : Val) :
    useResource s mode r symbols d code v = abrupt (.error .referenceError) ∧
    adopt s mode r callable code v fn = .error (.error .referenceError) ∧
    defer s mode r callable code fn = .error (.error .referenceError) ∧
    move s mode r fresh = some (.error (.error .referenceError)) := by
  simp only [useResource,adopt,defer,register,move,(inactive found).1]
  exact ⟨trivial,rfl,rfl,trivial⟩

theorem adopted (found : s r = some ⟨mode,some entries⟩) (callable : Ref → Bool)
    (code : Ref → α) (v : Val) {f : Ref} (valid : callable f = true) :
    let b : Registered α := ⟨f,f,cleanupKind mode,.adopt v (code f)⟩
    adopt s mode r callable code v (.ref f) =
      .ok (put s r ⟨mode,some (.resource b :: entries)⟩,v) ∧
    receiver b = .undef ∧ arguments b = [v] := by
  simp only [adopt,register,(active found).1,valid,Bool.not_true]
  exact ⟨rfl,rfl,rfl⟩

theorem deferred (found : s r = some ⟨mode,some entries⟩) (callable : Ref → Bool)
    (code : Ref → α) {f : Ref} (valid : callable f = true) :
    let b : Registered α := ⟨f,f,cleanupKind mode,.defer (code f)⟩
    defer s mode r callable code (.ref f) =
      .ok (put s r ⟨mode,some (.resource b :: entries)⟩,.undef) ∧
    receiver b = .undef ∧ arguments b = [] := by
  simp only [defer,register,(active found).1,valid,Bool.not_true]
  exact ⟨rfl,rfl,rfl⟩

theorem registered (found : s r = some ⟨mode,some entries⟩)
    {symbols : Resources.Symbols} {d : Proxy.Dispatch} {code : Ref → α} {v : Val}
    {h h' : Heap} {events : List Objects.Event} {added : Entries α}
    (accepted : Resources.acquire symbols d (fun f => .method (code f)) mode v entries h =
      some ⟨h',.ok added,events⟩) :
    useResource s mode r symbols d code v h =
      some ⟨h',.ok (put s r ⟨mode,some added⟩,v),events⟩ := by
  simp [useResource,(active found).1,Bind.bind,bindAction,accepted,ret]

theorem use_error (found : s r = some ⟨mode,some entries⟩)
    {symbols : Resources.Symbols} {d : Proxy.Dispatch} {code : Ref → α} {v : Val}
    {h h' : Heap} {events : List Objects.Event} {e : Abrupt}
    (failed : Resources.acquire symbols d (fun f => .method (code f)) mode v entries h =
      some ⟨h',.error e,events⟩) :
    useResource s mode r symbols d code v h = some ⟨h',.error e,events⟩ := by
  simp [useResource,(active found).1,Bind.bind,bindAction,failed]

theorem transfer (found : s r = some ⟨mode,some entries⟩) (free : s fresh = none) :
    let after := moved s mode r fresh entries
    move s mode r fresh = some (.ok (after,.ref fresh)) ∧
    after r = some ⟨mode,none⟩ ∧ after fresh = some ⟨mode,some entries⟩ := by
  have ne : r ≠ fresh := by rintro rfl; simp [found] at free
  simp [move,moved,(active found).1,free,ne,_root_.guard]

theorem transfer_other (s : Store α) (mode : Hint) (entries : Entries α) {q : Ref}
    (old : q ≠ r) (new : q ≠ fresh) : moved s mode r fresh entries q = s q := by
  simp [moved,old,new]

theorem one_shot (started : beginDispose s mode r = .ok (t,entries)) :
    t r = some ⟨mode,none⟩ ∧ beginDispose t mode r = .ok (t,[]) := by
  have marked : t r = some ⟨mode,none⟩ := by
    cases h : s r with
    | none =>
      have bad := (wrong_brand h mode).2
      rw [bad] at started
      contradiction
    | some c =>
      by_cases valid : c.mode = mode
      · rcases c with ⟨kind,contents⟩
        change kind = _ at valid
        subst kind
        cases contents with
        | none => rw [(inactive h).2.2] at started; cases started; exact h
        | some => rw [(active h).2.2] at started; cases started; exact put_same _ _ _
      · simp only [beginDispose,wrong_mode h valid] at started
        cases started
  exact ⟨marked,(inactive marked).2.2⟩

theorem reentrant (started : beginDispose s mode r = .ok (t,entries))
    (callbacks : Store α → Resources.Handlers (Callback α) σ) (state : σ) :
    disposed t mode r = .ok true ∧
    dispose t mode r callbacks state = .ok (t,⟨state,.ok (),[],false,false⟩) := by
  obtain ⟨marked,again⟩ := one_shot started
  refine ⟨(inactive marked).2.1,?_⟩
  rw [dispose,again]
  rfl

theorem cleanup_order (started : beginDispose s mode r = .ok (t,entries))
    (callbacks : Store α → Resources.Handlers (Callback α) σ) (state : σ) :
    ∃ result, dispose s mode r callbacks state = .ok (t,result) ∧
      result.events.filterMap Resources.Event.called = entries.filterMap Resources.Entry.reference ∧
      Resources.errors result.out = (result.events.filterMap Resources.Event.failure).reverse := by
  let result := Resources.dispose (callbacks t) entries state (.ok ())
  refine ⟨result,?_,?_,?_⟩
  · rw [dispose,started]; rfl
  · simp [result,Resources.dispose,Resources.loop_calls]
  · simpa [Resources.errors] using Resources.suppressed_order (callbacks t) entries state (.ok ())

end
end ECMA.DisposableStacks
