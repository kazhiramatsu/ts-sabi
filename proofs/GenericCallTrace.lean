import GenericCallRead

/- A file index identifies a call chain ending at a direct return body.
   Entries retain their own scopes and type declarations. A failed return
   check at a caller does not imply the same failure at a callee. -/
namespace ECMA.GenericCalls
open ECMA.Assertions (Input)
open ECMA.GenericFunctions (Refinement Within)
open ECMA.Overloads (Body)

def walk (ds : List Declaration) : Nat → Declaration → List Declaration
  | 0, _ => []
  | n+1, d => d :: match d.script.code with
    | .direct _ => []
    | .call name => match signature ds name with
      | none => []
      | some e => walk ds n e

def File.trace (f : File) (i : Nat) : List Declaration :=
  match f.declarations[i]? with
  | none => []
  | some d => walk f.declarations f.scripts.length d

def File.chain (f : File) (i : Nat) := (f.trace i).map fun d => d.script.name

inductive Route (ds : List Declaration) (b : Body) : Declaration → List Declaration → Prop where
  | direct {d : Declaration}
      (found : signature ds d.script.name = some d)
      (code : d.script.code = .direct b) : Route ds b d [d]
  | call {d e : Declaration} {rest : List Declaration}
      (found : signature ds d.script.name = some d)
      (code : d.script.code = .call e.script.name)
      (fresh : e.script.name ≠ d.script.input)
      (next : Route ds b e rest) : Route ds b d (d :: rest)

variable {ds path : List Declaration} {d e : Declaration} {b : Body}
  {ts js : List Nat} {f : File} {fn : Function} {i : Nat} {w : Witness} {x y : Input}

theorem Route.registered (r : Route ds b d path) :
    signature ds d.script.name = some d := by
  cases r <;> assumption

theorem Route.start (r : Route ds b d path) : path.head? = some d := by cases r <;> rfl

theorem Route.member (r : Route ds b d path) : d ∈ ds :=
  List.mem_of_find?_eq_some r.registered

theorem Route.last (r : Route ds b d path) :
    ∃ t, path.getLast? = some t ∧ t.script.code = .direct b := by
  induction r with
  | direct _ code => exact ⟨_, rfl, code⟩
  | @call _ _ rest _ _ _ next ih =>
    obtain ⟨last, slot, code⟩ := ih
    have nonempty : rest ≠ [] := fun empty => by simp [empty] at slot
    exact ⟨last, by rw [List.getLast?_cons_of_ne_nil nonempty, slot], code⟩

private theorem same {other : List Declaration} (r : Route ds b d path)
    (s : Route ds b e other) (name : d.script.name = e.script.name) : d = e := by
  have found := r.registered
  rw [name] at found
  exact Option.some.inj (found.symm.trans s.registered)

theorem Route.unique {other : List Declaration} (r : Route ds b d path)
    (s : Route ds b d other) : path = other := by
  induction r generalizing other with
  | direct _ code =>
    cases s with
    | direct => rfl
    | call _ edge _ _ => simp [code] at edge
  | call _ edge _ next ih =>
    cases s with
    | direct _ code => simp [code] at edge
    | call _ step _ tail =>
      obtain rfl := same next tail (Code.call.inj (edge.symm.trans step))
      exact congrArg _ (ih tail)

theorem Route.suffix (r : Route ds b d path) (mem : e ∈ path) :
    ∃ rest, Route ds b e rest ∧ rest.length ≤ path.length := by
  induction r with
  | direct hit code =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_, .direct hit code, Nat.le_refl _⟩
  | call hit step fresh next ih =>
    rcases List.mem_cons.mp mem with rfl | inside
    · exact ⟨_, .call hit step fresh next, Nat.le_refl _⟩
    obtain ⟨rest, sub, small⟩ := ih inside
    exact ⟨rest, sub, Nat.le_succ_of_le small⟩

-- A repeated name would yield a strictly shorter complete route from
-- the same declaration, contradicting deterministic resolution.
theorem Route.distinct (r : Route ds b d path) :
    (path.map fun a => a.script.name).Nodup := by
  induction r with
  | direct => simp
  | @call d e rest hit step fresh next ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro again
    obtain ⟨t, mem, key⟩ := List.mem_map.mp again
    obtain ⟨suffix, sub, small⟩ := next.suffix mem
    have whole := Route.call hit step fresh next
    obtain rfl := same sub whole key
    rw [sub.unique whole, List.length_cons] at small
    exact Nat.not_succ_le_self _ small

private theorem known (distinct : (ds.map fun a => a.script.name).Nodup) (mem : d ∈ ds) :
    signature ds d.script.name = some d := by
  unfold signature
  induction ds with
  | nil => contradiction
  | cons first tail ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp mem with rfl | inside
    · simp
    · have diff : first.script.name ≠ d.script.name :=
        fun eq => fresh (List.mem_map.mpr ⟨d, inside, eq.symm⟩)
      simp [diff, ih rest inside]

private theorem lookup_eq (f : File) (name : List Nat) :
    lookup f.scripts name = (signature f.declarations name).map Declaration.script := by
  simp only [File.scripts, lookup, signature, List.find?_map, _root_.Function.comp_def]

theorem Parsed.walk_exact (src : Parsed ts f) {n : Nat} (mem : d ∈ f.declarations)
    (done : leaf f.scripts n d.script = some b) :
    Route f.declarations b d (walk f.declarations n d) ∧
      (walk f.declarations n d).length ≤ n := by
  induction n generalizing d with
  | zero => contradiction
  | succ fuel ih =>
    have registered := known (d := d) (ds := f.declarations) (by
      simpa only [File.scripts, List.map_map, _root_.Function.comp_def] using src.distinct) mem
    cases view : d.script.code with
    | direct body =>
      rw [leaf, view] at done
      cases done
      rw [walk, view]
      exact ⟨.direct registered view, Nat.succ_le_succ (Nat.zero_le _)⟩
    | call key =>
      have fresh := (leaf_callee done view).1
      rw [leaf, view] at done
      obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨target, found, inner⟩ := Option.bind_eq_some_iff.mp rest
      rw [lookup_eq] at found
      obtain ⟨entry, located, rfl⟩ := Option.map_eq_some_iff.mp found
      have foundName := List.find?_some located
      have name : entry.script.name = key := beq_iff_eq.mp foundName
      obtain ⟨tail, small⟩ := ih (d := entry) (List.mem_of_find?_eq_some located) inner
      simp only [walk, view, located]
      rw [← name] at view fresh
      exact ⟨.call registered view fresh tail, Nat.succ_le_succ small⟩

structure TraceAt (f : File) (i : Nat) (fn : Function) : Prop where
  position : f.functions[i]? = some fn
  path : ∃ d, f.declarations[i]? = some d ∧ d.expand f.scripts = some fn ∧
    Route f.declarations fn.body.body d (f.trace i)
  first : (f.chain i).head? = some fn.body.name
  distinct : (f.chain i).Nodup
  bound : (f.chain i).length ≤ f.count

theorem Parsed.traced (src : Parsed ts f) (pos : f.functions[i]? = some fn) :
    TraceAt f i fn := by
  obtain ⟨d, atD, expanded⟩ := src.linked.slot pos
  obtain ⟨name, _, done, _⟩ := Declaration.expanded expanded
  obtain ⟨route, bounded⟩ := src.walk_exact (List.mem_of_getElem? atD) done
  have eq : f.trace i = walk f.declarations f.scripts.length d := by simp [File.trace, atD]
  rw [← eq] at route bounded
  refine ⟨pos, ⟨d, atD, expanded, route⟩, ?_, route.distinct, ?_⟩
  · simp [File.chain, route.start, name]
  · simpa only [File.chain, List.length_map, File.scripts, src.linked.count] using bounded

structure Visit (f : File) (x y : Input) (d : Declaration) : Prop where
  member : d ∈ f.declarations
  admitted : ∃ t, d.typed t x
  output : invoke f.scripts d.script.name x = some y

-- Each intermediate declaration admits the unchanged argument at some
-- instantiation and actually returns the given result. No conclusion
-- about the return annotation of a different function is assumed.
theorem Route.visits (r : Route f.declarations b d path) (src : Parsed ts f)
    (input : ∃ t, d.typed t x) (output : invoke f.scripts d.script.name x = some y)
    (mem : e ∈ path) : Visit f x y e := by
  induction r with
  | direct found code =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨List.mem_of_find?_eq_some found, input, output⟩
  | @call first target rest found edge fresh tail ih =>
    have member : first ∈ f.declarations := List.mem_of_find?_eq_some found
    rcases List.mem_cons.mp mem with rfl | inside
    · exact ⟨member, input, output⟩
    obtain ⟨_, arg⟩ := input
    obtain ⟨callee, which, _, accepts⟩ := src.forwarded member edge arg
    have sameTarget : callee = target := Option.some.inj (which.symm.trans tail.registered)
    rw [sameTarget] at accepts
    have script : first.script ∈ f.scripts := List.mem_map.mpr ⟨first, member, rfl⟩
    have ran := (src.forwards script edge x).symm.trans output
    exact ih accepts ran inside

theorem Parsed.visits (src : Parsed ts f) (pos : f.functions[i]? = some fn)
    (t : Refinement) (bound : Within fn.upper t) (typed : fn.argument.Accepts t x)
    (mem : d ∈ f.trace i) : Visit f x (fn.body.execute x) d := by
  obtain ⟨first, _, expanded, route⟩ := (src.traced pos).path
  obtain ⟨name, _, _, _, upper, arg, _⟩ := Declaration.expanded expanded
  rw [upper] at bound
  rw [arg] at typed
  have ran := src.invoked (List.mem_of_getElem? pos) x
  rw [readTS_iff.mpr src, Option.bind_some, name] at ran
  exact route.visits src ⟨t, bound, typed⟩ ran mem

structure SourceTraceAt (ts : List Nat) (f : File) (i : Nat) (x y : Input) : Prop where
  parsed : Parsed ts f
  complete : ∃ fn, TraceAt f i fn
  visits : ∀ d ∈ f.trace i, Visit f x y d

structure PairedTraceAt (ts js : List Nat) (f : File) (i : Nat) (x y : Input) : Prop
    extends SourceTraceAt ts f i x y where
  pair : Corresponds ts js f
  invocations : ∀ d ∈ f.trace i,
    (readTS ts).bind (fun file => invoke file.scripts d.script.name x) = some y ∧
    (readJS js).bind (fun code => invoke code d.script.name x) = some y

theorem SourceTraceAt.matches (history : SourceTraceAt ts f i x y)
    (pair : Corresponds ts js f) : PairedTraceAt ts js f i x y := by
  refine ⟨history, pair, ?_⟩
  intro d mem
  rw [pair.1, pair.2, Option.bind_some, Option.bind_some]
  have ran := (history.visits _ mem).output
  exact ⟨ran, ran⟩

theorem Parsed.traceAt (src : Parsed ts f) (pos : f.functions[i]? = some fn)
    (t : Refinement) (bound : Within fn.upper t) (typed : fn.argument.Accepts t x) :
    SourceTraceAt ts f i x (fn.body.execute x) :=
  ⟨src, ⟨_, src.traced pos⟩, fun _ mem => src.visits pos t bound typed mem⟩

theorem TypeCounterexampleAt.traced (bad : TypeCounterexampleAt ts f i w) :
    SourceTraceAt ts f i w.value (w.returned.value w.value) := by
  obtain ⟨src, fn, pos, _, bound, arg, _, result, _⟩ := bad
  rw [← result]
  exact src.traceAt pos w.inst bound arg

theorem CounterexampleAt.traced (bad : CounterexampleAt ts js f i w) :
    PairedTraceAt ts js f i w.value (w.returned.value w.value) :=
  bad.2.2.traced.matches bad.1

theorem CorrectAt.traced (ok : CorrectAt ts js f i) (pos : f.functions[i]? = some fn)
    (t : Refinement) (bound : Within fn.upper t) (typed : fn.argument.Accepts t x) :
    PairedTraceAt ts js f i x (fn.body.execute x) ∧ fn.result.Accepts t (fn.body.execute x) := by
  obtain ⟨src, other, there, _, valid⟩ := ok.2.2
  obtain rfl := Option.some.inj (pos.symm.trans there)
  exact ⟨(src.traceAt pos t bound typed).matches ok.1, valid t bound x typed⟩

end ECMA.GenericCalls
