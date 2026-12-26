import ObjectOrdinary

/- ECMA-262 (2025), §20.1.2.1. Object-valued targets, object or nullish
   sources. Internal methods are explicit so dispatch can support traps.
   Snapshot the keys once per source. Reinspect descriptors in the heap
   left by the previous operation and use the source and target as their
   respective receivers. A false Set result throws. -/
namespace ECMA.Objects

structure Methods where
  keys : Ref → Action (List Key)
  own : Ref → Key → Action (Option Descriptor)
  get : Ref → Key → Val → Action Val
  set : Ref → Key → Val → Val → Action Bool

def ordinary (h : Hooks) (fuel : Nat) : Methods where
  keys x := do let s ← current; ret (s x).ownKeys
  own x k := do let s ← current; ret ((s x).own k)
  get := ordinaryGet h fuel
  set := ordinarySet h fuel

def copyKey (m : Methods) (target source : Ref) (key : Key) : Action Unit := do
  emit (.inspect source key)
  let some d ← m.own source key | ret ()
  if d.enumerable then
    let value ← m.get source key (.ref source)
    requireSet (m.set target key value (.ref target))
  else ret ()

def copyKeys (m : Methods) (target source : Ref) : List Key → Action Unit
  | [] => ret ()
  | k :: ks => do
    copyKey m target source k
    copyKeys m target source ks

def assignOne (m : Methods) (target : Ref) : Val → Action Unit
  | .prim .undef | .prim .null => ret ()
  | .prim _ => unsupported
  | .ref source => do
    let keys ← m.keys source
    emit (.keys source keys)
    copyKeys m target source keys

def objectAssign (m : Methods) (target : Ref) : List Val → Action Val
  | [] => ret (.ref target)
  | source :: sources => do
    assignOne m target source
    objectAssign m target sources

-- Relational characterization. A successful prefix may have changed
-- descriptors, prototypes, or private fields. Its heap and events flow
-- into the next step even if a subsequent key throws.
inductive Copies (m : Methods) (target source : Ref) :
    Heap → List Key → Finish Unit → Prop where
  | done : Copies m target source s [] ⟨s, .ok (), []⟩
  | stop (head : copyKey m target source key s = some ⟨t, .error e, xs⟩) :
      Copies m target source s (key :: rest) ⟨t, .error e, xs⟩
  | next (head : copyKey m target source key s = some ⟨t, .ok (), xs⟩)
      (tail : Copies m target source t rest ⟨u, r, ys⟩) :
      Copies m target source s (key :: rest) ⟨u, r, xs ++ ys⟩

variable {s t u : Heap} {m : Methods} {dst src : Ref} {ks : List Key}
    {out : Finish Unit} {xs ys : List Event} {e : Abrupt}

theorem Copies.sound (h : Copies m dst src s ks out) :
    copyKeys m dst src ks s = some out := by
  induction h with
  | done => rfl
  | stop head => rw [copyKeys]; exact bind_error head _
  | next head _ ih => rw [copyKeys]; exact bind_ok head ih

theorem Copies.complete (h : copyKeys m dst src ks s = some out) :
    Copies m dst src s ks out := by
  induction ks generalizing s out with
  | nil => cases h; exact .done
  | cons k rest ih =>
    rw [copyKeys] at h
    change bindAction (copyKey m dst src k) (fun _ => copyKeys m dst src rest) s = some out at h
    cases one : copyKey m dst src k s with
    | none => simp [bindAction, one] at h
    | some a =>
      obtain ⟨t, _ | _, xs⟩ := a
      · simp [bindAction, one] at h
        subst out
        exact .stop one
      · cases tail : copyKeys m dst src rest t with
        | none => simp [bindAction, one, tail] at h
        | some b =>
          obtain ⟨u, r, ys⟩ := b
          simp [bindAction, one, tail] at h
          subst out
          exact .next one (ih tail)

theorem Copies.unique {other : Finish Unit} (a : Copies m dst src s ks out)
    (b : Copies m dst src s ks other) : out = other :=
  Option.some.inj (a.sound.symm.trans b.sound)

theorem Copies.append {more : List Key} {r : Except Abrupt Unit}
    (a : Copies m dst src s ks ⟨t, .ok (), xs⟩)
    (b : Copies m dst src t more ⟨u, r, ys⟩) :
    Copies m dst src s (ks ++ more) ⟨u, r, xs ++ ys⟩ := by
  generalize eq : (⟨t, .ok (), xs⟩ : Finish Unit) = z at a
  induction a generalizing xs with
  | done => cases eq; exact b
  | stop => cases eq
  | next head _ ih =>
    cases eq
    rw [List.cons_append, List.append_assoc]
    exact .next head (ih rfl)

theorem Copies.abort (a : Copies m dst src s ks ⟨t, .error e, xs⟩) (more : List Key) :
    Copies m dst src s (ks ++ more) ⟨t, .error e, xs⟩ := by
  generalize eq : (⟨t, .error e, xs⟩ : Finish Unit) = z at a
  induction a generalizing xs with
  | done => cases eq
  | stop head => cases eq; exact .stop head
  | next head _ ih =>
    cases eq
    exact .next head (ih rfl)

theorem abort_at {key : Key} (earlier later : List Key)
    (first : copyKeys m dst src earlier s = some ⟨t, .ok (), xs⟩)
    (bad : copyKey m dst src key t = some ⟨u, .error e, ys⟩) :
    copyKeys m dst src (earlier ++ key :: later) s = some ⟨u, .error e, xs ++ ys⟩ :=
  ((Copies.complete first).append (.stop bad)).sound

theorem no_rollback {source : Val} (failed : assignOne m dst source s = some ⟨t, .error e, xs⟩)
    (more : List Val) :
    objectAssign m dst (source :: more) s = some ⟨t, .error e, xs⟩ := by
  rw [objectAssign]
  exact bind_error failed _

theorem returns_target {sources : List Val} {v : Val}
    (result : objectAssign m dst sources s = some ⟨t, .ok v, xs⟩) : v = .ref dst := by
  induction sources generalizing s xs with
  | nil => cases result; rfl
  | cons x rest ih =>
    rw [objectAssign] at result
    change bindAction (assignOne m dst x) (fun _ => objectAssign m dst rest) s = _ at result
    cases one : assignOne m dst x s with
    | none => simp [bindAction, one] at result
    | some a =>
      obtain ⟨u, _ | _, ys⟩ := a
      · simp [bindAction, one] at result
      · cases tail : objectAssign m dst rest u with
        | none => simp [bindAction, one, tail] at result
        | some b =>
          obtain ⟨_, _, zs⟩ := b
          simp [bindAction, one, tail] at result
          rcases result with ⟨rfl, rfl, rfl⟩
          exact ih tail

end ECMA.Objects
