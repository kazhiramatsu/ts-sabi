import GeneratorRead

/- A generator may be interrupted by any next, return or throw request.
   Its suspended continuation can still emit values from finally blocks.
   The accepted bodies have no callbacks. Sent values may be returned
   or thrown, but every emitted value and branch decision depends only
   on the original bigint argument. -/
namespace ECMA.Generators.Yields
open Objects

def falls : Exit → Bool
  | .normal => true
  | _ => false

-- The canonical path sends only next(undefined). Keep the normal
-- completion flag so a following statement is included exactly when
-- control can reach it.
structure Summary where
  values : List Int
  normal : Bool

def Summary.emit (n : Int) (rest : Summary) : Summary := ⟨n :: rest.values,rest.normal⟩

def Summary.thenDo (first tail : Summary) : Summary :=
  if first.normal then ⟨first.values ++ tail.values,tail.normal⟩ else first

def Summary.protect (main cleanup : Summary) : Summary :=
  ⟨main.values ++ cleanup.values,main.normal && cleanup.normal⟩

-- The upper bound permits early termination and skipping whole subtrees.
-- Normal fallthrough is possible only if the canonical path allows it.
inductive Bounded : Body → List Int → Bool → Prop where
  | finish (possible : falls e = true → normal = true) : Bounded (.finish e) xs normal
  | pause (inside : (n :: rest).Sublist xs) (all : ∀ q, Bounded (k q) rest normal) :
      Bounded (.pause (.big n) k) xs normal

inductive Full : Body → List Int → Bool → Prop where
  | finish : Full (.finish e) [] (falls e)
  | pause (next : Full (k (.next .undef)) xs normal) :
      Full (.pause (.big n) k) (n :: xs) normal

structure Exact (body : Body) (trace : Summary) : Prop where
  upper : Bounded body trace.values trace.normal
  canonical : Full body trace.values trace.normal

section
variable {b d : Body} {xs ys zs : List Int} {f g : Bool} {a c : Summary}

theorem Bounded.weaken (h : Bounded b xs f) (sub : xs.Sublist ys) : Bounded b ys f := by
  cases h with
  | finish possible => exact .finish possible
  | pause inside all => exact .pause (inside.trans sub) all

theorem Bounded.bindExit (h : Bounded b xs f) {k : Exit → Body}
    (next : ∀ e, (falls e = true → f = true) → Bounded (k e) ys g) :
    Bounded (b.bindExit k) (xs ++ ys) g := by
  induction h with
  | finish possible => exact (next _ possible).weaken (List.sublist_append_right _ _)
  | pause inside _ ih => exact .pause (inside.append_right _) (fun q => ih q next)

theorem Full.bindExit (h : Full b xs f) {k : Exit → Body}
    (next : ∀ e, falls e = f → Full (k e) ys g) :
    Full (b.bindExit k) (xs ++ ys) g := by
  induction h with
  | finish => exact next _ rfl
  | pause _ ih => exact .pause (ih next)

theorem Exact.finish (e : Exit) : Exact (.finish e) ⟨[],falls e⟩ :=
  ⟨.finish id,.finish⟩

theorem Exact.emit (n : Int) {k : Val → Body} (next : ∀ v, Exact (k v) a) :
    Exact (.yield (.big n) k) (.emit n a) := by
  refine ⟨.pause (List.Sublist.refl _) ?_,.pause (next .undef).canonical⟩
  intro q
  cases q with
  | next v => exact (next v).upper
  | «return» | throw => exact .finish (by intro h; contradiction)

theorem Exact.followedBy (left : Exact b a) (right : Exact d c) :
    Exact (b.followedBy d) (a.thenDo c) := by
  unfold Summary.thenDo
  split
  · refine ⟨left.upper.bindExit ?_,left.canonical.bindExit ?_⟩
    · intro e _
      cases e with
      | normal => exact right.upper
      | returned | raised => exact .finish (by intro h; contradiction)
    · intro e status
      cases e with
      | normal => exact right.canonical
      | returned | raised => simp_all [falls]
  · have same : a.values = a.values ++ [] := (List.append_nil _).symm
    constructor
    · rw [same]
      apply left.upper.bindExit
      intro e possible
      cases e with
      | normal => exact False.elim (by apply ‹¬a.normal = true›; exact possible rfl)
      | returned | raised => exact .finish possible
    · rw [same]
      apply left.canonical.bindExit
      intro e status
      cases e with
      | normal => exact False.elim (by apply ‹¬a.normal = true›; exact status.symm)
      | returned | raised => rw [← status]; exact .finish

theorem Exact.tryFinally (main : Exact b a) (cleanup : Exact d c) :
    Exact (b.tryFinally d) (a.protect c) := by
  unfold Body.tryFinally
  refine ⟨main.upper.bindExit ?_,main.canonical.bindExit ?_⟩
  · intro saved possible
    rw [← List.append_nil c.values]
    apply cleanup.upper.bindExit
    intro e may
    cases e with
    | normal =>
      refine .finish ?_
      intro ok
      exact Bool.and_eq_true_iff.mpr ⟨possible ok,may rfl⟩
    | returned | raised => exact .finish (by intro h; contradiction)
  · intro saved status
    rw [← List.append_nil c.values]
    apply cleanup.canonical.bindExit
    intro e finished
    change Full _ [] (a.normal && c.normal)
    rw [← status,← finished]
    cases e <;> simp [falls,Body.restore] <;> exact .finish

end

-- The terminal expression does not itself emit a value. Its result can
-- depend on an arbitrary argument previously sent by the caller.
def stable : Code → Bool
  | .done | .ret _ | .raise _ => true
  | .emit (.bigint _) rest | .receive _ (.bigint _) rest => stable rest
  | .retYield (.bigint _) => true
  | .branch (.bigint _) yes no rest => stable yes && stable no && stable rest
  | .protect main cleanup rest => stable main && stable cleanup && stable rest
  | _ => false

def summary (x : Int) : Code → Summary
  | .done => ⟨[],true⟩
  | .ret _ | .raise _ => ⟨[],false⟩
  | .emit (.bigint v) rest | .receive _ (.bigint v) rest =>
    .emit (v.eval x) (summary x rest)
  | .retYield (.bigint v) => ⟨[v.eval x],false⟩
  | .branch (.bigint test) yes no rest =>
    (if test.eval x != 0 then summary x yes else summary x no).thenDo (summary x rest)
  | .protect main cleanup rest => ((summary x main).protect (summary x cleanup)).thenDo (summary x rest)
  | _ => ⟨[],false⟩

theorem summarize {code : Code} (ok : stable code = true) (x : Int) (sent : Val) :
    Exact (code.body x sent) (summary x code) := by
  induction code generalizing sent with
  | done | ret | raise => exact .finish _
  | emit v rest ih =>
    cases v with
    | bigint val => exact .emit _ (fun _ => ih ok sent)
    | received | awaited => contradiction
  | receive _ v rest ih =>
    cases v with
    | bigint val => exact .emit _ (fun arg => ih ok arg)
    | received | awaited => contradiction
  | retYield v =>
    cases v with
    | bigint val => exact .emit (a := ⟨[],false⟩) _ (fun _ => .finish _)
    | received | awaited => contradiction
  | branch test yes no rest y n r =>
    cases test with
    | received | awaited => contradiction
    | bigint test =>
      simp only [stable,Bool.and_eq_true] at ok
      rw [Code.body,Body.branch,summary]
      have truth : ((Operand.bigint test).eval x sent).truth = (test.eval x != 0) := rfl
      rw [truth]
      split
      · exact (y ok.1.1 sent).followedBy (r ok.2 sent)
      · exact (n ok.1.2 sent).followedBy (r ok.2 sent)
  | protect main cleanup rest m c r =>
    simp only [stable,Bool.and_eq_true] at ok
    exact ((m ok.1.1 sent).tryFinally (c ok.1.2 sent)).followedBy (r ok.2 sent)

end ECMA.Generators.Yields
