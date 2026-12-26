import GuardSource
import ScalarEval

/- A whole-file proposition with the original source as its only argument.
   Lean reconstructs declarations and pairing, checks signatures, and
   quantifies over values of the parameter types read from the source. -/
namespace Source.Scalar
open Primitive

inductive Inputs : List Kind → List Datum → Prop where
  | nil : Inputs [] []
  | big {ks vs} (x : Int) (rest : Inputs ks vs) : Inputs (.big :: ks) (.big x :: vs)
  | bool {ks vs} (b : Bool) (rest : Inputs ks vs) : Inputs (.bool :: ks) (.bool b :: vs)
  | str {ks vs} (s : List UInt16) (valid : JSText.Valid s) (rest : Inputs ks vs) :
    Inputs (.str :: ks) (.str s :: vs)
  | num {ks vs} (x : JSNumber) (valid : x.Valid) (rest : Inputs ks vs) :
    Inputs (.num :: ks) (.num x :: vs)
  | union {ks vs} {d : Domain} (x : Value) (valid : x.Valid ∧ x.tag ∈ d.tags) (rest : Inputs ks vs) :
    Inputs (.union d :: ks) (.union x :: vs)
  | array {ks vs} {e : Element} (xs : List e.carrier) (valid : e.accepts xs) (rest : Inputs ks vs) :
    Inputs (.array e :: ks) (.array e xs :: vs)
  | labels {ks vs} {d : Labels} (s : List UInt16) (valid : s ∈ d.values) (rest : Inputs ks vs) :
    Inputs (.labels d :: ks) (.str s :: vs)
  | record {ks vs} {s : Schema} (x : s.Payload) (valid : s.Valid x) (rest : Inputs ks vs) :
    Inputs (.record s :: ks) (.record s x :: vs)

def All : List Kind → (List Datum → Prop) → Prop
  | [], p => p []
  | .big :: ks, p => ∀ x : Int, All ks fun vs => p (.big x :: vs)
  | .bool :: ks, p => ∀ x : Bool, All ks fun vs => p (.bool x :: vs)
  | .str :: ks, p => ∀ x : List UInt16, JSText.Valid x → All ks fun vs => p (.str x :: vs)
  | .num :: ks, p => ∀ x : JSNumber, x.Valid → All ks fun vs => p (.num x :: vs)
  | .union d :: ks, p => ∀ x : Value, (x.Valid ∧ x.tag ∈ d.tags) → All ks fun vs => p (.union x :: vs)
  | .array e :: ks, p => ∀ xs : List e.carrier, e.accepts xs → All ks fun vs => p (.array e xs :: vs)
  | .labels d :: ks, p => ∀ s : List UInt16, s ∈ d.values → All ks fun vs => p (.str s :: vs)
  | .record s :: ks, p => ∀ x : s.Payload, s.Valid x → All ks fun vs => p (.record s x :: vs)

theorem all_iff (ks : List Kind) (p : List Datum → Prop) :
    All ks p ↔ ∀ vs, Inputs ks vs → p vs := by
  induction ks generalizing p with
  | nil =>
    constructor
    · intro h vs hv; cases hv; exact h
    · intro h; exact h [] .nil
  | cons k ks ih =>
    constructor
    · intro h vs hv
      cases hv with
      | big x rest => exact (ih (fun xs => p (.big x :: xs))).mp (h x) _ rest
      | bool b rest => exact (ih (fun xs => p (.bool b :: xs))).mp (h b) _ rest
      | str s valid rest => exact (ih (fun xs => p (.str s :: xs))).mp (h s valid) _ rest
      | num x valid rest => exact (ih (fun xs => p (.num x :: xs))).mp (h x valid) _ rest
      | union x valid rest => exact (ih (fun xs => p (.union x :: xs))).mp (h x valid) _ rest
      | labels x valid rest => exact (ih (fun xs => p (.str x :: xs))).mp (h x valid) _ rest
      | @record _ _ s x valid rest => exact (ih (fun xs => p (.record s x :: xs))).mp (h x valid) _ rest
      | @array _ _ e x valid rest => exact (ih (fun xs => p (.array e x :: xs))).mp (h x valid) _ rest
    · intro h
      cases k with
      | big => exact fun x => (ih _).mpr (fun _ rest => h _ (.big x rest))
      | bool => exact fun b => (ih _).mpr (fun _ rest => h _ (.bool b rest))
      | str => exact fun s valid => (ih _).mpr (fun _ rest => h _ (.str s valid rest))
      | num => exact fun x ok => (ih _).mpr (fun _ rest => h _ (.num x ok rest))
      | union => exact fun x ok => (ih _).mpr (fun _ rest => h _ (.union x ok rest))
      | labels => exact fun x ok => (ih _).mpr (fun _ rest => h _ (.labels x ok rest))
      | record => exact fun x ok => (ih _).mpr (fun _ rest => h _ (.record x ok rest))
      | array => exact fun x ok => (ih _).mpr (fun _ rest => h _ (.array x ok rest))

def signatureOf (text : List Nat) (ds : List Coverage.Decl) (id : Nat) :
    Option (List Kind × Kind) :=
  (read text ds id).map (fun f => (f.params.map Prod.snd, f.result))

def CorrectPair (text : List Nat) (ds : List Coverage.Decl) (body post : Nat) : Prop :=
  ∃ params result,
    signatureOf text ds body = some (params, result) ∧
    signatureOf text ds post = some (params ++ [result], .bool) ∧
    ∀ inputs, Inputs params inputs → judge text ds body post inputs = some .accepted

theorem pair_iff {text : List Nat} {ds : List Coverage.Decl} {i j : Nat}
    {params : List Kind} {result : Kind}
    (body : signatureOf text ds i = some (params, result))
    (post : signatureOf text ds j = some (params ++ [result], .bool)) :
    All params (fun args => judge text ds i j args = some .accepted) ↔
      CorrectPair text ds i j := by
  rw [all_iff]
  constructor
  · intro h; exact ⟨params, result, body, post, h⟩
  · rintro ⟨ps, r, hp, _, h⟩
    rw [body] at hp
    cases hp
    exact h

end Source.Scalar

namespace Source
open Coverage

def Header.decl (h : Header) (id : Nat) : Decl :=
  ⟨id, h.name, h.predicate, h.binding, h.parameters⟩

def declarationsOf (text : List Nat) : Option (List Decl) :=
  (bindings text).map (fun hs => hs.zipIdx.map fun (h, i) => h.decl i)

def tasks (ds : List Decl) : List Task :=
  ds.filterMap fun d =>
    if d.predicate then some (.guard d.id)
    else if suffix.isSuffixOf d.name then none
    else (ds.find? (fun other => other.name == d.name ++ suffix)).map
      (fun post => .pair d.id post.id)

def Law (text : List Nat) (ds : List Decl) : Task → Prop
  | .guard i => GuardCorrect text ds i
  | .pair i j => Scalar.CorrectPair text ds i j

def ProgramCorrect (text : List Nat) : Prop :=
  ∃ ds, declarationsOf text = some ds ∧ Covered ds (tasks ds) ∧
    ∀ t ∈ tasks ds, Law text ds t

def Aligned (text : List Nat) (ds : List Decl) : List Claim → Prop
  | [] => True
  | c :: cs => (c.law ↔ Law text ds c.task) ∧ Aligned text ds cs

theorem aligned_iff {text : List Nat} {ds : List Decl} {cs : List Claim}
    (aligned : Aligned text ds cs) :
    Holds cs ↔ ∀ t ∈ cs.map Claim.task, Law text ds t := by
  induction cs with
  | nil => simp [Holds]
  | cons c cs ih =>
    rw [Aligned] at aligned
    simp only [Holds, aligned.1, ih aligned.2, List.map_cons, List.forall_mem_cons]

theorem program_iff {text : List Nat} {ds : List Decl} {cs : List Claim}
    (read : declarationsOf text = some ds)
    (paired : tasks ds = cs.map Claim.task)
    (aligned : Aligned text ds cs) :
    Coverage.Correct ds cs ↔ ProgramCorrect text := by
  unfold ProgramCorrect
  simp only [read, Option.some.injEq]
  rw [Coverage.Correct, aligned_iff aligned]
  constructor
  · rintro ⟨cover, laws⟩
    exact ⟨ds, rfl, paired.symm ▸ cover, by rw [paired]; exact laws⟩
  · rintro ⟨_, rfl, cover, laws⟩
    rw [paired] at cover laws
    exact ⟨cover, laws⟩

theorem source_complete {text : List Nat} (correct : ProgramCorrect text) :
    ∃ ds, declarationsOf text = some ds ∧
      ∀ d ∈ ds, ∃ t ∈ tasks ds, d.id ∈ slots t ∧ Linked ds t ∧ Law text ds t ∧
        ∀ other ∈ tasks ds, d.id ∈ slots other → other = t := by
  obtain ⟨ds, read, covered, laws⟩ := correct
  refine ⟨ds, read, ?_⟩
  intro d hd
  obtain ⟨t, ht, member⟩ := List.mem_flatMap.mp ((exact_ids covered d.id).mpr ⟨d, hd, rfl⟩)
  obtain ⟨_, _, _, distinct, _, linked⟩ := covered
  exact ⟨t, ht, member, linked _ ht, laws _ ht, fun _ ho hs => task_unique distinct ho ht hs member⟩

end Source
