import EcmaArrayRangeReverse

/- A selection denotes either a value written by fill or an original
   property, with a flag for materializing a missing property as
   undefined. Composing selectors from right to left tracks the origin
   of an output index without enumerating other array positions. -/
namespace ECMA.Arrays.Sparse.RangeOps
open Primitive Splice

inductive Choice where
  | source (index : Nat) (materialize : Bool)
  | constant (value : Value)

def Choice.read (s : State) : Choice → Option Value
  | .constant v => some v
  | .source i materialize =>
    let old := present s i
    if materialize then some (old.getD .undef) else old

def Choice.inside (length : Nat) : Choice → Prop
  | .constant _ => True
  | .source i _ => i < length

def Choice.compose (first : Nat → Choice) : Choice → Choice
  | .constant v => .constant v
  | .source i materialize =>
    match first i with
    | .constant v => .constant v
    | .source j earlier => .source j (materialize || earlier)

def Method.pick (length i : Nat) : Method → Choice
  | .reverse => .source (length-1-i) false
  | .toReversed => .source (length-1-i) true
  | .copyWithin target start stop => .source (origin (interval length target start stop) i) false
  | .fill value start stop => if covered length start stop i then .constant value else .source i false

def select (length : Nat) : List Method → Nat → Choice
  | [], i => .source i false
  | m :: rest, i => (select length rest i).compose (fun j => m.pick length j)

structure Describes (s t : State) (f : Nat → Choice) : Prop where
  ok : Ordinary t
  length : t.length = s.length
  read : ∀ i, i < s.length → present t i = (f i).read s

variable {s t u : State} {f g : Nat → Choice} {length i : Nat}

theorem Method.inside (m : Method) (h : i < length) : (m.pick length i).inside length := by
  cases m with
  | reverse | toReversed => simp only [pick, Choice.inside]; omega
  | copyWithin => exact origin_bound (interval_fits ..) h
  | fill => rw [pick]; split <;> first | trivial | exact h

theorem Choice.composed {q : Choice} (ok : q.inside length)
    (prior : ∀ j, j < length → (f j).inside length) : (q.compose f).inside length := by
  cases q with
  | constant => trivial
  | source j dense =>
    have h := prior j ok
    rw [compose]
    cases eq : f j <;> rw [eq] at h <;> exact h

theorem select_inside (methods : List Method) (h : i < length) :
    (select length methods i).inside length := by
  induction methods with
  | nil => exact h
  | cons m rest ih => exact Choice.composed ih fun _ bound => m.inside bound

theorem Describes.choice (d : Describes s t f) (q : Choice) (h : q.inside s.length) :
    q.read t = (q.compose f).read s := by
  cases q with
  | constant => rfl
  | source j dense =>
    rw [Choice.read, d.read j h, Choice.compose]
    cases eq : f j with
    | constant => cases dense <;> rfl
    | source i earlier => cases dense <;> cases earlier <;> rfl

theorem Describes.trans (st : Describes s t f) (tu : Describes t u g)
    (bound : ∀ j, j < s.length → (g j).inside s.length) :
    Describes s u (fun j => (g j).compose f) := by
  refine ⟨tu.ok, tu.length.trans st.length, ?_⟩
  intro i h
  rw [tu.read i (st.length ▸ h)]
  exact st.choice _ (bound _ h)

private theorem describe (m : Method) (ok : Ordinary s) (out : m.run s = done t)
    (valid : Ordinary t) (read : ∀ j, j < s.length → present t j = (m.pick s.length j).read s) :
    Describes s t (fun i => m.pick s.length i) := by
  have length := (m.safe ok.toValid).length
  rw [out] at length
  exact ⟨valid,length,read⟩

theorem Method.effect (m : Method) (ok : Ordinary s) :
    ∃ t, m.run s = done t ∧ Describes s t (fun i => m.pick s.length i) := by
  cases m with
  | reverse =>
    obtain ⟨t,out,h,read⟩ := reverse_effect ok
    exact ⟨t,out,describe .reverse ok out h read⟩
  | toReversed =>
    exact ⟨reversed s,rfl,fresh_ordinary ok.toValid.length _,rfl,reverse_copy s⟩
  | copyWithin target start stop =>
    obtain ⟨t,out,h,read⟩ := copy_effect ok (interval s.length target start stop)
    exact ⟨t,out,describe (.copyWithin target start stop) ok out h (fun i _ => read i)⟩
  | fill v start stop =>
    obtain ⟨t,out,h,read⟩ := fill_effect ok v start stop
    refine ⟨t,out,describe (.fill v start stop) ok out h ?_⟩
    intro i _
    rw [read, pick]
    cases covered s.length start stop i <;> rfl

end ECMA.Arrays.Sparse.RangeOps
