import ClosureFunction
import ObjectDense
import ObjectProxy
import LengthComparison

/- Function.prototype.apply and CreateListFromArrayLike, ECMA-262
   (2025) §§20.2.3.1 and 7.3.19. General array-like reads preserve
   getter order, heap effects and exceptions. The source reader below
   restricts the argument lists to fresh dense tuples. -/
namespace ECMA.Closures
open Objects

def elements (d : Proxy.Dispatch) (source : Ref) : Nat → Nat → Action (List Val)
  | _,0 => ret []
  | i,n+1 => do
    let v ← d.get source (.index i) (.ref source)
    let rest ← elements d source (i+1) n
    ret (v :: rest)

def applyArgs (d : Proxy.Dispatch) : Val → Action (List Val)
  | .prim .null | .prim .undef => ret []
  | .prim _ => typeError
  | .ref source => do
    let length ← d.get source Dense.lengthKey (.ref source)
    elements d source 0 (← Proxy.toLength length)

def applyInvocation (table : Registry α) (d : Proxy.Dispatch) (target self argArray : Val) :
    Action (Invocation α) :=
  match table.lookup target with
  | .error err => abrupt err
  | .ok f => do
    let args ← applyArgs d argArray
    ret (f.route self args)

private theorem exact_length_of_rank (n rank : Nat) (small : n ≤ 2^53-1)
    (finite : (JSNumber.ord rank).isFinite = true)
    (convert : (JSNumber.ord rank).asInt = n) :
    Proxy.numberLength (.ord rank) = n := by
  rw [Proxy.numberLength,finite,convert]
  simp [JSNumber.negative,Nat.min_eq_left small]
  exact fun impossible => False.elim ((Int.not_lt.mpr (Int.natCast_nonneg _)) impossible)

theorem length_exact (n : Nat) (bound : n < 4294967296) :
    Proxy.numberLength (.fromBig n) = n := by
  have small : n ≤ 2^53 := Nat.le_trans (Nat.le_of_lt bound) (by decide)
  have finite := JSNumber.integer_finite (JSNumber.integer_fromBig (n : Int) small)
  have convert := JSNumber.asInt_fromBig (n : Int) small
  obtain ⟨m,eq,_⟩ := JSNumber.length_rank n small
  rw [eq] at finite convert ⊢
  exact exact_length_of_rank n m (Nat.le_trans (Nat.le_of_lt bound) (by decide)) finite convert

section
variable {α : Type} {table : Registry α} {f : Callable α} {target : Val}
    {p : Ref} {d : Proxy.Dispatch} {h h' : Heap} {err : Abrupt} {events : List Objects.Event}
    {proto : Option Ref} {args : List Val}

theorem invalid_apply (bad : table.lookup target = .error err) (d : Proxy.Dispatch)
    (self array : Val) : applyInvocation table d target self array = abrupt err := by
  simp [applyInvocation,bad]

theorem apply_nullish (ok : table.lookup target = .ok f) (self : Val) (d : Proxy.Dispatch) :
    applyInvocation table d target self .undef h = some ⟨h,.ok (f.route self []),[]⟩ ∧
    applyInvocation table d target self (.prim .null) h = some ⟨h,.ok (f.route self []),[]⟩ := by
  rw [applyInvocation,applyInvocation,ok]
  exact ⟨rfl,rfl⟩

theorem length_abrupt (bad : d.get p Dense.lengthKey (.ref p) h = some ⟨h',.error err,events⟩) :
    applyArgs d (.ref p) h = some ⟨h',.error err,events⟩ := bind_error bad _

theorem element_abrupt {i : Nat} (n : Nat)
    (bad : d.get p (.index i) (.ref p) h = some ⟨h',.error err,events⟩) :
    elements d p i (n+1) h = some ⟨h',.error err,events⟩ := bind_error bad _

theorem elements_exact (d : Proxy.Dispatch) (p : Ref) (h : Heap) (start : Nat) (xs : List Val)
    (reads : ∀ i v, xs[i]? = some v →
      d.get p (.index (start+i)) (.ref p) h = some ⟨h,.ok v,[]⟩) :
    elements d p start xs.length h = some ⟨h,.ok xs,[]⟩ := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    have head := reads 0 x rfl
    rw [Nat.add_zero] at head
    have tail := ih (start+1) (by
      intro i v hit
      rw [show start+1+i = start+(i+1) by omega]
      exact reads (i+1) v hit)
    simp [elements,Bind.bind,bindAction,head,tail,ret]

theorem dense_args (hooks : Hooks) (callable : Ref → Bool) (fuel : Nat)
    (shape : h p = Dense.arrayObject proto args) (small : args.length < 4294967296) :
    applyArgs (Proxy.ordinary hooks callable (fuel+1)) (.ref p) h = some ⟨h,.ok args,[]⟩ := by
  let d := Proxy.ordinary hooks callable (fuel+1)
  have length : d.get p Dense.lengthKey (.ref p) h =
      some ⟨h,.ok (.prim (.num (.fromBig args.length))),[]⟩ := Dense.get_length hooks shape fuel
  have loaded := elements_exact d p h 0 args (by
    intro i v hit
    rw [Nat.zero_add]
    exact Dense.get_index hooks shape hit fuel)
  have count : Proxy.toLength (.prim (.num (.fromBig args.length))) h =
      some ⟨h,.ok args.length,[]⟩ := by
    change ret (Proxy.numberLength (.fromBig args.length)) h = _
    rw [length_exact _ small]
    rfl
  change applyArgs d (.ref p) h = _
  rw [applyArgs]
  exact bind_ok length (bind_ok count loaded)

theorem apply_dense (ok : table.lookup target = .ok f) (hooks : Hooks) (callable : Ref → Bool)
    (fuel : Nat) (self : Val) (shape : h p = Dense.arrayObject proto args)
    (small : args.length < 4294967296) :
    applyInvocation table (Proxy.ordinary hooks callable (fuel+1)) target self (.ref p) h =
      some ⟨h,.ok (f.route self args),[]⟩ := by
  rw [applyInvocation,ok]
  exact bind_ok (dense_args hooks callable fuel shape small) rfl

end
end ECMA.Closures
