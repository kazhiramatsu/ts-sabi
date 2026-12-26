import EcmaPureTextIndexBox

/- For the numeric keys accepted by a checked string lookup, verify the
   conversion to a property name. In the valid string range, Number::toString
   uses decimal digits, including "0" for either sign of zero. BigInt uses
   the same digits. Compare the intrinsic converter and the independent
   object-key encoder for every such index (ECMA-262 2025 §§6.1.6.1.20,
   7.1.19 and 10.4.3.5). No floating-point printer is assumed for other
   numbers, and no 32-bit array-index bound is imposed on a string. -/
namespace ECMA.Purity.Text.IndexBox
open Objects Primitive
set_option exponentiation.threshold 4096

private def ascii (s : String) : JSText.Units :=
  s.toList.map fun c => c.toNat.toUInt16

private theorem decimal (fuel i : Nat) (tail : List Char) :
    Key.digits fuel i (tail.map fun c => c.toNat.toUInt16) =
      (Nat.toDigitsCore 10 fuel i tail).map (fun c => c.toNat.toUInt16) := by
  induction fuel generalizing i tail with
  | zero => rfl
  | succ fuel ih =>
    rw [Key.digits, Nat.toDigitsCore]
    by_cases h : i < 10
    · simp only [ite_eq_left h, Nat.div_eq_of_lt h, ite_true, List.map_cons,
        Nat.toNat_digitChar_of_lt_ten (show i % 10 < 10 by omega)]
    · have nonzero : i / 10 ≠ 0 := by omega
      rw [ite_eq_right h,ite_eq_right nonzero]
      have next := ih (i / 10) ((i % 10).digitChar :: tail)
      rw [List.map_cons,Nat.toNat_digitChar_of_lt_ten (show i % 10 < 10 by omega)] at next
      exact next

theorem encoded (i : Nat) :
    Key.index i = .str ((toString (i : Int)).toList.map fun c => c.toNat.toUInt16) := by
  have repr : toString (i : Int) = i.repr := rfl
  rw [Key.index,repr,Nat.toList_repr,Nat.toDigits]
  exact congrArg Key.str (decimal _ _ [])

-- Each key in the string domain fits into at most sixteen decimal digits.
private theorem bounded {i : Nat} (small : i < JSText.limit) :
    JSText.Valid (ascii (toString (i : Int))) := by
  have repr : toString (i : Int) = i.repr := rfl
  have len : i.repr.length ≤ 16 :=
    (Nat.length_repr_le_iff (by decide)).mpr (Nat.lt_trans small (by decide))
  unfold JSText.Valid ascii
  rw [repr,List.length_map,String.length_toList]
  exact Nat.lt_of_le_of_lt len (by decide)

private theorem numeric {n : JSNumber} {i : Nat} (pos : n.Position i) :
    n.ExactInteger i := by
  obtain ⟨r,raw,ge,lt,units⟩ := pos
  refine ⟨r,raw,lt,?_⟩
  simp [JSNum.unscale,JSNum.signed,Int.not_lt.mpr ge,units]

theorem property {key : Value} {i : Nat} (pos : Index key i) (small : i < JSText.limit) :
    (Intrinsic.textUnits key).map Key.str = some (.index i) := by
  rw [encoded]
  cases key <;> simp only [Index] at pos <;> try contradiction
  case big z =>
    obtain ⟨nonneg,rfl⟩ := pos
    have eq : z = z.toNat := (Int.toNat_of_nonneg nonneg).symm
    change (if JSText.Valid (ascii (toString z)) then some (ascii (toString z)) else none).map Key.str = _
    have len := bounded small
    rw [← eq] at len ⊢
    rw [ite_eq_left len]
    rfl
  case num n =>
    have exactInt := numeric pos
    have safe := (JSNumber.safe_spec n).mpr ⟨i,exactInt,small⟩
    have num := JSNumber.exact_unique (n.integer_exact (JSNumber.exact_integer exactInt)) exactInt
    rw [Intrinsic.textUnits,ite_eq_left safe,num]
    · rfl
    · rintro rfl
      obtain ⟨_,absurd,_⟩ := pos
      contradiction

-- Reading with the converted key agrees with the machine. No getter
-- is called, and all heaps, prototypes and hook implementations are allowed.
theorem reached_key {p : Program} {f : Proc} {vs done : List Value}
    {c : Completion} {ρ : Env} {k : Stack}
    (trace : CleanRun p (start f vs) c)
    (path : Scope.Visited p f vs (.args ρ (.prim .textIndex) done [] k))
    (ok : LiteralsValid p) (member : f ∈ p) (inputs : ∀ x ∈ vs, x.Valid) :
    ∃ key units i u name, done = [key,.str units] ∧ Index key i ∧ units[i]? = some u ∧
      Intrinsic.textUnits key = some name ∧ Key.index i = .str name ∧
      native .textIndex done.reverse = some (.ok (.str [u])) ∧
      ∀ s x proto hooks fuel,
        let wrapped := put s x (projected units proto)
        ordinaryGet hooks (fuel+1) x (.str name) (.prim (.str units)) wrapped =
          some ⟨wrapped,.ok (.prim (.str [u])),[]⟩ := by
  obtain ⟨key,units,i,rfl,pos,lt,small,u,hit,read⟩ :=
    trace.indexed_valid path ok member inputs
  have spelling := property pos small
  obtain ⟨name,rendered,equal⟩ := Option.map_eq_some_iff.mp spelling
  rw [List.getElem?_eq_getElem lt] at hit
  obtain rfl := Option.some.inj hit
  refine ⟨key,units,i,units[i],name,rfl,pos,List.getElem?_eq_getElem lt,rendered,equal.symm,read,?_⟩
  rw [equal]
  exact in_bounds lt

-- String indexing extends beyond the largest ECMAScript array index.
example : (Key.index 4294967295).arrayIndex = none ∧
    (Intrinsic.textUnits (.big 4294967295)).map Key.str = some (.index 4294967295) :=
  ⟨Key.arrayIndex_overflow (by decide),property ⟨by decide,rfl⟩ (by decide)⟩

example : (Intrinsic.textUnits (.num .negZero)).map Key.str = some (.str [48]) :=
  property (i := 0) (key := .num .negZero)
    ((JSNumber.position_iff .negZero 0).mp (by decide +kernel)) (by decide)

end ECMA.Purity.Text.IndexBox
