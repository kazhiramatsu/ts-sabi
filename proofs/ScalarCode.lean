import ScalarSyntax

/- Compact numerical witnesses for the result of reading a function.
   Each certificate compares the decoded syntax with a fresh read of the
   entire original file using kernel reduction. The small syntax tree can
   then be reused under arbitrary arguments without re-running the parser. -/
namespace Source.Scalar

abbrev Code := List (List Nat)

def Binary.index : Binary → Nat
  | .orOp => 0
  | .andOp => 1
  | .eq => 2
  | .ne => 3
  | .lt => 4
  | .gt => 5
  | .le => 6
  | .ge => 7
  | .add => 8
  | .sub => 9
  | .mul => 10
  | .div => 11
  | .rem => 12
  | .looseEq => 13
  | .looseNe => 14
  | .coalesce => 15
  | .bitAnd => 16
  | .bitOr => 17
  | .bitXor => 18
  | .shl => 19
  | .shr => 20
  | .ushr => 21
  | .power => 22

def op (n : Nat) : Option Binary :=
  [Binary.orOp, .andOp, .eq, .ne, .lt, .gt, .le, .ge, .add, .sub, .mul, .div, .rem,
   .looseEq, .looseNe, .coalesce, .bitAnd, .bitOr, .bitXor, .shl, .shr, .ushr, .power][n]?

def Expr.encode : Expr → Code → Code
  | .var name, rest => (0 :: name) :: rest
  | .bool b, rest => [1, b.toNat] :: rest
  | .big n, rest => [2, n] :: rest
  | .num n, rest => [3, n] :: rest
  | .str units, rest => (4 :: units.map UInt16.toNat) :: rest
  | .comma x y, rest => x.encode (y.encode ([30] :: rest))
  | .voided e, rest => e.encode ([31] :: rest)
  | .pos e, rest => e.encode ([32] :: rest)
  | .numericValue e, rest => e.encode ([34] :: rest)
  | .numericUpdate up e, rest => e.encode ([33, up.toNat] :: rest)
  | .neg e, rest => e.encode ([5] :: rest)
  | .not e, rest => e.encode ([6] :: rest)
  | .bitNot e, rest => e.encode ([29] :: rest)
  | .binary f a b, rest => a.encode (b.encode ([7, f.index] :: rest))
  | .branch c t e, rest => c.encode (t.encode (e.encode ([8] :: rest)))
  | .bind assign name init body, rest =>
    init.encode (body.encode ((9 :: assign.toNat :: name) :: rest))
  | .field e name, rest => e.encode ((10 :: name) :: rest)
  | .call target args, rest => target.encode (args.encode ([11] :: rest))
  | .argsNil, rest => [12] :: rest
  | .argsCons e es, rest => e.encode (es.encode ([13] :: rest))
  | .natural n k, rest => [14, n, k] :: rest
  | .access x k, rest => x.encode (k.encode ([15] :: rest))
  | .grouped x, rest => x.encode ([16] :: rest)
  | .typeOf x, rest => x.encode ([17] :: rest)
  | .typeIs b tag x, rest => x.encode ((18 :: b.toNat :: tag.map UInt16.toNat) :: rest)
  | .returned k x, rest => x.encode ((19 :: k.encode) :: rest)
  | .array parts, rest => parts.encode ([20] :: rest)
  | .spread x, rest => x.encode ([21] :: rest)
  | .callback name i body, rest => body.encode ((22 :: name.length :: (name ++ i)) :: rest)
  | .callback3 a x i body, rest =>
    body.encode ((28 :: a.length :: x.length :: (a ++ (x ++ i))) :: rest)
  | .iterate indexed acc item seed input step, rest =>
    seed.encode (input.encode (step.encode ((23 :: indexed.toNat :: acc.length :: (acc ++ item)) :: rest)))
  | .search indexed item arr test hit miss, rest =>
    test.encode (hit.encode (miss.encode ((27 :: indexed.toNat :: item.length :: (item ++ arr)) :: rest)))
  | .switchOn k x arms fallback, rest =>
    x.encode (arms.encode (fallback.encode ((24 :: k.encode) :: rest)))
  | .object props, rest => props.encode ([25] :: rest)
  | .property name x, rest => x.encode ((26 :: name) :: rest)

def restore (stack : List Expr) : Code → Option (List Expr)
  | [] => some stack
  | (0 :: name) :: cs => restore (.var name :: stack) cs
  | [1, n] :: cs => restore (.bool (n == 1) :: stack) cs
  | [2, n] :: cs => restore (.big n :: stack) cs
  | [3, n] :: cs => restore (.num n :: stack) cs
  | (4 :: units) :: cs => restore (.str (units.map UInt16.ofNat) :: stack) cs
  | [5] :: cs => do
    let x :: xs := stack | none
    restore (.neg x :: xs) cs
  | [6] :: cs => do
    let x :: xs := stack | none
    restore (.not x :: xs) cs
  | [29] :: cs => do
    let x :: xs := stack | none
    restore (.bitNot x :: xs) cs
  | [7, i] :: cs => do
    let y :: x :: xs := stack | none
    let f ← op i
    restore (.binary f x y :: xs) cs
  | [8] :: cs => do
    let e :: t :: c :: xs := stack | none
    restore (.branch c t e :: xs) cs
  | (9 :: mode :: name) :: cs => do
    let body :: init :: xs := stack | none
    restore (.bind (mode == 1) name init body :: xs) cs
  | (10 :: name) :: cs => do
    let e :: xs := stack | none
    restore (.field e name :: xs) cs
  | [11] :: cs => do
    let args :: target :: xs := stack | none
    restore (.call target args :: xs) cs
  | [12] :: cs => restore (.argsNil :: stack) cs
  | [13] :: cs => do
    let es :: e :: xs := stack | none
    restore (.argsCons e es :: xs) cs
  | [14, n, k] :: cs => restore (.natural n k :: stack) cs
  | [15] :: cs => do
    let k :: x :: xs := stack | none
    restore (.access x k :: xs) cs
  | [16] :: cs => do
    let x :: xs := stack | none
    restore (.grouped x :: xs) cs
  | [17] :: cs => do
    let x :: xs := stack | none
    restore (.typeOf x :: xs) cs
  | (18 :: b :: tag) :: cs => do
    let x :: xs := stack | none
    restore (.typeIs (b == 1) (tag.map UInt16.ofNat) x :: xs) cs
  | (19 :: code) :: cs => do
    let x :: xs := stack | none
    let k ← Kind.decode code
    restore (.returned k x :: xs) cs
  | [20] :: cs => do
    let parts :: xs := stack | none
    restore (.array parts :: xs) cs
  | [21] :: cs => do
    let x :: xs := stack | none
    restore (.spread x :: xs) cs
  | (22 :: n :: names) :: cs => do
    let body :: xs := stack | none
    restore (.callback (names.take n) (names.drop n) body :: xs) cs
  | (23 :: mode :: n :: names) :: cs => do
    let step :: input :: seed :: xs := stack | none
    restore (.iterate (mode == 1) (names.take n) (names.drop n) seed input step :: xs) cs
  | (24 :: code) :: cs => do
    let fallback :: arms :: x :: xs := stack | none
    let k ← Kind.decode code
    restore (.switchOn k x arms fallback :: xs) cs
  | [25] :: cs => do
    let props :: xs := stack | none
    restore (.object props :: xs) cs
  | (26 :: name) :: cs => do
    let x :: xs := stack | none
    restore (.property name x :: xs) cs
  | (27 :: mode :: n :: names) :: cs => do
    let miss :: hit :: test :: xs := stack | none
    restore (.search (mode == 1) (names.take n) (names.drop n) test hit miss :: xs) cs
  | [30] :: cs => do
    let y :: x :: xs := stack | none
    restore (.comma x y :: xs) cs
  | [31] :: cs => do
    let x :: xs := stack | none
    restore (.voided x :: xs) cs
  | [34] :: cs => do
    let x :: xs := stack | none
    restore (.numericValue x :: xs) cs
  | [33, up] :: cs => do
    let x :: xs := stack | none
    restore (.numericUpdate (up == 1) x :: xs) cs
  | [32] :: cs => do
    let x :: xs := stack | none
    restore (.pos x :: xs) cs
  | (28 :: n :: m :: names) :: cs => do
    let body :: xs := stack | none
    let tail := names.drop n
    restore (.callback3 (names.take n) (tail.take m) (tail.drop m) body :: xs) cs
  | _ => none

theorem restore_expr (e : Expr) (stack : List Expr) (cs : Code) :
    restore stack (e.encode cs) = restore (e :: stack) cs := by
  induction e generalizing stack cs with
  | var | big | num | natural | argsNil => rfl
  | bool b => cases b <;> rfl
  | str units =>
    have eq : (units.map UInt16.toNat).map UInt16.ofNat = units := by
      induction units <;> simp_all
    rw [Expr.encode, restore, eq]
  | typeIs b tag _ ih =>
    have eq : (tag.map UInt16.toNat).map UInt16.ofNat = tag := by
      induction tag <;> simp_all
    rw [Expr.encode, ih, restore]
    simp only [eq]
    cases b <;> rfl
  | returned k _ ih =>
    rw [Expr.encode, ih, restore, Kind.decode_encode]
    rfl
  | switchOn k _ _ _ ih jh kh =>
    rw [Expr.encode, ih, jh, kh, restore, Kind.decode_encode]
    rfl
  | iterate indexed acc item seed input step ih jh kh =>
    rw [Expr.encode, ih, jh, kh]
    change restore (.iterate (indexed.toNat == 1) ((acc ++ item).take acc.length)
      ((acc ++ item).drop acc.length) seed input step :: stack) cs = _
    rw [List.take_left, List.drop_left]
    cases indexed <;> rfl
  | search indexed item array test hit miss ih jh kh =>
    rw [Expr.encode, ih, jh, kh]
    change restore (.search (indexed.toNat == 1) ((item ++ array).take item.length)
      ((item ++ array).drop item.length) test hit miss :: stack) cs = _
    rw [List.take_left, List.drop_left]
    cases indexed <;> rfl
  | callback name i body ih =>
    rw [Expr.encode, ih]
    change restore (.callback ((name ++ i).take name.length) ((name ++ i).drop name.length) body :: stack) cs = _
    rw [List.take_left, List.drop_left]
  | callback3 a x i body ih =>
    rw [Expr.encode, ih]
    let names := a ++ (x ++ i)
    change restore (.callback3 (names.take a.length) ((names.drop a.length).take x.length)
      ((names.drop a.length).drop x.length) body :: stack) cs = _
    simp only [names, List.take_left, List.drop_left]
  | numericUpdate up _ ih => rw [Expr.encode, ih]; cases up <;> rfl
  | numericValue _ ih | pos _ ih | voided _ ih | object _ ih | property _ _ ih
  | array _ ih | spread _ ih | neg _ ih | not _ ih | bitNot _ ih | typeOf _ ih | grouped _ ih | field _ _ ih =>
    rw [Expr.encode, ih]; rfl
  | binary f _ _ ih jh => rw [Expr.encode, ih, jh]; cases f <;> rfl
  | branch _ _ _ ih jh kh => rw [Expr.encode, ih, jh, kh]; rfl
  | bind assign _ _ _ ih jh => rw [Expr.encode, ih, jh]; cases assign <;> rfl
  | comma _ _ ih jh | access _ _ ih jh | call _ _ ih jh | argsCons _ _ ih jh => rw [Expr.encode, ih, jh]; rfl

def encodeParam (p : List Nat × Kind) : List Nat :=
  p.1.length :: p.1 ++ p.2.encode

def Function.encode (f : Function) : Code :=
  (f.params.length :: f.result.encode) :: f.params.map encodeParam ++ f.body.encode []

def param : List Nat → Option (List Nat × Kind)
  | n :: cs => (Kind.decode (cs.drop n)).map (cs.take n, ·)
  | [] => none

def decode : Code → Option Function
  | (arity :: result) :: code => do
    let ty ← Kind.decode result
    let ps ← (code.take arity).mapM param
    let [e] ← restore [] (code.drop arity) | none
    some ⟨ps, ty, e⟩
  | _ => none

private theorem decode_params (ps : List (List Nat × Kind)) :
    (ps.map encodeParam).mapM param = some ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨name,k⟩ := p
    rw [List.map_cons, List.mapM_cons, ih]
    simp [encodeParam, param, Kind.decode_encode]

theorem decode_function (f : Function) : decode f.encode = some f := by
  rcases f with ⟨ps, k, e⟩
  let args := ps.map encodeParam
  have len : args.length = ps.length := List.length_map ..
  change decode ((ps.length :: k.encode) :: (args ++ e.encode [])) = _
  rw [decode, Kind.decode_encode, ← len, List.take_left, List.drop_left, restore_expr]
  change ((some k).bind fun ty => (args.mapM param).bind fun params =>
    some (Function.mk params ty e)) = _
  rw [show args.mapM param = some ps from decode_params ps]
  rfl

end Source.Scalar
