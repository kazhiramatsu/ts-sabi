import EcmaSyntax

/- The search phase proposes explicit untyped procedures. Each record is
   a stream of natural numbers. Lists start with their length and each
   expression starts with its constructor tag. The certificate checks
   the complete proposed list against a new read of the JavaScript. -/
namespace ECMA
namespace Plan

private def binaryTag : Source.Scalar.Binary → Nat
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

private def unaryTag : Unary → Nat
  | .neg => 0
  | .not => 1
  | .typeOf => 2
  | .bitNot => 3
  | .pos => 4
  | .inc => 5
  | .dec => 6
  | .numeric => 7

private def intrinsicTag : Intrinsic → Nat
  | .objectIs => 0
  | .boolean => 1
  | .isNaN => 2
  | .isFinite => 3
  | .isInteger => 4
  | .isSafeInteger => 5
  | .abs => 6
  | .floor => 7
  | .ceil => 8
  | .trunc => 9
  | .round => 10
  | .max => 11
  | .min => 12
  | .number => 13
  | .bigInt => 14
  | .length => 15
  | .sign => 16
  | .textReceiver => 17
  | .charAt => 18
  | .textAt => 19
  | .charCodeAt => 20
  | .codePointAt => 21
  | .includes => 22
  | .startsWith => 23
  | .endsWith => 24
  | .indexOf => 25
  | .lastIndexOf => 26
  | .slice => 27
  | .substring => 28
  | .concat => 29
  | .textIndex => 30
  | .sequence => 31

def ident (n : Ident) := n.length :: n

def signed (n : Int) := [(decide (n < 0)).toNat, n.natAbs]

private def literal : Primitive.Value → List Nat
  | .undef => [0]
  | .null => [1]
  | .bool b => [2, b.toNat]
  | .big x => 3 :: signed x
  | .num .nan => [4]
  | .num .negZero => [5]
  | .num (.ord x) => 6 :: signed x
  | .str s => 7 :: s.length :: s.map UInt16.toNat
  | .sym k => [8, k]

mutual
  def expr : Expr → List Nat → List Nat
    | .lit v, tail => 0 :: (literal v ++ tail)
    | .var n, tail => 1 :: (ident n ++ tail)
    | .una op e, tail => 2 :: unaryTag op :: expr e tail
    | .bin op l r, tail => 3 :: binaryTag op :: expr l (expr r tail)
    | .cond c t e, tail => 4 :: expr c (expr t (expr e tail))
    | .bind n init body, tail => 5 :: (ident n ++ expr init (expr body tail))
    | .call n args, tail => 6 :: (ident n ++ args.length :: exprs args tail)
    | .prim op args, tail => 7 :: intrinsicTag op :: args.length :: exprs args tail

  private def exprs : List Expr → List Nat → List Nat
    | [], tail => tail
    | x :: xs, tail => expr x (exprs xs tail)
end

def procedure (f : Proc) : List Nat :=
  ident f.file ++ [f.imports.length] ++
    f.imports.flatMap (fun (n, file) => ident n ++ ident file) ++
    [f.exported.toNat] ++ ident f.name ++ [f.params.length] ++
    f.params.flatMap ident ++ expr f.body []

end Plan

def suggest : Option Program → IO Unit
  | none => IO.println "ecma unsupported"
  | some p => do
    for f in p do
      IO.println ("ecma " ++ String.intercalate " " ((Plan.procedure f).map toString))

end ECMA
