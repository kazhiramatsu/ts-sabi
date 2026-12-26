import EcmaSyntax

/- §13.3.9. An optional chain is a sequence of property accesses and
   direct calls. Only the receiver is evaluated before a nullish test.
   Parenthesized results become a fresh base expression in the reader.
   The temporary names are internal and cannot be JavaScript bindings. -/
namespace ECMA.Optional
open Primitive

inductive Link where
  | short (slot : Ident)
  | length
  | index (key : Expr)
  | method (op : Intrinsic) (args : List Expr)
  | optionalCall (slot : Ident) (op : Intrinsic) (args : List Expr)

def lower (base : Expr) : List Link → Expr
  | [] => base
  | .short slot :: rest =>
    .bind slot base (.cond (.bin .looseEq (.var slot) (.lit .null)) (.lit .undef)
      (lower (.var slot) rest))
  | .length :: rest => lower (.prim .length [base]) rest
  | .index key :: rest => lower (.prim .textIndex [base, key]) rest
  | .method op args :: rest => lower (.prim op (.prim .textReceiver [base] :: args)) rest
  | .optionalCall slot op args :: rest =>
    -- The named method is present only on a string under the unmodified
    -- primitive prototypes. A nullish base here is a strict access error.
    .bind slot (.prim .textReceiver [base])
      (.cond (.bin .eq (.una .typeOf (.var slot)) (.lit (.str (typeName (.str [])))))
        (lower (.prim op (.var slot :: args)) rest) (.lit .undef))

def marker (name : Ident) : Bool := name.head? == some 0

theorem marker_unbindable {name : Ident} (reserved : marker name = true) :
    name.all Source.wordUnit = false := by
  cases name with
  | nil => cases reserved
  | cons x xs =>
    simp [marker] at reserved
    subst x
    rfl

-- A checkable capture condition. The generated slot may not occur
-- in an independently evaluated argument or key on the guarded suffix.
mutual
  def avoids (name : Ident) : Expr → Bool
    | .lit _ => true
    | .var x => x != name
    | .una _ e => avoids name e
    | .bin _ x y | .bind _ x y => avoids name x && avoids name y
    | .cond t yes no => avoids name t && avoids name yes && avoids name no
    | .prim _ es => argumentsAvoid name es
    | .call x es => x != name && argumentsAvoid name es

  def argumentsAvoid (name : Ident) : List Expr → Bool
    | [] => true
    | e :: es => avoids name e && argumentsAvoid name es
end

def unrelated (slot : Ident) : List Link → Bool
  | [] => true
  | .short _ :: rest | .length :: rest => unrelated slot rest
  | .index key :: rest => avoids slot key && unrelated slot rest
  | .method _ es :: rest | .optionalCall _ _ es :: rest =>
    argumentsAvoid slot es && unrelated slot rest

def hygienic : List Link → Bool
  | [] => true
  | .length :: rest | .index _ :: rest | .method _ _ :: rest => hygienic rest
  | .short x :: rest => unrelated x rest && hygienic rest
  | .optionalCall x _ es :: rest => argumentsAvoid x es && unrelated x rest && hygienic rest

def compile (base : Expr) (links : List Link) : Option Expr :=
  if hygienic links then some (lower base links) else none

theorem compile_iff {base e : Expr} {links : List Link} :
    compile base links = some e ↔ hygienic links = true ∧ e = lower base links := by
  unfold compile
  split
  · rename_i good
    exact ⟨fun h => ⟨good, (Option.some.inj h).symm⟩, fun ⟨_, eq⟩ => congrArg some eq.symm⟩
  · rename_i bad
    exact iff_of_false (by intro h; contradiction) (fun h => bad h.1)

end ECMA.Optional
