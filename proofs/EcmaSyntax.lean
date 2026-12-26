import EcmaIntrinsics

/- Syntax for the execution relation. All bindings of the admitted strict
   modules are immutable, with direct calls. The file of a function and
   its explicit imports form its global lexical environment. A call never
   inherits the local variables or imports of its caller. -/
namespace ECMA
open Primitive

abbrev Ident := List Nat
abbrev Imports := List (Ident × Ident) -- binding, defining module
abbrev Locals := List (Ident × Value)

inductive Expr where
  | lit (v : Value)
  | var (name : Ident)
  | una (op : Unary) (e : Expr)
  | bin (op : Source.Scalar.Binary) (left right : Expr)
  | cond (test yes no : Expr)
  | bind (name : Ident) (init body : Expr)
  | call (name : Ident) (args : List Expr)
  | prim (op : Intrinsic) (args : List Expr)

structure Proc where
  file : Ident
  imports : Imports
  exported : Bool
  name : Ident
  params : List Ident
  body : Expr

abbrev Program := List Proc

def findProc (p : Program) (file name : Ident) : Option Proc :=
  p.find? fun f => f.file == file && f.name == name

def resolve (p : Program) (file : Ident) (imps : Imports) (name : Ident) : Option Proc := do
  match imps.lookup name with
  | none => findProc p file name
  | some fromFile =>
    let f ← findProc p fromFile name
    guard f.exported
    return f

end ECMA
