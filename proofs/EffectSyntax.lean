import EcmaSyntax

/- A closed module with mutable bigint bindings. Each statement either
   returns or carries the rest of the block. All expression evaluation
   uses the untyped ECMAScript expression language. -/
namespace ECMA.Effect

inductive Stmt where
  | ret (expr : Expr)
  | write (name : Ident) (rhs : Expr) (next : Stmt)
  | bind (name : Ident) (init : Expr) (next : Stmt)
  | branch (test : Expr) (yes no : Stmt)

structure Decl where
  exported : Bool
  name : Ident
  params : List Ident
  body : Stmt

structure Script where
  globals : List (Ident × Int)
  decls : List Decl

def Script.names (m : Script) : List Ident := m.globals.map Prod.fst

def ensures : Ident := [95,101,110,115,117,114,101,115] -- _ensures
def throws : Ident := [95,116,104,114,111,119,115] -- _throws

def specName (x : Ident) : Bool := ensures.isSuffixOf x || throws.isSuffixOf x

def Stmt.writes : Stmt → List Ident
  | .ret _ => []
  | .write x _ next => x :: next.writes
  | .bind _ _ next => next.writes
  | .branch _ yes no => yes.writes ++ no.writes

end ECMA.Effect
