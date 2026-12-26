import AsyncGeneratorConsume
import AsyncRead

/- A closed bigint consumer over a private async generator. The iterator
   never escapes and the block cannot invoke code or mutate objects.
   The optional accumulator is local to the loop and its final return.
   No exception binding is exposed to an optional catch clause. -/
namespace ECMA.AsyncGenerators.Consumer
open Objects
open AsyncFunctions (Arithmetic Condition)

inductive Statement where
  | done
  | skip
  | leave
  | assign (value : Arithmetic) (rest : Statement)
  | ret (value : Arithmetic)
  | raise (reason : Arithmetic)
  | branch (condition : Condition) (yes no rest : Statement)
  deriving DecidableEq

def Statement.eval (env : Int → Effect.Store) (finish : Int → Int)
    (next : Int → Visit) (acc : Int) : Statement → Visit
  | .done => next acc
  | .skip => .more acc
  | .leave => .stop (.ok (finish acc))
  | .assign value rest => rest.eval env finish next (value.eval (env acc))
  | .ret value => .stop (.ok (value.eval (env acc)))
  | .raise reason => .stop (.error (.thrown (.big (reason.eval (env acc)))))
  | .branch cond yes no rest =>
    let tail := fun a => rest.eval env finish next a
    if cond.eval (env acc) then yes.eval env finish tail acc else no.eval env finish tail acc

structure File where
  producer : Generators.File
  name : Ident
  param : Ident
  accumulator : Option Ident
  initial : Arithmetic
  item : Ident
  body : Statement
  finish : Arithmetic
  handler : Option Arithmetic
  postInput : Ident
  postResult : Ident
  post : Condition
  deriving DecidableEq

def File.locals (f : File) (x : Int) : Effect.Store := Effect.put (fun _ => 0) f.param x

def File.scope (f : File) (x acc : Int) : Effect.Store :=
  match f.accumulator with
  | none => f.locals x
  | some a => Effect.put (f.locals x) a acc

def File.policy (f : File) (x : Int) : Policy :=
  let after := fun acc => f.finish.eval (f.scope x acc)
  let visit := fun acc v =>
    f.body.eval (fun a => Effect.put (f.scope x a) f.item v) after .more acc
  ⟨visit,after⟩

def File.init (f : File) (x : Int) := f.initial.eval (f.locals x)
def File.fallback (f : File) (x : Int) := f.handler.map fun e => e.eval (f.locals x)

def File.output (f : File) (x : Int) :=
  Consumer.output f.producer.code x (f.policy x) (f.init x) (f.fallback x)

def File.args (f : File) (x y : Int) :=
  Effect.put (Effect.put (fun _ => 0) f.postInput x) f.postResult y

def File.judge (f : File) (x : Int) : Bool :=
  match f.output x with
  | some (.ok y) => f.post.eval (f.args x y)
  | _ => false

def File.Meets (f : File) (x y : Int) : Prop :=
  Effect.Evaluates [f.postInput,f.postResult] [] (f.args x y) f.post.expr (.ok (.bool true))

end ECMA.AsyncGenerators.Consumer
