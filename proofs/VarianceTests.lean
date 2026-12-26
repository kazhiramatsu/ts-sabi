import VarianceProgram

namespace VarianceTests
open Source
open Source.Variance

private def accepted := letters "
export type Convert<in A, out B> = (a:A) => B;
export type Subscribe<out T> = (notify: (x:T) => void) => void;
export interface Cell<in out T> { get: () => T; set: (x:T) => void; }
export type Fixed<in out T> = { readonly value:T };
export type Phantom<in T> = { T: string };
"

private def summary (f : File) := (f.names,f.verdicts)
private def names := ["Convert","Subscribe","Cell","Fixed","Phantom"].map letters

private theorem checked : (read accepted).map summary =
    some (names,[none,none,none,none,none]) := by decide +kernel

example : ProgramCorrect accepted := by
  obtain ⟨f,decoded,observed⟩ := Option.map_eq_some_iff.mp checked
  have reports : f.verdicts = [none,none,none,none,none] := congrArg Prod.snd observed
  apply (read_iff.mp decoded).allProved
  rw [reports]
  rfl

private def mixed := letters "
export type Sink<out T> = { readonly accept:(arg:T) => void };
export interface Source<in V> { readonly value: V; }
export type Transform<in A, out B> = (x:A) => B;
export type BadNested<in T> = (handler: (x:T) => void) => void;"
private def sink : Witness := ⟨letters "Sink", letters "T", false⟩
private def emitted : Witness := ⟨letters "Source", letters "V", true⟩
private def double : Witness := ⟨letters "BadNested", letters "T", true⟩
private theorem rejected : (read mixed).map summary =
    some (["Sink","Source","Transform","BadNested"].map letters,
      [some sink,some emitted,none,some double]) := by decide +kernel

private theorem parsed : (read mixed).isSome = true := by
  simpa using congrArg Option.isSome rejected

private def file := (read mixed).get parsed
private theorem pair : Corresponds mixed file := read_iff.mp (Option.some_get parsed).symm
private theorem verdicts : file.verdicts = [some sink,some emitted,none,some double] := by
  obtain ⟨f,hit,summaryEq⟩ := Option.map_eq_some_iff.mp rejected
  have fileEq : file = f := Option.some.inj ((Option.some_get parsed).trans hit)
  rw [fileEq]
  exact congrArg Prod.snd summaryEq

example : CounterexampleAt mixed file 0 sink :=
  pair.exposesAt (by rw [verdicts]; rfl)
example : CounterexampleAt mixed file 1 emitted :=
  pair.exposesAt (by rw [verdicts]; rfl)
example : CorrectAt mixed file 2 :=
  pair.correctAt (by rw [verdicts]; rfl)
example : ¬CorrectAt mixed file 3 :=
  pair.refutedAt (w := double) (by rw [verdicts]; rfl)
example : ¬ProgramCorrect mixed :=
  pair.refutedProgram (i := 0) (w := sink) (by rw [verdicts]; rfl)

-- In out is an admissible strengthening of a covariant declaration.
-- It does not force the underlying structural comparison to be invariant.
private def p : Param := ⟨letters "T",.invariant⟩
private def box : Term Param :=
  .record (.property (letters "item") true (.slot p) .empty)

example : Assignable SubtypeOf (box.subst (fun _ => narrow)) (box.subst (fun _ => wide)) :=
  by exact ⟨rfl,rfl,proper.1,trivial⟩
example : ¬p.annotation.allows SubtypeOf narrow wide := fun h => proper.2 h.2

-- A name in a property or parameter binding does not count as a type
-- occurrence. Method members have different parameter rules.
private def unsupported (s : String) := (read (letters s)).isNone
#guard unsupported ""
#guard unsupported "type A<T> = {value:T};"
#guard unsupported "type A<out T, in T> = {value:T};"
#guard unsupported "type A<out T> = T;"
#guard unsupported "type A<out T> = T | string;"
#guard unsupported "type A<out T> = {left:T; left:number};"
#guard unsupported "type A<out in T> = {readonly value:T};"
#guard unsupported "type A<out T> = {left:V};"
#guard unsupported "type A<out T> = {left?:T};"
#guard unsupported "type A<out T> = {put?(x:T):void};"
#guard unsupported "type A<out T> = {put(x:{v:T}):void};"
#guard unsupported "type A<out T> = {put(cb:()=>{v:T}):void};"
#guard unsupported "type A<out T> = {new(x:T):T};"
#guard unsupported "type A<out T> = {put(x:T):void;put(x:number):void};"
#guard unsupported "type A<out T> = (this:T) => string;"
#guard unsupported "type A<out T> = (...x:T[]) => string;"
#guard unsupported "interface A<out T> { get:T; } interface A<out U> { put:U; }"
#guard unsupported "type A<out T> = {get:T}; extra();"
#guard unsupported "type A<out T> = (v:T)=>any;"
#guard unsupported "type A<out T extends string> = {get:T};"
#guard unsupported "type A<out T> = { get:T }; export type B<out U> = {field:T};"
#guard (read (letters "type Field<in T> = { T:string };")).isSome
#guard (read (letters "type Ignore<out T> = (T:string)=>number;")).isSome

-- Same parameter types, distinct variance rules. A method parameter
-- may be related in either direction, but still requires a relation.
private def put (a : Primitive.Ty) : Term Primitive.Ty :=
  .method (letters "put") (.argument (.flexible a) .empty) (.fixed (letters "void")) .empty

example : Assignable SubtypeOf (put narrow) (put wide) :=
  (method_iff _ _ _ _ _ _).mpr ⟨Or.inl proper.1,rfl⟩
example : Assignable SubtypeOf (put wide) (put narrow) :=
  (method_iff _ _ _ _ _ _).mpr ⟨Or.inr proper.1,rfl⟩
example : ¬Assignable SubtypeOf (put narrow) (put (.atom .num)) := by
  intro h
  rcases ((method_iff _ _ _ _ _ _).mp h).1 with bad | bad <;> cases bad

private def methods := letters "
interface Good<out T> { put(x:T): void; }
interface Bad<out T> { put:(x:T) => void; }
type Round<in V> = { roundtrip(x:V): V };
type Watch<in V> = { observe(callback:(x:V)=>void):void };
type Create<out V> = { build(callback:()=>V):void };
type Mixed<Cache,in V> = { read(cache:Cache):Cache; put:(x:V)=>void };"

example : (read methods).map File.verdicts = some [
    none,some ⟨letters "Bad",letters "T",false⟩,
    some ⟨letters "Round",letters "V",true⟩,
    some ⟨letters "Watch",letters "V",true⟩,none,none] := by decide +kernel

end VarianceTests
