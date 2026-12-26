import ObjectClass

/- TypeScript decorators (non-legacy, __esDecorate semantics). The
   TC39 proposal returned to stage 2.7 in May 2026. This module does
   not assert that these algorithms belong to a published ES edition.
   https://github.com/tc39/notes/blob/main/meetings/2026-05/may-19.md#decorators-for-stage-27
   https://github.com/tc39/proposal-decorators#decorator-api
   https://github.com/tc39/proposal-decorators#adding-initialization-logic-with-addinitializer
   https://github.com/microsoft/tslib/blob/main/tslib.es6.mjs (__esDecorate)
   The host supplies already evaluated decorator expressions, callable
   bodies and a normalized result. Accessor results in this fragment are
   ordinary records without getters. Context metadata is not observed.
   Every invocation opens a separate addInitializer window. No context
   escapes to another decorator, so the TS helper's shared done flag at
   the end of a decorator list cannot be observed between callbacks. -/
namespace ECMA.Decorators
open Objects

inductive Kind where
  | classDecl
  | method
  | accessor
  deriving DecidableEq

inductive Target (α : Type) where
  | classDecl (constructor : α)
  | method (value : α)
  | accessor (get set : α)

def Target.kind : Target α → Kind
  | .classDecl _ => .classDecl
  | .method _ => .method
  | .accessor _ _ => .accessor

structure Site where
  name : List Nat
  isStatic : Bool := false
  isPrivate : Bool := false

structure Context (α : Type) where
  site : Site
  kind : Kind
  active : Bool := true
  extra : List α := []

def Context.close (ctx : Context α) : Context α := {ctx with active := false}

-- none denotes a non-callable argument. A missing callback is invalid.
def Context.add (ctx : Context α) (fn : Option α) : Except Abrupt (Context α) := do
  if !ctx.active then throw (.error .typeError)
  let some f := fn | throw (.error .typeError)
  return {ctx with extra := ctx.extra ++ [f]}

theorem closed (ctx : Context α) (candidate : Option α) :
    ctx.close.add candidate = .error (.error .typeError) := by rfl

theorem not_callable (ctx : Context α) :
    ctx.add none = .error (.error .typeError) := by
  cases h : ctx.active <;> simp [Context.add,h] <;> rfl

theorem added {ctx : Context α} (openNow : ctx.active = true) (fn : α) :
    ctx.add (some fn) = .ok {ctx with extra := ctx.extra ++ [fn]} := by
  simp [Context.add,openNow] <;> rfl

-- A missing or undefined property leaves the old operation intact.
-- A malformed property or unrelated return value yields invalid.
inductive Change (α : Type) where
  | preserve
  | replace (value : α)
  | accessor (get set init : Option α)
  | invalid

inductive Body (α : Type) where
  | finish (change : Change α)
  | add (fn : Option α) (later : Body α)
  | raise (error : Abrupt)

def Body.respond (ctx : Context α) : Body α → Except Abrupt (Context α × Change α)
  | .finish change => .ok (ctx.close,change)
  | .add fn later => do
    let next ← ctx.add fn
    later.respond next
  | .raise error => .error error

theorem Body.inactive (ctx : Context α) (body : Body α) {after : Context α} {change : Change α}
    (ok : body.respond ctx = .ok (after,change)) : after.active = false := by
  induction body generalizing ctx with
  | finish => cases ok; rfl
  | raise => cases ok
  | add fn later ih =>
    rw [respond] at ok
    cases hit : ctx.add fn with
    | error => rw [hit] at ok; cases ok
    | ok state => rw [hit] at ok; exact ih state ok

theorem Body.refuse_late (ctx : Context α) (body : Body α) {after : Context α} {change : Change α}
    (ok : body.respond ctx = .ok (after,change)) (candidate : Option α) :
    after.add candidate = .error (.error .typeError) := by
  simp [Context.add,body.inactive ctx ok] <;> rfl

structure Decorated (α δ : Type) where
  target : Target α
  initial : List α := []
  extra : List α := []
  calls : List δ := []

def Decorated.update (d : Decorated α δ) : Change α → Except Abrupt (Decorated α δ)
  | .preserve => .ok d
  | .replace fn =>
    match d.target with
    | .method _ => .ok {d with target := .method fn}
    | .classDecl _ => .ok {d with target := .classDecl fn}
    | .accessor _ _ => .error (.error .typeError)
  | .accessor get set init =>
    match d.target with
    | .accessor oldGet oldSet =>
      .ok {d with target := .accessor (get.getD oldGet) (set.getD oldSet)
                  initial := init.toList ++ d.initial}
    | _ => .error (.error .typeError)
  | .invalid => .error (.error .typeError)

theorem Decorated.same_kind {d e : Decorated α δ} {change : Change α}
    (hit : d.update change = .ok e) :
    e.target.kind = d.target.kind ∧ e.extra = d.extra ∧ e.calls = d.calls := by
  obtain ⟨target,_,_,_⟩ := d
  cases target <;> cases change <;> simp [update] at hit <;> cases hit <;>
    exact ⟨rfl,rfl,rfl⟩

abbrev Host (α δ : Type) := δ → Target α → Context α → Body α

def Decorated.apply (d : Decorated α δ) (host : Host α δ) (site : Site) (fn : δ) :
    Except Abrupt (Decorated α δ) := do
  let ctx : Context α := ⟨site,d.target.kind,true,[]⟩
  let (after,change) ← (host fn d.target ctx).respond ctx
  let updated ← d.update change
  return {updated with extra := d.extra ++ after.extra, calls := d.calls ++ [fn]}

-- Decorator expressions are supplied in source order. Calls run from
-- the innermost decorator outward. A failure interrupts outer calls.
def decorate (host : Host α δ) (site : Site) (start : Target α) :
    List δ → Except Abrupt (Decorated α δ)
  | [] => .ok {target := start}
  | fn :: rest => do
    let d ← decorate host site start rest
    d.apply host site fn

theorem stopped (host : Host α δ) (site : Site) (start : Target α)
    {rest : List δ} {e : Abrupt} (failed : decorate host site start rest = .error e) (fn : δ) :
    decorate host site start (fn :: rest) = .error e := by rw [decorate,failed]; rfl

theorem applied {host : Host α δ} {site : Site} {start : Target α}
    {ds : List δ} {result : Decorated α δ} (ran : decorate host site start ds = .ok result) :
    result.target.kind = start.kind ∧ result.calls = ds.reverse := by
  induction ds generalizing result with
  | nil => cases ran; exact ⟨rfl,rfl⟩
  | cons fn rest ih =>
    cases prior : decorate host site start rest with
    | error => rw [stopped host site start prior] at ran; contradiction
    | ok d =>
      obtain ⟨kind,order⟩ := ih prior
      let ctx : Context α := ⟨site,d.target.kind,true,[]⟩
      rw [decorate,prior] at ran
      change d.apply host site fn = .ok result at ran
      cases response : (host fn d.target ctx).respond ctx with
      | error =>
        unfold Decorated.apply at ran
        dsimp only at ran
        rw [response] at ran
        cases ran
      | ok reply =>
        obtain ⟨after,change⟩ := reply
        unfold Decorated.apply at ran
        dsimp only at ran
        rw [response] at ran
        change (d.update change).map (fun next =>
          {next with extra := d.extra ++ after.extra,calls := d.calls ++ [fn]}) =
            .ok result at ran
        cases update : d.update change with
        | error => rw [update] at ran; cases ran
        | ok next =>
          obtain ⟨same,_,_⟩ := Decorated.same_kind update
          rw [update] at ran
          cases ran
          exact ⟨same.trans kind,by simp [order]⟩

end ECMA.Decorators
