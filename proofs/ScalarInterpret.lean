import ScalarIteration
import ScalarSearch
import ScalarSwitch
import ScalarRecords
import ScalarCallbacks
import IndexedReduction
import CapturedLoop

namespace Source.Scalar
open Primitive
variable {ρ σ α : Type}

mutual
def interpretIn {ρ : Type} (ds : List Coverage.Decl) (resolver : Resolver) (env : Env ρ)
    (target : Option Kind) : Expr → Option (Typed ρ)
  | .var name => (lookupValue ds env name).bind (env.atTarget name target)
  | .returned k value => (interpretIn ds resolver env (some k) value).bind (Typed.returned k)
  | .object props => do
    let some (.record s) := target | none
    construct s (← interpretFields ds resolver env props)
  | .array args => do
    let e := match target with | some (.array e) => some e | _ => none
    literal e (← interpretPieces ds resolver env e args)
  | .switchOn k key arms fallback => do
    let t ← interpretIn ds resolver env none key
    let (cases, remaining) ← interpretArms ds resolver env key arms
    let last ← if fallback == .argsNil then some none else
      (interpretIn ds resolver remaining none fallback).map some
    switchOn k t cases last
  | .search indexed item array test hit miss => do
    let .array e xs ← env array | none
    guard (env item).isNone
    let frame := searchFrame env e indexed item array
    let cond ← interpretIn ds resolver frame none test
    let nested := searchHit (refine ds resolver frame test true) indexed item
    let yes ← interpretIn ds resolver nested none hit
    let no ← interpretIn ds resolver env none miss
    searchResult e xs cond yes no
  | .iterate indexed acc item init input update => do
    guard ((env acc).isNone && (env item).isNone)
    let seed ← interpretIn ds resolver env target init
    let s ← seed.kind.element
    let .array e xs ← interpretIn ds resolver env none input | none
    let scope : Env (Frame ρ s e) ← if indexed then do
      let .var name := input | none
      some (indexedFrame env s e acc name item)
    else some (env.reducer s e acc item)
    if let some step := interpretIn ds resolver scope (some s.kind) update then
      return ← runLoop false s e seed xs step
    guard indexed
    let step ← interpretIn ds resolver (scope.withCounter item) (some s.kind) update
    indexedReduction false s e seed xs step
  | .typeIs positive tag x => do
    let g ← readTag tag
    let v ← interpretIn ds resolver env none x
    let t ← v.boxed
    return .bool fun s => Term.unary (t s) (typeCheck positive g)
  | .bool b => some (.bool fun _ => Term.ret b)
  | .big n => some (.big fun _ => Term.ret n)
  | .str s => if JSText.Valid s then some (.str fun _ => Term.ret s) else none
  | .num n | .natural n _ => some (.num fun _ => Term.ret (.ord n))
  | .grouped x => interpretIn ds resolver env target x
  | .access x k => do
    if let .var array := x then
      if let .var i := k then
        if let some item := env.current array i then return item
    let receiver ← interpretIn ds resolver env none x
    if let .record s t := receiver then
      if let .str raw := k then
        guard (JSText.Valid raw)
        return ← readField s t raw (env.remaining x s)
      let .str key ← interpretIn ds resolver env none k | none
      return ← readIndex s t key
    if let .var name := k then
      if let some i := env.position name then return ← accessPosition i receiver
    access x k receiver (← interpretIn ds resolver env none k)
  | .field x name => do
    let receiver ← interpretIn ds resolver env none x
    if let .record s t := receiver then return ← readField s t (fieldKey name) (env.remaining x s)
    guard (name == letters "length")
    let some xs := receiver.sequence | none
    return xs.size
  | .comma x y => do
    let first ← interpretIn ds resolver env none x
    return Typed.discard (← interpretIn ds resolver env target y) first
  | .voided x => do
    let first ← interpretIn ds resolver env none x
    return Typed.discard (.union ⟨.undef, []⟩ (fun _ => Term.ret .undef)) first
  | .numericValue x => do
    match ← interpretIn ds resolver env none x with
    | .big t => some (.big t)
    | .num t => some (.num t)
    | _ => none
  | .numericUpdate up x => do
    match ← interpretIn ds resolver env none x with
    | .big t => some (.big fun s => Term.unary (t s) fun v => if up then v + 1 else v - 1)
    | .num t => some (.num fun s => Term.unary (t s) fun v =>
        if up then v.add (JSNumber.fromBig 1) else v.sub (JSNumber.fromBig 1))
    | _ => none
  | .pos x => do
    let .num t ← interpretIn ds resolver env none x | none
    some (.num t)
  | .neg x => (interpretIn ds resolver env none x).bind Typed.neg
  | .bitNot x => (interpretIn ds resolver env none x).bind Typed.bitNot
  | .not x => do
    let v ← interpretIn ds resolver env none x
    some (.bool fun s => Term.unary (v.condition s) Bool.not)
  | .binary op l r => do
    if op.comparison then
      if let .field x name := l then
        if name == letters "length" then
          if let some left := (← interpretIn ds resolver env none x).sequence then
            if let .field y other := r then
              if other == letters "length" then
                if let some right := (← interpretIn ds resolver env none y).sequence then
                  return compareSizes op left right
            return ← compareKey op true left r (← interpretIn ds resolver env none r)
      if let .field y name := r then
        if name == letters "length" then
          if let some right := (← interpretIn ds resolver env none y).sequence then
            return ← compareKey op false right l (← interpretIn ds resolver env none l)
    if let some m := missing (global ds env (letters "undefined")) op l r then
      let arg ← if m.left then interpretIn ds resolver env none l else interpretIn ds resolver env none r
      let t ← arg.boxed
      return .bool fun s => Term.unary (t s) m.check
    let x ← interpretIn ds resolver env none l
    if op == .andOp || op == .orOp then
      let andOp := op == .andOp
      return ← x.logical andOp (← interpretIn ds resolver (refine ds resolver env l andOp) none r)
    let y ← interpretIn ds resolver env none r
    if op == .coalesce then return ← x.coalesce y
    binary op x y
  | .branch c yes no => do
    let cond ← interpretIn ds resolver env none c
    conditional target cond (← interpretIn ds resolver (refine ds resolver env c true) target yes)
      (← interpretIn ds resolver (refine ds resolver env c false) target no)
  | .bind false [] init body => do
    let receiver ← interpretIn ds resolver env none init
    let scope : Env (ρ × JSText.Units) := push env [] (.str (fun p => Term.ret p.2))
    receiver.textChain (← interpretIn ds resolver scope none body)
  | .bind assignment name init body => do
    let value ← if assignment then do
      let old ← env name
      (← interpretIn ds resolver env (some old.kind) init).returned old.kind
    else interpretIn ds resolver env none init
    match value with
    | .big t =>
      (interpretIn ds resolver (push env name (.big (fun p => Term.ret p.2))) target body).map (Typed.close t)
    | .bool t =>
      (interpretIn ds resolver (push env name (.bool (fun p => Term.ret p.2))) target body).map (Typed.close t)
    | .num t =>
      (interpretIn ds resolver (push env name (.num (fun p => Term.ret p.2))) target body).map (Typed.close t)
    | .str t =>
      (interpretIn ds resolver (push env name (.str (fun p => Term.ret p.2))) target body).map (Typed.close t)
    | .union d t =>
      (interpretIn ds resolver (push env name (.union d (fun p => Term.ret p.2))) target body).map (Typed.close t)
    | .array e t =>
      (interpretIn ds resolver (push env name (.array e (fun p => Term.ret p.2))) target body).map (Typed.close t)
    | .record s t =>
      (interpretIn ds resolver (push env name (.record s (fun p => Term.ret p.2))) target body).map (Typed.close t)
  | .call (.var name) args => do
    if name == letters "BigInt" && (env name).isNone && !(ds.any fun d => d.name == name) then
      if let .argsCons (.var index) .argsNil := args then
        if let some i := env.position index then return .big fun s => Term.ret (Int.ofNat (i s))
      if let .argsCons (.field x field) .argsNil := args then
        if field == letters "length" then
          if let some xs := (← interpretIn ds resolver env none x).sequence then return xs.count
    dispatch ds resolver env name (← interpretArgs ds resolver env (resolver.parameters name) args)
  | .call (.field receiver field) args => do
    if let .var name := receiver then
      if (env name).isNone then
        return ← resolveNative ds env name field (← interpretArgs ds resolver env [] args)
    let input ← interpretIn ds resolver env none receiver
    if let .array e xs := input then
      if field == letters "concat" then
        return ← concat e xs (← interpretConcat ds resolver env e args)
      if field == letters "reduce" then
        return ← interpretReduction ds resolver env e xs args
      if callbackMethod field then
        return ← interpretCallback ds resolver env e xs field args
    method input field (← interpretArgs ds resolver env [] args)
  | _ => none

def interpretFields {ρ : Type} (ds : List Coverage.Decl) (resolver : Resolver) (env : Env ρ) :
    Expr → Option (List (Initializer ρ))
  | .argsNil => some []
  | .argsCons (.property name value) rest => do
    let field ← interpretIn ds resolver env none value
    some (⟨fieldKey name, value, field⟩ :: (← interpretFields ds resolver env rest))
  | _ => none

def interpretArms {ρ : Type} (ds : List Coverage.Decl) (resolver : Resolver) (env : Env ρ)
    (key : Expr) : Expr → Option (Arms ρ × Env ρ)
  | .argsNil => some ([], env)
  | .argsCons (.str tag) (.argsCons x xs) => do
    let test := Expr.binary .eq key (.str tag)
    let body ← interpretIn ds resolver (env.observing test true) none x
    let (rest, remaining) ← interpretArms ds resolver (env.observing test false) key xs
    some ((tag, body) :: rest, remaining)
  | _ => none

def interpretReduction {ρ : Type} (ds : List Coverage.Decl) (resolver : Resolver) (env : Env ρ)
    (e : Element) (xs : Segment ρ e) : Expr → Option (Typed ρ)
  | .argsCons (.var name) (.argsCons seed .argsNil) => do
    let start ← interpretIn ds resolver env (resolver.parameters name).head? seed
    reduction ds resolver env e xs name start
  | .argsCons (.callback acc item expr) (.argsCons seed .argsNil) => do
    guard (!item.isEmpty && acc != item)
    let start ← interpretIn ds resolver env none seed
    let state ← start.kind.element
    let scope := env.reducer state e acc item
    let step ← interpretIn ds resolver scope (some state.kind) expr
    runLoop true state e start xs step
  | .argsCons (.callback3 acc item index expr) (.argsCons seed .argsNil) => do
    guard (acc != item && acc != index && item != index)
    let start ← interpretIn ds resolver env none seed
    let state ← start.kind.element
    let scope := (env.reducer state e acc item).callbackIndex index
    let step ← interpretIn ds resolver scope (some state.kind) expr
    indexedReduction true state e start xs step
  | _ => none

def interpretCallback {ρ : Type} (ds : List Coverage.Decl) (resolver : Resolver) (env : Env ρ)
    (e : Element) (xs : Segment ρ e) (field : List Nat) : Expr → Option (Typed ρ)
  | .argsCons (.var name) .argsNil => do
    let value := e.wrap (fun (p : ρ × e.carrier) => Term.ret p.2)
    let body ← dispatch ds resolver (env.reindex Prod.fst) name [value]
    callback e xs field body
  | .argsCons (.callback name pos expr) .argsNil => do
    let value := e.wrap (fun (p : ρ × e.carrier) => Term.ret p.2)
    let nested := push env name value
    if pos.isEmpty then
      let body ← interpretIn ds resolver nested none expr
      return ← callback e xs field body
    indexedCallback e xs field (← interpretIn ds resolver (nested.callbackIndex pos) none expr)
  | _ => none

def interpretArgs {ρ : Type} (ds : List Coverage.Decl) (resolver : Resolver) (env : Env ρ)
    (targets : List Kind) : Expr → Option (List (Typed ρ))
  | .argsNil => some []
  | .argsCons e es => do
    let t ← interpretIn ds resolver env targets.head? e
    some (t :: (← interpretArgs ds resolver env targets.tail es))
  | _ => none

def interpretPieces {ρ : Type} (ds : List Coverage.Decl) (resolver : Resolver) (env : Env ρ)
    (expected : Option Element) : Expr → Option (List (Piece ρ))
  | .argsNil => some []
  | .argsCons (.spread y) xs => do
    let part := Piece.spread (← interpretIn ds resolver env none y)
    let e ← expected <|> part.element
    some (part :: (← interpretPieces ds resolver env (some e) xs))
  | .argsCons x xs => do
    let part := Piece.item (← interpretIn ds resolver env (expected.map Element.kind) x)
    let e ← expected <|> part.element
    some (part :: (← interpretPieces ds resolver env (some e) xs))
  | _ => none

def interpretConcat {ρ : Type} (ds : List Coverage.Decl) (resolver : Resolver) (env : Env ρ)
    (e : Element) : Expr → Option (List (Typed ρ))
  | .argsNil => some []
  | .argsCons x xs => do
    let target := match x with | .array _ => some (Kind.array e) | _ => none
    let part ← interpretIn ds resolver env target x
    some (part :: (← interpretConcat ds resolver env e xs))
  | _ => none

end

def interpret (ds : List Coverage.Decl) (resolver : Resolver) (env : Env ρ) :=
  interpretIn ds resolver env none

end Source.Scalar
