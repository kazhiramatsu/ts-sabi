import NamespaceMerge

namespace ECMA.Namespaces
open Source

/- Independent decoders for TypeScript namespaces, static classes and
   emitted ES module initializers. Reopening an existing namespace is
   distinct from introducing a new lexical binding. Exported members
   require a matching assignment target, key and lexical source. -/
namespace Reader

structure SpaceBody where
  entries : Table
  scope : Scope
  inner : List Item
  rest : List Item

def tsSpace (scope : Scope) (exported : Bool) : List Item → Option SpaceBody
  | .word x :: .group 123 inner :: rest => do
    _root_.guard (spaceName x)
    return ⟨[⟨scope,x,exported,none,false,[]⟩],x :: scope,inner,rest⟩
  | .word x :: .punct 46 :: rest => do
    _root_.guard (spaceName x)
    let child ← tsSpace (x :: scope) true rest
    return {child with entries := ⟨scope,x,exported,none,false,[]⟩ :: child.entries}
  | _ => none

-- Static methods are own properties of the constructor. No executable
-- initializer, subclass, decorator, static block or instance member is
-- silently dropped.
def methods (typed : Bool) (limit : Nat) (scope : Scope) : Nat → List Item → Option Table
  | _, [] => some []
  | f + 1, .word kw :: .word x :: args => do
    _root_.guard (kw == letters "static")
    let (fn,rest) ← function typed limit x args
    return ⟨scope,x,true,some fn,true,[]⟩ :: (← methods typed limit scope f rest)
  | _, _ => none

def classBody (typed : Bool) (limit : Nat) (scope : Scope) (items : List Item) :
    Option (Ident × Table × List Item) := do
  let .word x :: .group 123 body :: rest := items | none
  _root_.guard (spaceName x)
  return (x,← methods typed limit (x :: scope) (body.length + 1) body,rest)

def tsBlock (limit : Nat) : Nat → Scope → List Item → Option Table
  | _, _, [] => some []
  | 0, _, _ => none
  | fuel + 1, scope, t :: tail => do
    let exported := t.named "export"
    let .word kw :: items := if exported then tail else t :: tail | none
    if kw == letters "function" then
      let .word x :: args := items | none
      let (f,rest) ← function true limit x args
      return ⟨scope,x,exported,some f,false,[]⟩ :: (← tsBlock limit fuel scope rest)
    if kw == letters "class" then
      let (x,methods,rest) ← classBody true limit scope items
      return ⟨scope,x,exported,none,true,[]⟩ :: (methods ++ (← tsBlock limit fuel scope rest))
    _root_.guard (kw == letters "namespace")
    let block ← tsSpace scope exported items
    let entries ← tsBlock limit fuel block.scope block.inner
    _root_.guard (!entries.isEmpty)
    return block.entries ++ entries ++ (← tsBlock limit fuel scope block.rest)

-- An exported child first stores a fresh object in the parent and
-- binds that object locally. Private children only bind a local name.
def initialization (scope : Scope) (direct : Bool) (x : Ident) :
    List Item → Option Bool
  | [.word a,.orOp,.group 40 [.word b,.punct 61,.group 123 []]] => do
    _root_.guard (a == x && b == x && (scope.isEmpty || !direct))
    return direct
  | [.word a,.punct 61,.word p,.punct 46,.word b,.orOp,
      .group 40 [.word q,.punct 46,.word c,.punct 61,.group 123 []]] => do
    let parent :: _ := scope | none
    _root_.guard (!direct && a == x && p == parent && b == x && q == parent && c == x)
    return true
  | _ => none

def jsSpace (scope : Scope) (direct : Bool) (x : Ident) (items : List Item) :
    Option (Bool × List Item × List Item) := do
  let .group 40 [.word fn,.group 40 [.word param],.group 123 inner] ::
      .group 40 init :: .punct 59 :: rest := items | none
  _root_.guard (spaceName x && fn == letters "function" && param == x)
  let exported ← initialization scope direct x init
  return (exported,inner,rest)

def publication (scope : Scope) (direct : Bool) (x : Ident) (items : List Item) :
    Option (Bool × List Item) := do
  match scope,items with
  | parent :: _, .word base :: .punct 46 :: .word key :: .punct 61 ::
      .word value :: .punct 59 :: rest =>
    _root_.guard (!direct && base == parent && key == x && value == x)
    return (true,rest)
  | _,_ => return (direct,items)

abbrev Bindings := List (Ident × Bool)

def jsBlock (limit : Nat) : Nat → Scope → Bindings → List Item → Option Table
  | _, _, _, [] => some []
  | 0, _, _, _ => none
  | fuel + 1, scope, seen, t :: tail => do
    if let .group 40 [.word fn,.group 40 [.word x],.group 123 inner] := t then
      let prior ← seen.lookup x
      let (exposed,_,rest) ← jsSpace scope (scope.isEmpty && prior) x (t :: tail)
      _root_.guard (fn == letters "function" && exposed == prior)
      let entries ← jsBlock limit fuel (x :: scope) [] inner
      _root_.guard (!entries.isEmpty)
      return ⟨scope,x,exposed,none,false,[]⟩ :: (entries ++ (← jsBlock limit fuel scope seen rest))
    let direct := t.named "export"
    _root_.guard (!direct || scope.isEmpty)
    let .word kw :: items := if direct then tail else t :: tail | none
    if kw == letters "function" then
      let .word x :: args := items | none
      let (f,after) ← function false limit x args
      let (exposed,rest) ← publication scope direct x after
      return ⟨scope,x,exposed,some f,false,[]⟩ :: (← jsBlock limit fuel scope seen rest)
    if kw == letters "class" then
      let (x,methods,after) ← classBody false limit scope items
      _root_.guard (seen.lookup x).isNone
      let (exposed,rest) ← publication scope direct x after
      let more ← jsBlock limit fuel scope ((x,exposed) :: seen) rest
      return ⟨scope,x,exposed,none,true,[]⟩ :: (methods ++ more)
    _root_.guard (kw == letters "var" || (!scope.isEmpty && kw == letters "let"))
    let .word x :: .punct 59 :: init := items | none
    _root_.guard (seen.lookup x).isNone
    let (exposed,inner,rest) ← jsSpace scope direct x init
    let entries ← jsBlock limit fuel (x :: scope) [] inner
    _root_.guard (!entries.isEmpty)
    let more ← jsBlock limit fuel scope ((x,exposed) :: seen) rest
    return ⟨scope,x,exposed,none,false,[]⟩ :: (entries ++ more)

def moduleItems (items : List Item) : Bool × List Item :=
  match items.reverse with
  | .punct 59 :: .group 123 [] :: .word kw :: rest =>
    if kw == letters "export" then (true,rest.reverse) else (false,items)
  | _ => (false,items)

end Reader

def readTS (text : List Nat) : Option Table := do
  let items ← Reader.tokens text
  link true (← Reader.tsBlock (text.length+1) (text.length+1) [] items)

def readJS (text : List Nat) : Option Table := do
  let (marker,items) := Reader.moduleItems (← Reader.tokens text)
  let t ← Reader.jsBlock (text.length+1) (text.length+1) [] [] items
  _root_.guard (marker || t.any fun e => e.scope.isEmpty && e.exported)
  link false t

theorem Reader.publication_checked {parent x : Ident} {scope : Scope} {items rest : List Item}
    (ok : publication (parent :: scope) false x items = some (true,rest)) :
    items = .word parent :: .punct 46 :: .word x :: .punct 61 :: .word x :: .punct 59 :: rest := by
  unfold publication at ok
  split at ok
  · simp [_root_.guard,failure] at ok
    grind
  · simp at ok

theorem Reader.initialization_exposed {parent x : Ident} {scope : Scope} {items : List Item}
    (ok : initialization (parent :: scope) false x items = some true) :
    items = [.word x,.punct 61,.word parent,.punct 46,.word x,.orOp,
      .group 40 [.word parent,.punct 46,.word x,.punct 61,.group 123 []]] := by
  unfold initialization at ok
  split at ok
  · simp [_root_.guard,failure,bind,Option.bind_eq_some_iff] at ok
  · simp [_root_.guard,failure] at ok
    grind
  · contradiction

end ECMA.Namespaces
