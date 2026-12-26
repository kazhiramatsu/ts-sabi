import GeneratorReturnRead
import AsyncGeneratorYield

/- The asynchronous reader keeps the explicit await in the body's
   syntax. Results are related to completed request promises using the
   projection proved for the asynchronous generator scheduler. -/
namespace ECMA.AsyncGenerators.Returns
open Objects Projection
open Generators (Request Reply Exit)
open Generators.Returns (Trace Inputs Describes probe probe_inputs replies)

abbrev File := Generators.Returns.File

def readTS := Generators.Returns.Reader.read .async true
def readJS := Generators.Returns.Reader.read .async false
def readPair := Generators.Returns.Reader.pair .async
def Corresponds (ts js : List Nat) (f : File) := readTS ts = some f ∧ readJS js = some f
def check (ts js : List Nat) (x sent : Int) := (readPair ts js).map fun f => f.judge x sent

def terminal (ts js : List Nat) (x sent : Int) : Option Reply := do
  let f ← readPair ts js
  return (← f.output x sent).exit.reply

def runFile (reading : Option File) (name : Ident) (x : Int) (cmds : List Command) :=
  AsyncGenerators.runFile (reading.map Generators.Returns.File.generator) name x cmds

def probes (sent : Int) (vs : List Val) := (probe sent vs).map Command.request

theorem requests_probes (sent : Int) (vs : List Val) :
    requests (probes sent vs) = probe sent vs := by
  unfold probes
  generalize probe sent vs = qs
  induction qs <;> simp [requests, *]

theorem inputs_probes (sent : Int) (vs : List Val) :
    Inputs sent (requests (probes sent vs)) := by
  rw [requests_probes]
  exact probe_inputs _ _

theorem basic_probes (sent : Int) (vs : List Val) : Closed.Basic (probes sent vs) := by
  intro q mem
  rw [requests_probes,probe] at mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact .next
  rcases List.mem_cons.mp h with rfl | h
  · exact .next
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact .next

structure Drained (ts js : List Nat) (f : File) (x : Int) (cmds : List Command)
    (t : AsyncGenerators.State) : Prop where
  execution : ∃ actual n,
    Closed.Schedule (start (lower x .undef f.code) 1) cmds actual n t ∧
    runFile (readTS ts) f.name x (actual ++ List.replicate n .job) = some t ∧
    runFile (readJS js) f.name x (actual ++ List.replicate n .job) = some t
  completed : Closed.Completed cmds t
  checked : Prefix (Yields.root f.code x) cmds t

def Responds (t : AsyncGenerators.State) (values : List Val) (e : Exit) :=
  t.history.map Response.reply = replies values e t.history.length

def DeliveredLast (t : AsyncGenerators.State) (r : Reply) :=
  ∃ last, t.history.getLast? = some last ∧ last.reply = r ∧
    last.Delivered t.world ∧ Projection.Visible t.world last

variable {ts js : List Nat} {f : File} {x sent : Int} {cmds : List Command} {t : AsyncGenerators.State}

theorem readPair_iff : readPair ts js = some f ↔ Corresponds ts js f :=
  Generators.Returns.Reader.pair_iff

theorem Corresponds.run_eq (pair : Corresponds ts js f) (name : Ident) (x : Int)
    (cmds : List Command) :
    runFile (readTS ts) name x cmds = runFile (readJS js) name x cmds := by rw [pair.1,pair.2]

theorem Corresponds.prefixRun (pair : Corresponds ts js f) (basic : Closed.Basic cmds)
    (ran : runFile (readTS ts) f.name x cmds = some t) :
    runFile (readJS js) f.name x cmds = some t ∧ Prefix (Yields.root f.code x) cmds t := by
  refine ⟨by rw [← pair.run_eq]; exact ran,?_⟩
  rw [pair.1] at ran
  simp [runFile,AsyncGenerators.runFile,Generators.Returns.File.generator,_root_.guard] at ran
  exact run_prefix f.code x 1 basic ran

theorem Corresponds.total (pair : Corresponds ts js f) (x : Int) (basic : Closed.Basic cmds) :
    ∃ t, Drained ts js f x cmds t := by
  obtain ⟨actual,n,t,schedule,done⟩ := Closed.total (lower_closed x .undef f.code) 1 basic
  have ran : runFile (some f) f.name x (actual ++ List.replicate n .job) = some t := by
    simpa [runFile,AsyncGenerators.runFile,Generators.Returns.File.generator,_root_.guard,Val.undef]
      using schedule.whole
  exact ⟨t,⟨actual,n,schedule,by rw [pair.1]; exact ran,by rw [pair.2]; exact ran⟩,
    done,Yields.scheduled_prefix basic schedule⟩

theorem projected_exact {code : Generators.Code} {trace : Trace}
    (summary : Describes sent (code.body x .undef) trace)
    (input : Inputs sent (requests cmds)) (checked : Prefix (Yields.root code x) cmds t) :
    Responds t trace.values trace.exit ∧
    (t.world.jobs = [] → (t.phase = .completed ↔ trace.values.length < t.history.length)) := by
  rw [← checked.order] at input
  obtain ⟨sync,path,matched⟩ := checked.projection.path
  obtain ⟨_,ran,ended⟩ := summary.drive baseHeap input.left
  have same := Option.some.inj (ran.symm.trans path.history.drive)
  have state := congrArg Generators.Batch.state same
  have actual := congrArg Generators.Batch.replies same
  simp only at state
  rw [state] at ended
  simp only [List.length_map] at ended
  constructor
  · simpa only [Responds,Generators.Returns.Trace.replies,List.length_map] using actual.symm
  · intro quiet
    rw [quiet] at matched
    rw [← ended]
    generalize t.phase = phase at matched ⊢
    cases matched <;> simp

theorem delivered_last {r : Reply} {root : Generators.State} (checked : Prefix root cmds t)
    (ending : (t.history.map Response.reply).getLast? = some r) : DeliveredLast t r := by
  rw [List.getLast?_map] at ending
  obtain ⟨last,found,same⟩ := Option.map_eq_some_iff.mp ending
  exact ⟨last,found,same,checked.delivered _ (List.mem_of_getLast? found)⟩

end ECMA.AsyncGenerators.Returns
