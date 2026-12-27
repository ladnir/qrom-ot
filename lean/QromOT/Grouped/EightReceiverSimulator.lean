import QromOT.Grouped.EightIdealExecution
import QromOT.Grouped.EightSplit

/-! # The simulator against a corrupt eight-way receiver

The controller commits the packet-dependent base to local memory at the
digest write. It can use only the selected ideal output, even if the sender
supplies its pairs after receiving the correction. -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite
open Cslib Protocol QromOT.BatchOT.Grouped.Eight.Ring Encoding
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 1100000

namespace Split
variable {S : Suite}

def selectedPayload (ζ : Salt) (b : Rows S.G) (u : Correction S.n)
    (pads v : Fin S.n → Msg) : S.Code (Payload S.n) := do
  let hashes ← gather fun j =>
    let y := mix (S.B u.1 j) b
    fetch S .output (ζ,j,S.π y,y)
  return (ζ,fun j a => if a = recover (S := S) b u j then v j + hashes j else pads j)

def payloadAt (T : S.Book) (ζ : Salt) (b : Rows S.G) (u : Correction S.n)
    (pads v : Fin S.n → Msg) : Payload S.n :=
  (ζ,fun j a =>
    let y := mix (S.B u.1 j) b
    if a = recover (S := S) b u j then v j + (table T).output ζ j (S.π y) y else pads j)

theorem selected_runs (T : S.Book) (ζ : Salt) (b : Rows S.G) (u : Correction S.n)
    (pads v : Fin S.n → Msg) :
    Runs T (selectedPayload ζ b u pads v) (payloadAt T ζ b u pads v) S.finishCost := by
  unfold selectedPayload finishCost
  let f := fun j => let y := mix (S.B u.1 j) b; (table T).output ζ j (S.π y) y
  refine (gathered T _ f (fun j => fetched T .output _)).bind (n := 0) ?_
  exact done T _

theorem selected_output (T : S.Book) (r : S.TapeR) (ζ : Salt) (b : Rows S.G)
    (σ : Bits S.n) (pads v : Fin S.n → Msg) :
    receive (table T) r S.π S.B σ b
      (payloadAt T ζ b (correct r S.π S.B σ b) pads v) = v := by
  funext j
  simp [payloadAt,receive,recover,correct,add_assoc,add_self_eq_zero_of_zmod2,
    ← add_assoc (σ j) (σ j)]

inductive Phase (S : Suite)
  | start
  | ready (b : Rows S.G)
  | done

structure Local (S : Suite) where
  s : S.TapeS
  h : Digest
  noise : S.J → Bit
  pads : Fin S.n → Msg
  phase : Phase S := .start
  inbox : Option S.Message := none
  outbox : Option S.Message := none

def init (enc : ProbComp Coins) : ProbComp (Local S) := do
  let ξ ← ProbComp.uniform Nonce
  let η ← ProbComp.uniform Salt
  let coins ← QromOT.BatchOTq.samplePi (ι := S.G) enc
  let ζ ← ProbComp.uniform Salt
  let h ← ProbComp.uniform Digest
  let noise ← ProbComp.uniform (S.J → Bit)
  let pads ← ProbComp.uniform (Fin S.n → Msg)
  return {s := ⟨ξ,η,coins,0,ζ⟩,h,noise,pads}

abbrev Result (S : Suite) := Option S.Message × Local S

def last (m : Local S) (b : Rows S.G) (u : Correction S.n) : Sim.Code S (Result S) := do
  if (← Sim.status).1 then
    let v ← Sim.selected (recover (S := S) b u)
    let Y ← Sim.read (selectedPayload m.s.ζ b u m.pads v)
    let msg := some (Message.payload Y)
    return (msg,{m with phase := .done,outbox := msg})
  else return (none,m)

def tick (m : Local S) : Sim.Code S (Result S) := do
  match m.phase,m.inbox with
  | .start,some (.keys k) =>
    let (R,b) ← Sim.read (response m.s k m.h m.noise)
    Sim.submit [⟨⟨.bind,R.1⟩,m.h⟩]
    let msg := some (Message.response R)
    return (msg,{m with phase := .ready b,outbox := msg})
  | .ready b,some (.correction u) => last m b u
  | _,_ => return (none,m)

def step (q : S.Schedule) (m : Local S) : Sim.Code S (Result S) :=
  match q with
  | .read i => pure (if i = 0 then m.outbox else m.inbox,m)
  | .deliver i => if i = 0 then tick m else pure (none,m)
  | .inject i msg => if i = 1 then tick {m with inbox := some msg} else pure (none,m)

variable {Sid : Type} [DecidableEq Sid] (sid : Sid) (g : State Sid S.Value)

def write (L : Body S.G) (h : Digest) : State Sid S.Value :=
  (g.program (.component (⟨sid,none⟩ : Position Sid 2)) [⟨⟨.bind,L⟩,h⟩]).2

theorem written (L : Body S.G) (h : Digest) :
    localTable sid (write sid g L h) = install (localTable sid g) L h := by
  funext x
  unfold localTable write install
  rw [State.lookup_program]
  by_cases e : x = (⟨.bind,L⟩ : S.Address)
  · subst x; simp
  · simp [e]

theorem respond_ideal (m : Local S) (p : IdealState S) (k : S.KeysMsg)
    (hp : m.phase = .start) (hk : m.inbox = some (.keys k)) :
    let R := responseAt (localTable sid g) m.s k m.h m.noise
    let msg := some (Message.response R.1)
    Sim.Executes sid {1} (p,g) (tick m)
      (msg,{m with phase := .ready R.2,outbox := msg})
      (p,write sid g R.1.1 m.h) := by
  unfold tick
  rw [hp,hk]
  refine (Sim.reads (response_runs _ _ _ _ _)).bind ?_
  exact (Sim.program _).bind (Sim.done _)

theorem defer (m : Local S) (b : Rows S.G) (u : Correction S.n) :
    Sim.Executes sid {1} ({},g) (last m b u) (none,m) ({},g) := by
  unfold last
  exact Sim.ready.bind (Sim.done _)

theorem extract_ideal (m : Local S) (b : Rows S.G) (u : Correction S.n) (M : S.InputPairs) :
    let σ := recover (S := S) b u
    let v := fun j => M j (σ j)
    let Y := payloadAt (localTable sid g) m.s.ζ b u m.pads v
    let msg := some (Message.payload Y)
    Sim.Executes sid {1} ({pairs := some M},g) (last m b u)
      (msg,{m with phase := .done,outbox := msg})
      ({pairs := some M,choice := some σ,delivered := true},g) := by
  unfold last
  refine Sim.ready.bind ?_
  refine (Sim.receive_result g M (recover (S := S) b u)).bind ?_
  exact (Sim.reads (selected_runs _ _ _ _ _ _)).bind (Sim.done _)

end Split
end QromOT.BatchOT.Grouped.Eight.Suite
