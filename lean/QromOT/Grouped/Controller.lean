module

public import QromOT.Grouped.Action
public import QromOT.Grouped.Inspect

/-! # The simulator's schedule for every static corruption set -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Sim
open Cslib Cslib.Crypto.Protocols.UC QromOT.BatchOTq
open scoped Classical
set_option synthInstance.maxSize 2400

variable {P : Params} (S : Shape P)

inductive Stage
  | start
  | check (digest : BitVec P.wb)
  | deliver (x : S.G × S.I → P.L) (δ : P.L)
  | done

structure Tape where
  r : S.Receiver
  s : S.Sender
  keys : S.G → S.A → P.KeyCoins
  k : S.First
  z : S.Masks
  h : BitVec P.wb
  tags : P.Check → ZMod 2
  pads : Fin P.n → P.M
  correction : P.Choice

structure Memory where
  tape : Tape S
  stage : Stage S := .start
  fromSender : Option S.Message := none
  fromReceiver : Option S.Message := none

abbrev Result := Option S.Message × Memory S

variable {S}

def Tape.u (t : Tape S) : Correction P := (t.r.matrix,t.correction)

def receiverLast (m : Memory S) (u : Correction P) : Code S (Result S) := do
  if (← status).1 then
    let v ← selected (recover m.tape.s u)
    let Y ← read (Reads.selectedPayload m.tape.s u m.tape.pads v)
    let msg := some (Message.payload Y)
    return (msg,{m with stage := .done,fromSender := msg})
  else return (none,m)

variable [LocalCodec S.codec]

/-- A corrupt receiver may supply its correction before the sender input.
Keep the mailbox in that case and try again on delivery. -/
def receiver (m : Memory S) : Code S (Result S) := do
  match m.stage,m.fromReceiver with
  | .start,some (.keys k) =>
    let t := m.tape
    let R ← read (Reads.split t.s k t.h t.tags)
    submit [⟨⟨.bind,R.1⟩,t.h⟩]
    let msg := some (Message.response R)
    return (msg,{m with stage := .check t.h,fromSender := msg})
  | .check _,some (.correction u) => receiverLast m u
  | _,_ => return (none,m)

/-- With a corrupt sender the simulator generates all the keys, programs
their addresses and uses an independent passing anchor for extraction. -/
def sender (start : Bool) (m : Memory S) : Code S (Result S) := do
  let t := m.tape
  match m.stage,m.fromSender with
  | .start,_ =>
    if start then
      let K ← read (Reads.publicKeys t.keys)
      submit (Encoding.writes t.k t.z K)
      let d ← read (Reads.fetch S .first t.k)
      let msg := some (Message.keys t.k)
      return (msg,{m with stage := .check d,fromReceiver := msg})
    else return (none,m)
  | .check d,some (.response R) =>
    if (← status).2 then
      match ← read (Reads.inspect t.keys t.r d R) with
      | none =>
        signal .abort
        return (none,{m with stage := .done})
      | some (x,δ) =>
        let msg := some (Message.correction t.u)
        return (msg,{m with stage := .deliver x δ,fromReceiver := msg})
    else return (none,m)
  | .deliver x δ,some (.payload Y) =>
    let offer ← read (Reads.unmask t.u x δ Y)
    send offer
    return (none,{m with stage := .done})
  | _,_ => return (none,m)

def single (C : Finset (Fin 2)) (q : S.Schedule) (m : Memory S) : Code S (Result S) := do
  match q with
  | .read i => return (if i = 0 then m.fromSender else m.fromReceiver,m)
  | .deliver i =>
    if i ∈ C then return (none,m)
    else if i = 0 then receiver m else sender true m
  | .inject i msg =>
    if i ∉ C then return (none,m)
    else if i = 0 then
      let m' := {m with fromSender := some msg}
      if 1 ∈ C then return (none,m') else sender false m'
    else
      let m' := {m with fromReceiver := some msg}
      if 0 ∈ C then return (none,m') else receiver m'

/-- Both honest. Run the real local schedule on zero inputs, supplied only
when the corresponding ideal inputs are present. The ideal output is released
at the same point as the simulated receiver's output. -/
def honest (q : S.Schedule) (m : Shape.Memory S) : Code S (Shape.Step S) := do
  let ready ← status
  let fresh := {m with pairs := if ready.1 then some 0 else none,
                       choice := if ready.2 then some 0 else none}
  let (msg,m') ← read (network ∅ q fresh)
  match m.phase,m'.phase with
  | .done _,_ => return (msg,m')
  | _,.done .aborted =>
    signal .abort
    return (msg,m')
  | _,.done (.delivered _) =>
    signal .deliver
    return (msg,m')
  | _,_ => return (msg,m')

end QromOT.BatchOT.Grouped.Shape.Sim
