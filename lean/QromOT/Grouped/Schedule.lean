module

public import QromOT.Grouped.Reply
public import QromOT.Grouped.Check
public import QromOT.Protocol.Interactive.Machine

/-!
# Interactive state and scheduling of the grouped protocol

Only the parties' tapes, input buffers and mailboxes are persistent.
Each network activation is an oracle program over individual typed cells.
-/

@[expose] public noncomputable section

namespace QromOT.BatchOT.Grouped.Shape
open Cslib Cslib.Crypto.Protocols.UC QromOT.BatchOTq

variable {P : Params} (S : Shape P)

inductive Message
  | keys (k : S.First)
  | response (R : S.Response)
  | correction (u : Correction P)
  | payload (Y : Payload P)

inductive Schedule
  | deliver (i : Fin 2)
  | read (i : Fin 2)
  | inject (i : Fin 2) (m : S.Message)

inductive Phase (P : Params)
  | start
  | checking (d : BitVec P.wb)
  | waiting (x : P.Row → P.L)
  | done (v : OTOutput P.Output)

structure Memory where
  r : S.Receiver
  s : S.Sender
  choice : Option P.Choice := none
  pairs : Option P.Pairs := none
  phase : Phase P := .start
  delta : Option P.L := none
  sent : Bool := false
  fromSender : Option S.Message := none
  fromReceiver : Option S.Message := none

abbrev Step := Option S.Message × S.Memory

def receiverCoins [Nonempty P.OutSeed] (keyS : ProbComp P.KeyCoins) :
    ProbComp S.Receiver := by
  have : Nonempty S.A := ⟨S.bits.symm 0⟩
  exact do
    let b ← ProbComp.uniform (S.G → S.A)
    let key ← samplePi keyS
    let z ← ProbComp.uniform (S.G → P.Pad)
    let l ← ProbComp.uniform (S.G → P.Pad)
    let matrix ← ProbComp.uniform P.OutSeed
    return ⟨b,key,z,l,matrix⟩

def senderCoins [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset]
    [Nonempty P.OutSalt] [Nonempty S.codec.Random] (encS : ProbComp P.EncCoins) :
    ProbComp S.Sender := do
  let r ← ProbComp.uniform (P.Row → P.L)
  let δ ← ProbComp.uniform {δ : P.L // P.π δ = 1}
  let η ← ProbComp.uniform P.Salt
  let D ← ProbComp.uniform (ZMod 2 → P.Offset)
  let y ← samplePi (ι := S.G × S.H) encS
  let s ← ProbComp.uniform (S.G → S.A → S.codec.Random)
  let ζ ← ProbComp.uniform P.OutSalt
  return ⟨r,δ,η,D,Function.curry y,s,ζ⟩

variable {S}

def party (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput P) (st : S.Memory) :
    Option (OTOutput P.Output) × S.Memory :=
  if i ∈ C then (none,st) else
  match x with
  | .send m => if i = 0 ∧ st.pairs.isNone then (none,{st with pairs := some m}) else (none,st)
  | .choose σ => if i = 1 ∧ st.choice.isNone then (none,{st with choice := some σ}) else (none,st)
  | .query => match i, st.phase with
    | 1, .done v => (some v,st)
    | _, _ => (none,st)

variable [LocalCodec S.codec]

/-- The sender does not need the payloads until the correction arrives. -/
def senderStep (st : S.Memory) : S.Code S.Step :=
  match st.fromReceiver, st.delta, st.sent with
  | some (.keys k), none, false => do
    let R ← Reads.reply st.s k
    let m := some (Message.response R.1)
    return (m,{st with delta := some R.2, fromSender := m})
  | some (.correction u), some δ, false =>
    match st.pairs with
    | some M => do
      let Y ← Reads.payload st.s M δ u
      let m := some (Message.payload Y)
      return (m,{st with sent := true, fromSender := m})
    | none => pure (none,st)
  | _,_,_ => pure (none,st)

def receiverStep (start : Bool) (st : S.Memory) : S.Code S.Step :=
  match st.phase, st.fromSender with
  | .start, _ => if start then do
      let kd ← Reads.start st.r
      let m := some (Message.keys kd.1)
      return (m,{st with phase := .checking kd.2, fromReceiver := m})
    else pure (none,st)
  | .checking d, some (.response R) =>
    match st.choice with
    | none => pure (none,st)
    | some σ => do
      match ← Reads.check st.r d R with
      | none => return (none,{st with phase := .done .aborted})
      | some x =>
        let m := some (Message.correction (correct st.r σ x))
        return (m,{st with phase := .waiting x, fromReceiver := m})
  | .waiting x, some (.payload Y) =>
    match st.choice with
    | none => pure (none,st)
    | some σ => do
      let result ← Reads.finish st.r σ x Y
      return (none,{st with phase := .done (.delivered result)})
  | _,_ => pure (none,st)

def network (C : Finset (Fin 2)) (q : S.Schedule) (st : S.Memory) : S.Code S.Step :=
  match q with
  | .deliver i => if i ∈ C then pure (none,st) else
      if i = 0 then senderStep st else receiverStep true st
  | .read i => pure (if i = 0 then st.fromSender else st.fromReceiver,st)
  | .inject i m =>
    if i ∉ C then pure (none,st) else
    if i = 0 then
      let st' := {st with fromSender := some m}
      if 1 ∈ C then pure (none,st') else receiverStep false st'
    else
      let st' := {st with fromReceiver := some m}
      if 0 ∈ C then pure (none,st') else senderStep st'

end QromOT.BatchOT.Grouped.Shape
