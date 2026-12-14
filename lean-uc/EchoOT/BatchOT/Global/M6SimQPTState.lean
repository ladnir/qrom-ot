import EchoOT.BatchOT.Global.M6Attach
import EchoOT.BatchOT.Global.M6HonestQPTState

/-! # Private state encodings for the malicious-case OT controllers -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact Receiver.Rows M6NetworkCodecs
open M6HonestQPTState (TapeFields rows)

variable (P : Params)

abbrev digestCode := (BitCode.bits P.wb).transfer (bitVecEquiv P.wb)
abbrev both {X : Type} (c : BitCode X) : BitCode (ZMod 2 → X) :=
  (c.pi 2).transfer (Equiv.arrowCongr (ZMod.finEquiv 2).symm (Equiv.refl _))

def nonce : BitCode (FirstNonce P) :=
  rows P (P.keyCode.prod ((both P.padCode).prod (both P.padCode)))

abbrev keyTape (T : TapeFields P) : BitCode (P.Row × ZMod 2 → P.KeyCoins) :=
  (rows P (both T.keygen)).transfer (Equiv.curry _ _ _)

def simFin : BitCode (Sender.SimFin P) :=
  ((choice P).prod (P.labCode.prod (P.labCode.pi P.n))).transfer {
    toFun s := (s.u,s.D,s.ystar)
    invFun s := ⟨s.1,s.2.1,s.2.2⟩
    left_inv := by intro s; cases s; rfl
    right_inv := by intro s; rfl }

private def senderField : Fin 4 → Type := ![Unit, BitVec P.wb, Sender.SimFin P, Unit]

private def senderEquiv : FS.SenderReads.Stage P ≃ Σ i, senderField P i where
  toFun
    | .start => ⟨0,()⟩
    | .checking d => ⟨1,d⟩
    | .waiting x => ⟨2,x⟩
    | .done => ⟨3,()⟩
  invFun
    | ⟨⟨0,_⟩,_⟩ => .start
    | ⟨⟨1,_⟩,d⟩ => .checking d
    | ⟨⟨2,_⟩,x⟩ => .waiting x
    | ⟨⟨3,_⟩,_⟩ => .done
    | ⟨⟨k + 4,h⟩,_⟩ => (by omega : False).elim
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro ⟨i,x⟩
    fin_cases i
    · cases x; rfl
    · rfl
    · rfl
    · cases x; rfl

def senderStage : BitCode (FS.SenderReads.Stage P) :=
  (BitCode.tagged (F := senderField P) (Fin.cases BitCode.unit
    (Fin.cases (digestCode P) (Fin.cases (simFin P) (Fin.cases BitCode.unit (fun j => nomatch j)))))).transfer
    (senderEquiv P)

def senderMemory (T : TapeFields P) (D : Fields P) : BitCode (SenderRuntime.Memory P) :=
  ((nonce P).prod ((keyTape P T).prod ((senderStage P).prod
    ((realReply P D).prod (realReply P D))))).transfer {
    toFun s := (s.n,s.k,s.phase,s.fromSender,s.fromReceiver)
    invFun s := ⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2⟩
    left_inv := by intro s; cases s; rfl
    right_inv := by intro s; rfl }

private def flightField : Fin 6 → Type := ![P.Flight1, P.Flight2, P.Flight3, P.Flight4, P.Flight5, P.Flight6]

private def flightEquiv : Flight P ≃ Σ i, flightField P i where
  toFun
    | .f1 x => ⟨0,x⟩
    | .f2 x => ⟨1,x⟩
    | .f3 x => ⟨2,x⟩
    | .f4 x => ⟨3,x⟩
    | .f5 x => ⟨4,x⟩
    | .f6 x => ⟨5,x⟩
  invFun
    | ⟨⟨0,_⟩,x⟩ => .f1 x
    | ⟨⟨1,_⟩,x⟩ => .f2 x
    | ⟨⟨2,_⟩,x⟩ => .f3 x
    | ⟨⟨3,_⟩,x⟩ => .f4 x
    | ⟨⟨4,_⟩,x⟩ => .f5 x
    | ⟨⟨5,_⟩,x⟩ => .f6 x
    | ⟨⟨k + 6,h⟩,_⟩ => (by omega : False).elim
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ⟨i,x⟩; fin_cases i <;> rfl

def flight (D : Fields P) : BitCode (Flight P) :=
  (BitCode.tagged (F := flightField P) (Fin.cases (flight1Code P)
    (Fin.cases (digestCode P) (Fin.cases P.seedCode (Fin.cases (flight4 P D)
      (Fin.cases (flight5 P D) (Fin.cases (flight6 P D) (fun j => nomatch j)))))))).transfer
    (flightEquiv P)

private def receiverField : Fin 4 → Type := ![Unit, P.Flight1, Unit, P.Flight5]

private def receiverEquiv : Receiver.Sim.SPhase P ≃ Σ i, receiverField P i where
  toFun
    | .wait1 => ⟨0,()⟩
    | .wait3 x => ⟨1,x⟩
    | .wait5 => ⟨2,()⟩
    | .done x => ⟨3,x⟩
  invFun
    | ⟨⟨0,_⟩,_⟩ => .wait1
    | ⟨⟨1,_⟩,x⟩ => .wait3 x
    | ⟨⟨2,_⟩,_⟩ => .wait5
    | ⟨⟨3,_⟩,x⟩ => .done x
    | ⟨⟨k + 4,h⟩,_⟩ => (by omega : False).elim
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro ⟨i,x⟩
    fin_cases i
    · cases x; rfl
    · rfl
    · cases x; rfl
    · rfl

def receiverStage (D : Fields P) : BitCode (Receiver.Sim.SPhase P) :=
  (BitCode.tagged (F := receiverField P) (Fin.cases BitCode.unit
    (Fin.cases (flight1Code P) (Fin.cases BitCode.unit (Fin.cases (flight5 P D) (fun j => nomatch j)))))).transfer
    (receiverEquiv P)

def receiverCoins (T : TapeFields P) : BitCode (Receiver.Glue.RCoin P) :=
  P.offsetCode.prod (P.offsetCode.prod (rows P T.encryption))

def receiverCore (T : TapeFields P) (D : Fields P) : BitCode (ReceiverCore.Memory P) :=
  let net := option (flight P D)
  let c := (rows P P.labCode).prod (P.saltCode.prod ((receiverCoins P T).prod (P.outSaltCode.prod
    ((digestCode P).prod ((output P D).prod ((receiverStage P D).prod
    (net.prod (net.prod (option (packetCode P))))))))))
  c.transfer {
    toFun s := (s.r,s.η,s.ξ,s.ζ,s.h,s.oM,s.phase,s.out,s.rOut,s.programmed)
    invFun s := ⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2.1,
      s.2.2.2.2.2.2.1,s.2.2.2.2.2.2.2.1,s.2.2.2.2.2.2.2.2.1,s.2.2.2.2.2.2.2.2.2⟩
    left_inv := by intro s; cases s; rfl
    right_inv := by intro s; rfl }

def receiverMemory (T : TapeFields P) (D : Fields P) : BitCode (ReceiverRuntime.Memory P) :=
  ((receiverCore P T D).prod (realReply P D)).transfer {
    toFun s := (s.core,s.inbox)
    invFun s := ⟨s.1,s.2⟩
    left_inv := by intro s; cases s; rfl
    right_inv := by intro s; rfl }

def mail (D : Fields P) : BitCode (Option (FS.Message P) × Option (FS.Message P)) :=
  (realReply P D).prod (realReply P D)

end EchoOT.BatchOT.Global.M6SimQPT
