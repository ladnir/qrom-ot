import QromOT.Efficiency.Simulator.InitFields
import QromOT.Efficiency.Passive.InitTapes

/-! Strict initialization of the simulator for every corruption set. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.PassiveQPTInit

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedProfile
open SimQPT
open HonestQPTFrame (FieldWidths)
open HonestQPTState (TapeFields rows sendCoins)
open CertifiedFixedCodec (HonestFields)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {Sid : Type} [Session Sid] [DecidableEq Sid]
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] [∀ k, Nonempty (F k).Salt]
  [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (sid : Sid) {tail : ∀ k, BitCode (I.hide k).Tail}

def simulatorTape (w : FieldWidths F D T)
    (sc : HonestFields (T := T) (D := D) (tail := tail) I.enc I.key) :=
  simulatorInit I sid (passiveTape w sc) (senderTape w sc) (receiverTape w sc)

set_option maxHeartbeats 2100000 in
theorem init_ppt (w : FieldWidths F D T) (W : WidthFields F T D I.hide tail)
    (sc : HonestFields (T := T) (D := D) (tail := tail) I.enc I.key)
    (draw : Samplers I sid) (fallback : ∀ k C, NativeState I sid k C)
    (h : draw.simulator = simulatorTape I sid w sc) :
    InitPPT I D sid T tail draw fallback := by
  have hk : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by fun_prop
  refine simulator_init_ppt I D sid T tail draw fallback (passiveTape w sc) (senderTape w sc)
    (receiverTape w sc) (fun k j C => congrFun (congrFun (congrFun h k) j) C) ?_ ?_ ?_
    ((mailBlank_ppt W).comp hk)
  · exact (passive_init_ppt F T D I.hide tail (passiveNonce w sc).draw sc.seed.draw sc.outSeed.draw
      (sendTape w sc).draw (tailTape w sc).draw (checkTape (D := D) w).draw
      (passiveNonce w sc).ppt sc.seed.ppt sc.outSeed.ppt (sendTape w sc).ppt
      (tailTape w sc).ppt (checkTape (D := D) w).ppt (passivePadding_ppt W)).preprocess hk
  · exact (sender_init_ppt F T D (passiveNonce w sc).draw (senderKeyTape w sc.keygen).draw
      (passiveNonce w sc).ppt (senderKeyTape w sc.keygen).ppt (senderBlank_ppt W)).preprocess hk
  · exact (receiver_init_ppt F T D (labelTape w sc).draw sc.salt.draw sc.offset.draw (encTape w sc).draw
      (digestSampler w).draw (outputTape w sc).draw sc.outSalt.draw
      (labelTape w sc).ppt sc.salt.ppt sc.offset.ppt (encTape w sc).ppt (digestSampler w).ppt
      (outputTape w sc).ppt sc.outSalt.ppt (receiverBlank_ppt W)).preprocess hk

end QromOT.BatchOT.Global.PassiveQPTInit
