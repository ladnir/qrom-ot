import QromOT.Efficiency.Simulator.Receiver.WordResult

/-! # Word layouts of receiver result updates -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum QromOT QromOT.BatchOTq Compact
open CertifiedNetworkPorts CertifiedNetworkCodecs CertifiedPartyUniform
open HonestQPTState (TapeFields rows)
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params} (D : Fields P) (T : TapeFields P)

def receiverStableWord (s : ReceiverCore.Memory P) : List Bool :=
  word (rows P P.labCode) s.r ++ word P.saltCode s.η ++ word (receiverCoins P T) s.ξ ++
    word P.outSaltCode s.ζ ++ word (digestCode P) s.h ++ word (output P D) s.oM

def receiverControlWord (s : ReceiverCore.Memory P) : List Bool :=
  word (receiverStage P D) s.phase ++ word (option (flight P D)) s.out ++
    word (option (flight P D)) s.rOut ++ word (option (packetCode P)) s.programmed

theorem receiver_core_layout (s : ReceiverCore.Memory P) :
    word (receiverCore P T D) s = receiverStableWord D T s ++ receiverControlWord D s := by
  unfold receiverStableWord receiverControlWord
  change word ((rows P P.labCode).prod (P.saltCode.prod ((receiverCoins P T).prod (P.outSaltCode.prod
    ((digestCode P).prod ((output P D).prod ((receiverStage P D).prod
    ((option (flight P D)).prod ((option (flight P D)).prod (option (packetCode P)))))))))))
    (s.r,s.η,s.ξ,s.ζ,s.h,s.oM,s.phase,s.out,s.rOut,s.programmed) = _
  simp only [word_prod,List.append_assoc]

private theorem word_transfer {X Y : Type} (c : BitCode X) (e : Y ≃ X) (y : Y) :
    word (c.transfer e) y = word c (e y) := rfl

theorem receiver_memory_word (s : ReceiverRuntime.Memory P) :
    word (receiverMemory P T D) s =
      word ((receiverCore P T D).prod (realReply P D)) (s.core,s.inbox) := by
  rw [receiverMemory,word_transfer]
  rfl

theorem receiver_result_layout (s : ReceiverResult P) :
    word (receiverResultCode P D T) s =
      word (realReply P D) s.1 ++ receiverStableWord D T s.2.core ++ receiverControlWord D s.2.core ++
        word (realReply P D) s.2.inbox := by
  rw [receiverResultCode,word_prod]
  rw [receiver_memory_word D T]
  simp only [word_prod,receiver_core_layout,List.append_assoc]

theorem keys_result_layout (s : ReceiverCore.Memory P) (K : P.Flight1) (ρ : P.Seed) (r : P.Flight4)
    (ok : Bool) (box : Option (FS.Message P)) :
    let u := keysResult s K ρ r ok
    word (receiverResultCode P D T) (u.1,⟨u.2,box⟩) =
      if ok then
        word (realReply P D) (some (.response r)) ++ receiverStableWord D T s ++
          word (receiverStage P D) .wait5 ++ word (option (flight P D)) (some (.f4 r)) ++
          word (option (flight P D)) (some (.f3 ρ)) ++ word (option (packetCode P)) (some r.1) ++
          word (realReply P D) box
      else word (realReply P D) none ++ word (receiverCore P T D) s ++ word (realReply P D) box := by
  cases ok
  · simp only [keysResult,Bool.false_eq_true,ite_false,receiver_result_layout,
      receiver_core_layout,List.append_assoc]
  · simp only [keysResult,ite_true,receiver_result_layout,ReceiverWriteSource.afterF4,receiverStableWord,
      receiverControlWord,List.append_assoc]

end QromOT.BatchOT.Global.SimQPT
