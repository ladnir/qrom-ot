import QromOT.Efficiency.Simulator.Receiver.FlightStage
import QromOT.Efficiency.Simulator.PackedVector
import QromOT.Efficiency.Execution.PartyUniformCodec

/-! # Pack the receiver's F4 flight from single-row and checksum operations -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum QromOT QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Glue Receiver.HiddenSpike
open CertifiedNetworkPorts CertifiedNetworkCodecs CertifiedPartyUniform
open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {i : X ↪ List Bool} {P : X → Params} [∀ a, Nonempty (P a).Offset]
  (D : (a : X) → Fields (P a)) (Enc : (a : X) → ProbComp (P a).EncCoins)
  (m : (a : X) → ReceiverCore.Memory (P a)) (K : (a : X) → (P a).Flight1)
  (ρ : (a : X) → (P a).Seed) (opp : (a : X) → (P a).Check → ZMod 2)
  (t : (a : X) → (P a).Table)

theorem receiverF4_finish_ppt
    (hs : ComputableInPolyTime (fun a => word (P a).saltCode (m a).η) i encBits)
    (ho₀ : ComputableInPolyTime (fun a => word (P a).offsetCode (m a).ξ.1) i encBits)
    (ho₁ : ComputableInPolyTime (fun a => word (P a).offsetCode (m a).ξ.2.1) i encBits)
    (nr : ComputableInPolyTime (fun a => Fintype.card (P a).Row) i encUnary)
    (nc : ComputableInPolyTime (fun a => Fintype.card (P a).Check) i encUnary)
    (row tag : X × ℕ → List Bool)
    (hr : ComputableInPolyTime row (encProd i encUnary) encBits)
    (ht : ComputableInPolyTime tag (encProd i encUnary) encBits)
    (hrEq : ∀ a (j : Fin (Fintype.card (P a).Row)), row (a,j.val) =
      word (P a).rowCtCode
        (univCt (t a) (K a) (m a).r (ρ a) (m a).ξ.1 (m a).ξ.2.1 (m a).ξ.2.2 ((P a).rowEnum.symm j)))
    (htEq : ∀ a (j : Fin (Fintype.card (P a).Check)), tag (a,j.val) =
      word (both zmod2Code) (tagsO (m a).r (m a).η (t a) (opp a) (ρ a) ((D a).checks.symm j))) :
    ComputableInPolyTime (fun a => word (flight4 (P a) (D a))
      ((rowsPart (P a) (Enc a)).pkt (t a) (m a).r (m a).η (m a).ξ (K a) (ρ a),
        tagsO (m a).r (m a).η (t a) (opp a) (ρ a))) i encBits := by
  have r := packed_vector_ppt (fun a => (P a).rowCtCode) _ nr row hr hrEq
  have v := packed_vector_ppt (fun _ => both zmod2Code) _ nc tag ht htEq
  refine (bitsAppend hs (bitsAppend ho₀ (bitsAppend ho₁ (bitsAppend r v)))).of_enc_eq fun a => ?_
  apply congrArg encBits
  simp only [flight4,word_prod,packetCode,rowsPart,List.append_assoc]
  rfl

end QromOT.BatchOT.Global.SimQPT
