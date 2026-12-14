import QromOT.Efficiency.Simulator.Receiver.ResultLayout

/-! # Strict packing of the receiver response and state update -/

noncomputable section
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Probability QromOT.BatchOTq Compact
open CertifiedNetworkPorts CertifiedNetworkCodecs
open HonestQPTState (TapeFields)
open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {i : X ↪ List Bool} {P : X → Params}
    (D : (x : X) → Fields (P x)) (T : (x : X) → TapeFields (P x))
    (s : (x : X) → ReceiverCore.Memory (P x)) (K : (x : X) → (P x).Flight1)
    (ρ : (x : X) → (P x).Seed) (r : (x : X) → (P x).Flight4)
    (box : (x : X) → Option (FS.Message (P x))) (ok : X → Bool)

theorem keys_result_word_ppt
    (hok : ComputableInPolyTime ok i encBool)
    (hcore : ComputableInPolyTime (fun x => word (receiverCore (P x) (T x) (D x)) (s x)) i encBits)
    (hstable : ComputableInPolyTime (fun x => receiverStableWord (D x) (T x) (s x)) i encBits)
    (hbox : ComputableInPolyTime (fun x => word (realReply (P x) (D x)) (box x)) i encBits)
    (hnone : ComputableInPolyTime (fun x => word (realReply (P x) (D x)) none) i encBits)
    (hres : ComputableInPolyTime (fun x => word (realReply (P x) (D x)) (some (.response (r x)))) i encBits)
    (hstage : ComputableInPolyTime (fun x => word (receiverStage (P x) (D x)) .wait5) i encBits)
    (hout : ComputableInPolyTime (fun x => word (option (flight (P x) (D x))) (some (.f4 (r x)))) i encBits)
    (hseed : ComputableInPolyTime (fun x => word (option (flight (P x) (D x))) (some (.f3 (ρ x)))) i encBits)
    (hpacket : ComputableInPolyTime (fun x => word (option (packetCode (P x))) (some (r x).1)) i encBits) :
    ComputableInPolyTime (fun x => let u := keysResult (s x) (K x) (ρ x) (r x) (ok x)
      word (receiverResultCode (P x) (D x) (T x)) (u.1,⟨u.2,box x⟩)) i encBits := by
  have hgood := bitsAppend (bitsAppend (bitsAppend (bitsAppend
    (bitsAppend (bitsAppend hres hstable) hstage) hout) hseed) hpacket) hbox
  have hbad := bitsAppend (bitsAppend hnone hcore) hbox
  exact (hok.ite hgood hbad).of_enc_eq fun x => congrArg encBits
    (keys_result_layout (D x) (T x) (s x) (K x) (ρ x) (r x) (ok x) (box x))

end QromOT.BatchOT.Global.SimQPT
