import QromOT.Efficiency.Network.Ideal

/-! # Uniform readiness tests on the ideal status reply word -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open CertifiedNetworkPorts CertifiedNetworkIdeal

/-- A normalized status reply has a one-bit presence tag followed by the
four fixed-width status fields. -/
theorem backdoor_status_word (s : OTStatus) :
    word backdoorReply (.status s) =
      [true,s.senderReady,s.receiverReady,s.delivered,s.aborted] := by
  rcases s with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem backdoor_ack_word : word backdoorReply .ack = [false,false,false,false,false] := by
  decide

def readiness (sender : Bool) : OTBackdoorReply → Bool
  | .ack => false
  | .status s => if sender then s.senderReady else s.receiverReady

def readinessWord (sender : Bool) (w : List Bool) : Bool :=
  w.headD false && ((w.drop (if sender then 1 else 2)).headD false)

theorem readinessWord_exact (sender : Bool) (r : OTBackdoorReply) :
    readinessWord sender (word backdoorReply r) = readiness sender r := by
  cases r with
  | ack => rw [backdoor_ack_word]; rfl
  | status s => rw [backdoor_status_word]; cases sender <;> rfl

theorem readinessWord_ppt (sender : Bool) :
    ComputableInPolyTime (readinessWord sender) encBits encBool := by
  have hh : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool :=
    headD false
  have hd : ComputableInPolyTime (fun w : List Bool => w.drop (if sender then 1 else 2))
      encBits encBits :=
    (dropUnary (encA := encBool)).comp ((id' (encIn := encBits)).prod (const _))
  exact bool_and.comp (hh.prod (hh.comp hd))

/-- Totalize replies through the actual backdoor codec before reading status.
The fixed format uses a single uniform decoder, including malformed replies. -/
theorem decoded_readiness_ppt (sender : Bool) :
    ComputableInPolyTime (fun w => readiness sender (readWord backdoorReply .ack w)) encBits encBool := by
  have h := (decoder backdoorReply .ack).computableInPolyTime
  refine ((readinessWord_ppt sender).comp (h.of_enc_eq (encD := encBits)
    (g := fun w => word backdoorReply (readWord backdoorReply .ack w)) (fun _ => rfl))).of_enc_eq ?_
  intro w
  exact congrArg encBool (readinessWord_exact sender _).symm

end QromOT.BatchOT.Global.SimQPT
