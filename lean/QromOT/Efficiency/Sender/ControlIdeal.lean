import QromOT.Efficiency.Sender.ControlProject
import QromOT.Efficiency.Simulator.Explicit.ReceiverPoll
import QromOT.Efficiency.Simulator.Explicit.SenderIdealWords

/-! # The corrupt-sender simulator's ideal requests -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace QromOT.BatchOT.Global.CertifiedSenderControl

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkPorts CertifiedNetworkCodecs
open HonestQPTFrame HonestQPTState CertifiedPartyUniform SimQPT SimQPTExplicit
open Turing.MultiTapeTM ComputableInPolyTime
open CertifiedFixedCodec.PassiveSchedule (noMessage noMessage_exact)
open CertifiedFixedCodec (word_transfer)

variable {P : Params} {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, RowHiding (F k)} {tl : ∀ k, BitCode (H k).Tail}
  {X : Type} {e : X ↪ Word} {k : X → ℕ} {s : X → Word}

variable {Sid : Type} [Session Sid] (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

abbrev lower (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (cap : ℕ) {Y : Type}
    (p : SenderRuntime.Runtime (F k) Sid Y) :=
  lowerSender sid ((imported D sid external).atParam k) (importedLend D sid external k) pos cap p

def sendReq (D : Fields P) (pairs : Word) :=
  false :: false :: tag [false,false] pairs (batchInput P D).width

theorem sendReq_exact (D : Fields P) (m : P.Pairs) :
    sendReq D (word (pairs P D) m) = false :: word (partyRequest P D) (0,.send m) := by
  let sf : Fin 3 → Type := ![P.Pairs,P.Choice,Unit]
  let sc : (j : Fin 3) → BitCode (sf j) := Fin.cases (pairs P D)
    (Fin.cases (choice P) (Fin.cases BitCode.unit (fun j => nomatch j)))
  rw [partyRequest,word_prod]
  change _ = false :: (word partyIndex 0 ++ word (BitCode.tagged sc) ⟨(0 : Fin 3),m⟩)
  have hi : word partyIndex 0 = [false] := by decide
  have hj : tagWord (0 : Fin 3) = [false,false] := by decide
  rw [word_tagged_single sc 0 m,hi,hj]
  have hw : (batchInput P D).width = 2 + BitCode.supWidth (Equiv.refl _) sc := rfl
  simp only [sendReq,tag,hw,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel_left,length_word]
  rfl

theorem sendReq_lift (W : WidthFields F T D H tl)
    (hk : ComputableInPolyTime k e encUnary) (hs : ComputableInPolyTime s e encBits) :
    ComputableInPolyTime (fun x => sendReq (D (k x)) (s x)) e encBits :=
  bitsCons (const false) (bitsCons (const false) (tag_ppt (const [false,false]) hs
    ((width_batchInput F D W.outputs W.message).comp hk)))

variable (j : ℕ) (pos : WirePos (ReceiverRuntime.W (F j) Sid)) (cap : ℕ)

theorem send_unit (m : (F j).Pairs) :
    networkWord D sid external (sendReq (D j) (word (pairs (F j) (D j)) m)) cap (fun _ => ()) =
    (fun _ => ()) <$> lower D sid external j pos cap
      (SenderRuntime.callIdeal (Sid := Sid) (.inl (0,.send m))) := by
  rw [sendReq_exact,lower,lowerSender_ideal,lowerRuntime_ideal,qLowerWith_query_inr,ideal_loan_positions,
    Functor.map_map,Functor.map_map]
  rfl

theorem abort_unit :
    networkWord D sid external [true,false,false,true] cap (fun _ => ()) =
    (fun _ => ()) <$> lower D sid external j pos cap
      (SenderRuntime.callIdeal (Sid := Sid) (.inr .abort)) := by
  rw [lower,lowerSender_ideal,lowerRuntime_ideal,qLowerWith_query_inr,ideal_loan_positions,
    Functor.map_map,Functor.map_map]
  rfl

theorem deliver_unit :
    networkWord D sid external [true,false,true,false] cap (fun _ => ()) =
    (fun _ => ()) <$> lower D sid external j pos cap
      (SenderRuntime.callIdeal (Sid := Sid) (.inr .deliver)) := by
  rw [lower,lowerSender_ideal,receiver_deliver_unit D sid external j pos cap]

end QromOT.BatchOT.Global.CertifiedSenderControl
