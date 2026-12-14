import QromOT.Efficiency.Simulator.Explicit.CorrectionActive
import QromOT.Efficiency.Simulator.Explicit.ReceiverQuiet
import QromOT.Efficiency.Simulator.Explicit.HandleCases

/-! # Strict simulator certificate for the corrupt-receiver activation -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts SimQPT CertifiedPartyUniform
open HonestQPTState (TapeFields)
open HonestQPTField HonestQPTReadWord HonestQPTFirst HonestQPTTags
open HonestQPTFrame (FieldWidths FieldValidity)
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (d : ∀ k, Defaults (F k)) (draw : Samplers I sid) (fallback : ∀ k C, NativeState I sid k C)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (IX : CheckIndex F D)

include A B IX in
theorem explicit_receiver_branch_ppt
    (w : WidthFields F T D I.hide tail) (v : FieldImages F T D I.hide tail)
    (defaultState : ∀ C, ComputableInPolyTime
      (fun k => word (stateCode I D sid T tail k C) (fallback k C)) encUnary encBits)
    (wNet : FieldWidths F D T) (vNet : FieldValidity F D T)
    (wa : LocalWidths F) (hd : ∀ k, R.fallback k = (d k).table)
    (seedWord : ComputableInPolyTime (fun k => word (F k).seedCode (d k).seed) encUnary encBits) :
    branchPPT I D sid T tail d draw fallback external {1} := by
  let X := MailCall D external
  let E := mailCallEnc D external
  let par (x : X) := x.1.secParam
  let cap (x : X) := x.1.replyBound
  let q (x : X) := scheduleOf D external x
  let s (x : X) := receiverLocalState I D sid T tail d draw fallback external x
  let qw (x : X) := word (schedule (F (par x)) (D (par x))) (q x)
  let sw (x : X) := word (receiverMemory (F (par x)) (T (par x)) (D (par x))) (s x)
  have hk : ComputableInPolyTime par E encUnary := by unfold par E mailCallEnc encHandlerCall; fun_prop
  have hcap : ComputableInPolyTime cap E encUnary := by unfold cap E mailCallEnc encHandlerCall; fun_prop
  have hq : ComputableInPolyTime qw E encBits := receiver_schedule_word_ppt D T external wNet vNet
  have hs : ComputableInPolyTime sw E encBits := receiver_state_word_ppt I D sid T tail d draw fallback external w v defaultState
  let quiet (x : X) := receiverQuietWord (D (par x)) (T (par x)) (qw x) (sw x)
  let keys (x : X) := receiverKeysOnWords D sid external R A B IX d (par x) (cap x) (qw x) (sw x)
  let correction (x : X) := correctionOnWords D sid external R A B (par x) (cap x) (qw x) (sw x)
  have hQuiet : ComputableInPolyTime quiet E encBits := receiverQuietWord_ppt w hk hq hs
  have hKeys : IsOraclePPTOn E encBits keys :=
    receiverKeysOnWords_ppt D sid external R A B IX d wNet w wa vNet.seed seedWord hk hcap hq hs
  have hCorrection : IsOraclePPTOn E encBits correction :=
    correctionOnWords_ppt D sid external R A B wNet w wa vNet.message hk hcap hq hs
  have hw : ComputableInPolyTime (fun k => (realReply (F k) (D k)).width) encUnary encUnary :=
    width_option (width_message w)
  apply explicit_receiver_handle_ppt I D sid T tail d draw fallback external w v defaultState (defaultReply_ppt F D wNet.n wNet.message) hw
  apply explicit_receiver_schedule_ppt I D sid T tail d draw fallback external w v defaultState wNet vNet
    quiet keys correction hQuiet hKeys hCorrection
  · exact fun x r h => receiverQuietWord_exact (D (par x)) (T (par x)) (q x) (s x) r h
  · intro x K box h
    let pos := WirePos.frame (own I sid (par x)) ((realRouted F D external).card (par x) (.inr (q x)))
      (exportedLend D external (par x) (.inr (q x)))
    have hp : ∀ j : ReceiverRuntime.Reg (F (par x)) Sid, pos (.inl j) = j.val := by
      intro j
      exact Nat.zero_add j.val
    rw [show keys x = _ from receiverKeysOnWords_exact D sid external R A B IX d (par x)
      (cap x) (I.enc (par x)) (hd (par x)) pos hp (s x) (q x) K box h]
    simp only [receiverKeyBranch,Functor.map_map]
    rfl
  · intro x f box h
    let pos := WirePos.frame (own I sid (par x)) ((realRouted F D external).card (par x) (.inr (q x)))
      (exportedLend D external (par x) (.inr (q x)))
    have hp : ∀ j : ReceiverRuntime.Reg (F (par x)) Sid, pos (.inl j) = j.val := by
      intro j
      exact Nat.zero_add j.val
    rw [show correction x = _ from correctionOnWords_exact D sid external R A B (par x) (cap x)
      (d (par x)) (hd (par x)) pos hp (s x) (q x) f box h]
    simp only [receiverCorrectionBranch,Functor.map_map]
    rfl

end QromOT.BatchOT.Global.SimQPTExplicit
