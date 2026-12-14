import EchoOT.BatchOT.Global.M6PassiveQPTAdvanceDeployedPPT
import EchoOT.BatchOT.Global.M6PassiveQPTFresh
import EchoOT.BatchOT.Global.M6SimQPTExplicitHandleCases
import EchoOT.BatchOT.Global.M6HonestQPTPartyActivation

/-! Discharging the simulator's no-corruption case. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Receiver.Rows M6Profile M6NetworkCodecs M6NetworkPorts
open M6HonestQPTFrame hiding Word
open M6HonestQPTState (TapeFields)
open M6SimQPT (active view fresh honestMemory WidthFields FieldImages imported importedLend exported exportedLend
  NativeState MailCall mailCallEnc scheduleOf stateCode own normalize_state)
open M6SimQPTExplicit
open M6FixedCodec.PassiveSchedule (isRead isDeliver party)
open M6HonestQPTSchedule (header_lift party_lift deliver_exact read_exact inject_exact)
open Turing.MultiTapeTM ComputableInPolyTime
open ReceiverRuntime (Schedule)

variable {F : ℕ → Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (d : ∀ k, Defaults (F k)) (draw : Samplers I sid) (fallback : ∀ k C, NativeState I sid k C)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

open M6PartyUniform M6PassiveQPTAdvance
open M6HonestQPTReadWord M6HonestQPTField M6HonestQPTState M6HonestQPTSender
open M6HonestQPTTags (CheckIndex)
open M6HonestQPTFirst (LocalWidths)

omit [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt] in
theorem party_none_ppt (w : FieldWidths F D T) :
    ComputableInPolyTime (fun k => word (partyReply (F k) (D k)) none) encUnary encBits := by
  have h : HasWidth (fun k => partyReply (F k) (D k)) := by
    simpa only [HasWidth,partyReply_width] using unary_add' (const 2) (unary_mul' w.n w.message)
  exact ((bitsReplicate false).comp h).of_enc_eq fun k =>
    congrArg encBits (M6HonestQPTParty.noReply_exact (D k)).symm

theorem passive_branch (W : WidthFields F T D I.hide tail) (V : FieldImages F T D I.hide tail)
    (w : FieldWidths F D T) (v : FieldValidity F D T)
    (defaultState : ∀ C, ComputableInPolyTime
      (fun k => word (stateCode I D sid T tail k C) (fallback k C)) encUnary encBits)
    (R : ReadFields F sid) (A : M6HonestQPTField.Algebra F D) (B : Crypto F D T)
    (M : M6PassiveQPT.MaskTails I.hide tail) (J : CheckIndex F D) (wa : LocalWidths F)
    (hd : ∀ k, R.fallback k = (d k).table)
    (hs : ComputableInPolyTime (fun j => word (F j).seedCode (d j).seed) encUnary encBits)
    (hu : IsPPTOn encUnary encBits (fun k => word (choice (F k)) <$> ProbComp.uniform (F k).Choice))
    (hY : IsPPTOn encUnary encBits (fun k => word (pairs (F k) (D k)) <$> ProbComp.uniform (F k).Pairs)) :
    branchPPT I D sid T tail d draw fallback external ∅ := by
  exact explicit_other_handle_ppt I D sid T tail d draw fallback external ∅ (.inl rfl) W V
    defaultState (party_none_ppt D T w)
    (explicit_passive_schedule_ppt I D sid T tail d draw fallback external W V w v defaultState
      (M6PassiveQPT.freshView D sid external R A B M J d)
      (M6PassiveQPT.freshView_ppt D sid external R A B M J d w wa W.tail v.seed hs)
      (M6PassiveQPT.freshView_exact D sid external R A B M J d hd) hu hY)

end EchoOT.BatchOT.Global.M6SimQPTExplicit
