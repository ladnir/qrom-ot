import QromOT.Efficiency.Passive.AdvanceDeployedPPT
import QromOT.Efficiency.Passive.Fresh
import QromOT.Efficiency.Simulator.Explicit.HandleCases
import QromOT.Efficiency.Honest.PartyActivation

/-! Discharging the simulator's no-corruption case. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Receiver.Rows CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTFrame hiding Word
open HonestQPTState (TapeFields)
open SimQPT (active view fresh honestMemory WidthFields FieldImages imported importedLend exported exportedLend
  NativeState MailCall mailCallEnc scheduleOf stateCode own normalize_state)
open SimQPTExplicit
open CertifiedFixedCodec.PassiveSchedule (isRead isDeliver party)
open HonestQPTSchedule (header_lift party_lift deliver_exact read_exact inject_exact)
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

open CertifiedPartyUniform PassiveQPTAdvance
open HonestQPTReadWord HonestQPTField HonestQPTState HonestQPTSender
open HonestQPTTags (CheckIndex)
open HonestQPTFirst (LocalWidths)

omit [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt] in
theorem party_none_ppt (w : FieldWidths F D T) :
    ComputableInPolyTime (fun k => word (partyReply (F k) (D k)) none) encUnary encBits := by
  have h : HasWidth (fun k => partyReply (F k) (D k)) := by
    simpa only [HasWidth,partyReply_width] using unary_add' (const 2) (unary_mul' w.n w.message)
  exact ((bitsReplicate false).comp h).of_enc_eq fun k =>
    congrArg encBits (HonestQPTParty.noReply_exact (D k)).symm

theorem passive_branch (W : WidthFields F T D I.hide tail) (V : FieldImages F T D I.hide tail)
    (w : FieldWidths F D T) (v : FieldValidity F D T)
    (defaultState : ∀ C, ComputableInPolyTime
      (fun k => word (stateCode I D sid T tail k C) (fallback k C)) encUnary encBits)
    (R : ReadFields F sid) (A : HonestQPTField.Algebra F D) (B : Crypto F D T)
    (M : PassiveQPT.MaskTails I.hide tail) (J : CheckIndex F D) (wa : LocalWidths F)
    (hd : ∀ k, R.fallback k = (d k).table)
    (hs : ComputableInPolyTime (fun j => word (F j).seedCode (d j).seed) encUnary encBits)
    (hu : IsPPTOn encUnary encBits (fun k => word (choice (F k)) <$> ProbComp.uniform (F k).Choice))
    (hY : IsPPTOn encUnary encBits (fun k => word (pairs (F k) (D k)) <$> ProbComp.uniform (F k).Pairs)) :
    branchPPT I D sid T tail d draw fallback external ∅ := by
  exact explicit_other_handle_ppt I D sid T tail d draw fallback external ∅ (.inl rfl) W V
    defaultState (party_none_ppt D T w)
    (explicit_passive_schedule_ppt I D sid T tail d draw fallback external W V w v defaultState
      (PassiveQPT.freshView D sid external R A B M J d)
      (PassiveQPT.freshView_ppt D sid external R A B M J d w wa W.tail v.seed hs)
      (PassiveQPT.freshView_exact D sid external R A B M J d hd) hu hY)

end QromOT.BatchOT.Global.SimQPTExplicit
