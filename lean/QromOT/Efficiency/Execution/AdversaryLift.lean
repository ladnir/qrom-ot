import QromOT.Efficiency.Execution.GlobalAbsorb
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.LiftCertificate
import QromOT.Efficiency.Network.Ports
import QromOT.Efficiency.Setup.Uniform
import QromOT.Efficiency.Execution.PartyUniform

/-! # The authenticated real adversary lifts without an extra efficiency premise -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedAdversaryLift

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Turing.MultiTapeTM
open QromOT.BatchOTq CertifiedNetworkPorts

variable {Sid : Type} [Session Sid]
  (F : ℕ → Params) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

abbrev source : Computational.Global.Profile (CertifiedSetupWords.deployment F sid)
    (boundary F D external) (realNetwork F) :=
  Computational.Global.Profile.all (realRouted F D external)

theorem party_lendCard :
    HasLendCard 2 (boundary F D external).party.words (boundary F D external).party.card :=
  ComputableInPolyTime.const 0

/-- Eligibility already provides the stamped, routed controller's strict
certificate. The only additional algorithms are the two pass-through ports'
normalizers and the setup's lending width. -/
theorem liftQPT_of_eligible
    {A : Computational.Global.Adversary (CertifiedSetupWords.deployment F sid) (boundary F D external)
      (realNetwork F)} (hA : (source F D sid external).Eligible A)
    (party : (partyWords F D).UniformNormalization)
    (valid : ComputableInPolyTime (fun x : ℕ × List Bool =>
      CertifiedSetupWords.inCode (CertifiedSetupWords.entryEnc (F x.1) sid) x.2)
      (encProd encUnary encBits) encBool)
    (width : ComputableInPolyTime (fun k =>
      GlobalLayout.addressBits (F k) Sid + GlobalLayout.answerBits (F k)) encUnary encUnary) :
    Computational.Global.liftQPT (source F D sid external) A := by
  exact QMachine.IsDepQPTFamily.gLiftAdversary hA.1 party
    (CertifiedSetupWords.uniformNormalization F sid valid)
    (party_lendCard F D external)
    (CertifiedSetupWords.hasLendCard F sid width)

/-- The real profile needs only the scalar message codec and the encoded setup
field algorithms to transport the eligible adversary through absorption. -/
theorem liftQPT_of_fields
    {A : Computational.Global.Adversary (CertifiedSetupWords.deployment F sid) (boundary F D external)
      (realNetwork F)} (hA : (source F D sid external).Eligible A)
    (count : CertifiedPartyUniform.Count F)
    (messageWidth : CertifiedPartyUniform.MessageWidth F D)
    (messageValid : CertifiedPartyUniform.MessageValidation F D)
    (writeValid : ComputableInPolyTime (fun x : ℕ × List Bool =>
      CertifiedSetupWords.inCode (CertifiedSetupWords.entryEnc (F x.1) sid) x.2)
      (encProd encUnary encBits) encBool)
    (publicWidth : ComputableInPolyTime (fun k =>
      GlobalLayout.addressBits (F k) Sid + GlobalLayout.answerBits (F k)) encUnary encUnary) :
    Computational.Global.liftQPT (source F D sid external) A :=
  liftQPT_of_eligible F D sid external hA
    (CertifiedPartyUniform.uniformNormalization F D count messageWidth messageValid) writeValid publicWidth

end QromOT.BatchOT.Global.CertifiedAdversaryLift
