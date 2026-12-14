import EchoOT.BatchOT.Global.M6GlobalAbsorb
import EchoOT.BatchOT.Global.M6GlobalLiftCertificate
import EchoOT.BatchOT.Global.M6NetworkPorts
import EchoOT.BatchOT.Global.M6SetupWordsUniform
import EchoOT.BatchOT.Global.M6PartyUniform

/-! # The authenticated real adversary lifts without an extra efficiency premise -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6AdversaryLift

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Turing.MultiTapeTM
open EchoOT.BatchOTq M6NetworkPorts

variable {Sid : Type} [Session Sid]
  (F : ℕ → Params) (D : ∀ k, M6NetworkCodecs.Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

abbrev source : Computational.Global.Profile (M6SetupWords.deployment F sid)
    (boundary F D external) (realNetwork F) :=
  Computational.Global.Profile.all (realRouted F D external)

theorem party_lendCard :
    DepLift.HasLendCard 2 (boundary F D external).party.words (boundary F D external).party.card :=
  ComputableInPolyTime.const 0

/-- Eligibility already provides the stamped, routed controller's strict
certificate. The only additional algorithms are the two pass-through ports'
normalizers and the setup's lending width. -/
theorem liftQPT_of_eligible
    {A : Computational.Global.Adversary (M6SetupWords.deployment F sid) (boundary F D external)
      (realNetwork F)} (hA : (source F D sid external).Eligible A)
    (party : (partyWords F D).UniformNormalization)
    (valid : ComputableInPolyTime (fun x : ℕ × List Bool =>
      M6SetupWords.inCode (M6SetupWords.entryEnc (F x.1) sid) x.2)
      (encProd encUnary encBits) encBool)
    (width : ComputableInPolyTime (fun k =>
      GlobalLayout.addressBits (F k) Sid + GlobalLayout.answerBits (F k)) encUnary encUnary) :
    Computational.Global.liftQPT (source F D sid external) A := by
  exact M6GlobalLift.isDepQPTFamily hA.1 party
    (M6SetupWords.uniformNormalization F sid valid)
    (party_lendCard F D external)
    (M6SetupWords.hasLendCard F sid width)

/-- The real profile needs only the scalar message codec and the encoded setup
field algorithms to transport the eligible adversary through absorption. -/
theorem liftQPT_of_fields
    {A : Computational.Global.Adversary (M6SetupWords.deployment F sid) (boundary F D external)
      (realNetwork F)} (hA : (source F D sid external).Eligible A)
    (count : M6PartyUniform.Count F)
    (messageWidth : M6PartyUniform.MessageWidth F D)
    (messageValid : M6PartyUniform.MessageValidation F D)
    (writeValid : ComputableInPolyTime (fun x : ℕ × List Bool =>
      M6SetupWords.inCode (M6SetupWords.entryEnc (F x.1) sid) x.2)
      (encProd encUnary encBits) encBool)
    (publicWidth : ComputableInPolyTime (fun k =>
      GlobalLayout.addressBits (F k) Sid + GlobalLayout.answerBits (F k)) encUnary encUnary) :
    Computational.Global.liftQPT (source F D sid external) A :=
  liftQPT_of_eligible F D sid external hA
    (M6PartyUniform.uniformNormalization F D count messageWidth messageValid) writeValid publicWidth

end EchoOT.BatchOT.Global.M6AdversaryLift
