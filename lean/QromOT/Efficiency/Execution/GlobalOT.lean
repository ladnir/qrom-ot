import QromOT.Efficiency.Realization.Sender
import QromOT.Efficiency.Realization.Witness
import QromOT.Efficiency.Realization.Order

/-!
# Strict computational OT with an authenticated global quantum random oracle

The environment retains its quantum advice and access to the shared setup.
Only the ideal forwarding resource speaks for the target. The choice of row
order below affects the simulator alone. Both algorithms tested against LWE
are compiled from the same data as the protocol.
 -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedProfile

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq Receiver.Rows AuthenticatedLayout CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts
open QromOT.BatchOT.CertifiedHash
open CertifiedSender (KeyReplyPort)
open SimQPTExplicit
open CertifiedStrictDefault
open Turing.MultiTapeTM DepWordInterface

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] [∀ k, Nonempty (F k).Salt]
  [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  [∀ k, Nonempty (F k).Row] [∀ k, Nonempty (F k).RowPub] [∀ k, Nonempty (F k).Key]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  {s : ℕ} {sidCode : Sid ↪ BitString s} {coords : ∀ k, Codecs (F k)} {port : KeyReplyPort F}
  (r : ReductionFields I D sid port sidCode coords) (d : ScalarDefaults I D sid r)
  (a : PassiveQPTInit.ScalarAccuracy r.passive)

include a in
/-- The real protocol is strictly efficient. For every eligible adversary
there is one eligible simulator for all corruption sets, testers and auxiliary
inputs. Both profiles are `Profile.all` on the given boundary. The control
reply bound belongs to that boundary. No assumption on a whole simulator,
distinguisher, or real/ideal execution is required. -/
theorem strict_global_ot
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (mask : PassiveQPT.MaskTails I.hide r.tail)
    (full : ∀ k, Function.Surjective (D k).outSeed.enc)
    {n m w : ℕ → ℕ} (format : CertifiedSender.MatrixReplyFormat F n m w port)
    (noise : ∀ k, PMF (ZMod (2 ^ w k)))
    (law : ∀ k, (CertifiedSender.realRow (I.key k)).map (format.codec k) =
      LWE.publicMatrixLaw (n k) (m k) (noise k))
    (hard : QuantumAdviceDecisionLWE n m w noise) (rates : Rates I) :
    Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
      ((explicitReal D sid (LA := LA) external (realData I D sid r d)).protocol k) k C)
      (CertifiedSetupWords.words F sid) (HonestQPTFamily.exported D)
      (CertifiedSetupWords.presentation F sid).lend HonestQPTFamily.lendCard) ∧
    Computational.Global.EmulatesOn (CertifiedSetupWords.setup F sid)
      (source F D sid (LA := LA) external) (target F D sid (LA := LA) external)
      (explicitReal D sid (LA := LA) external (realData I D sid r d)) (ideal D sid (LA := LA) external) := by
  refine ⟨⟨HonestQPTFamily.certificate (realData I D sid r d) D r.tapes sid r.read
    (CertifiedStrictInitFamily.realAlgorithms I D sid r (realData I D sid r d) (realWords I D sid r d))⟩, ?_⟩
  let J := ordered I
  let R := orderedFields I D sid r
  let v := orderedDefaults I D sid r d
  have hs := CertifiedStrictDefault.sender J D sid external R v a full (fun _ => rfl)
  rw [← same_realData I D sid r d]
  intro A ha
  exact ⟨simulator J D sid external R v a A,
    witness_of_sender J D sid external R v a hcap control mask hs format noise law hard
      (orderedRates I rates) A ha⟩

end QromOT.BatchOT.Global.CertifiedProfile
