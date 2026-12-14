import QromOT.Efficiency.Realization.Receiver
import QromOT.Efficiency.Realization.Ledger

/-! The deployed witness uses the very same simulator as the finite bound. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedStrictDefault

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq Receiver.Rows AuthenticatedLayout CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts
open QromOT.BatchOT.CertifiedHash
open CertifiedSender (KeyReplyPort)
open SimQPTExplicit
open CertifiedStrictInitFamily (defaults draw)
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

open CertifiedStrictInitFamily (netBounds realAlgorithms assembledHandle simImages)

theorem witness_of_sender
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (mask : PassiveQPT.MaskTails I.hide r.tail)
    (sender : branchPPT I D sid r.tapes r.tail (defaults I D sid r)
      (draws I D sid r d a) (fallback I D sid r d) external {0})
    {n m w : ℕ → ℕ} (format : CertifiedSender.MatrixReplyFormat F n m w port)
    (noise : ∀ k, PMF (ZMod (2 ^ w k)))
    (law : ∀ k, (CertifiedSender.realRow (I.key k)).map (format.codec k) =
      LWE.publicMatrixLaw (n k) (m k) (noise k))
    (hard : QuantumAdviceDecisionLWE n m w noise) (rates : Rates I)
    (A : Computational.Global.Adversary (CertifiedSetupWords.deployment F sid)
      (boundary (LA := LA) F D external) (realNetwork F))
    (ha : (source F D sid (LA := LA) external).Eligible A) :
    Computational.Global.Witness (CertifiedSetupWords.setup F sid)
      (source F D sid (LA := LA) external) (target F D sid (LA := LA) external)
      (explicitReal D sid (LA := LA) external (realData I D sid r d))
      (ideal D sid (LA := LA) external) A (simulator I D sid external r d a A) := by
  let B := realData I D sid r d
  let b := realTapes I D sid r d a
  let f := fallback I D sid r d
  let W := widths I D sid r
  let V := simImages r.images r.tailCode.valid
  let ds := defaults I D sid r
  let sm := draws I D sid r d a
  have width := ComputableInPolyTime.unary_add' r.read.addressWidth r.read.answerWidth
  have valid := r.publicWords.valid
  have hw := netBounds r.sizes
  refine ⟨?_, fun _ _ ht => ⟨ht.1,trivial⟩, ?_⟩
  · have init := PassiveQPTInit.samplers_init_ppt I sid r.sizes r.passive W a B b f
    have handle := assembledHandle I D sid external r B a b f
      (fun C => (fallbackWord I D sid r d C).ppt) mask sender (receiver_branch I D sid external r d a)
    let cert := explicitCertificate I D sid r.tapes r.tail ds sm f external W V
      (fun C => (fallbackWord I D sid r d C).ppt) init handle
    refine explicit_sampled_eligible I D sid ds sm external A ha hw valid width cert _
      (explicit_bound I D r.tapes r.tail W) ?_
    intro p st
    exact le_of_eq (explicit_codec_width I D sid r.tapes r.tail ds sm f p.secParam p.corrupted st)
  intro C Z hZ z hz
  have hA := CertifiedAdversaryLift.liftQPT_of_fields F D sid (LA := LA) external ha r.sizes.n
    r.sizes.message r.images.message valid width
  obtain ⟨advice,had,T,hT,hb⟩ := joint_budget F D sid (LA := LA) external A C Z hw hcap control hA hZ z hz
  obtain ⟨loss,charge,bound⟩ := ledger I D sid external r d a format noise law rates A C Z z T
    (fun k => T k * T k) T
    ⟨⟨advice,had⟩,hz,hT,hT.mul hT,hT,fun k => (hb k).1,fun k => (hb k).2⟩
  have small := (charge.negligible format hard).add
    (rates.small (T + fun k => T k * T k) (hT.add (hT.mul hT)))
  exact negligible_of_le (((b.smallS.add b.smallR).add small).add sm.negligibleSim) bound

end QromOT.BatchOT.Global.CertifiedStrictDefault
