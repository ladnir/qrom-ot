import QromOT.Efficiency.Realization.DefaultFallback
import QromOT.Efficiency.Oracle.Gate.Overlay

/-! The strict deployment theorem with canonical initialization and circuit. -/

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

abbrev draws : Samplers I sid :=
  draw I D sid r (realData I D sid r d) a (realTapes I D sid r d a)

theorem strict
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (mask : PassiveQPT.MaskTails I.hide r.tail)
    (sender : branchPPT I D sid r.tapes r.tail (defaults I D sid r)
      (draws I D sid r d a) (fallback I D sid r d) external {0})
    (receiver : branchPPT I D sid r.tapes r.tail (defaults I D sid r)
      (draws I D sid r d a) (fallback I D sid r d) external {1})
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
  obtain ⟨circuit⟩ := exists_doubleQuery (enc := encUnary) (fun _ => sidCode) coords (fun _ => sid)
    r.publicWords.addr r.publicWords.ans r.publicWords.route r.publicWords.encode
  exact CertifiedStrictInitFamily.strict_from_init I D sid external r (realData I D sid r d) a
    (realTapes I D sid r d a) r.publicWords.valid hcap control (fallback I D sid r d)
    (fun C => (fallbackWord I D sid r d C).ppt) mask sender receiver circuit format noise law hard rates
    (realWords I D sid r d)

end QromOT.BatchOT.Global.CertifiedStrictDefault
