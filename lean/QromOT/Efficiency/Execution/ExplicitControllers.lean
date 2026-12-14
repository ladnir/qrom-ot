import QromOT.Efficiency.Execution.ExplicitEmulates

/-! # The two controller certificates supply both tests for every admitted context -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
namespace QromOT.BatchOT.Global.CertifiedProfile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkPorts CertifiedNetworkBounds
open QromOT.BatchOT.CertifiedHash
open CertifiedSender (KeyReplyPort Implementation)
open Turing.MultiTapeTM DepWordInterface Cslib.Probability
open CertifiedResample


variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]



variable (I : Instances F) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k))
    (sid : Sid) {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
    (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
    (A : Computational.Global.Adversary (CertifiedSetupWords.deployment F sid)
      (boundary (LA := LA) F D external) (realNetwork F))
open SimQPTExplicit
open HonestQPTFamily (Data)
variable (d : ∀ k, SimQPTExplicit.Defaults (F k)) (draw : Samplers I sid)


variable (B : Data F)

variable [∀ k, Nonempty (F k).Row] [∀ k, Nonempty (F k).RowPub] [∀ k, Nonempty (F k).Key]
variable (coords : ∀ k, Codecs (F k)) {s : ℕ} (sidCode : Sid ↪ BitString s)
    {n m w : ℕ → ℕ} {port : KeyReplyPort F} (format : CertifiedSender.MatrixReplyFormat F n m w port)
    (noise : ∀ k, PMF (ZMod (2 ^ w k)))
    (law : ∀ k, (CertifiedSender.realRow (I.key k)).map (format.codec k) =
      LWE.publicMatrixLaw (n k) (m k) (noise k))
    (hard : QuantumAdviceDecisionLWE n m w noise) (rates : Rates I)


open CertifiedFixed
open SimQPT (WidthFields FieldImages)
open HonestQPTState (TapeFields)

include rates law hard in
/-- The two one-time sampling errors are paid outside the cryptographic
reduction. They do not inherit a factor for the number of rows or reads. -/
theorem emulates_of_controllers (b : Tapes I B)
    (hw : CertifiedNetworkWidths.PrimitiveBounds F D)
    (count : CertifiedPartyUniform.Count F)
    (messageWidth : CertifiedPartyUniform.MessageWidth F D)
    (messageValid : CertifiedPartyUniform.MessageValidation F D)
    (valid : ComputableInPolyTime (fun x : ℕ × List Bool =>
      CertifiedSetupWords.inCode (CertifiedSetupWords.entryEnc (F x.1) sid) x.2)
      (encProd encUnary encBits) encBool)
    (width : ComputableInPolyTime (fun k =>
      GlobalLayout.addressBits (F k) Sid + GlobalLayout.answerBits (F k)) encUnary encUnary)
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    {T : ∀ k, TapeFields (F k)} {tail : ∀ k, BitCode (I.hide k).Tail}
    (fallback : ∀ k C, SimQPT.NativeState I sid k C)
    (wf : WidthFields F T D I.hide tail) (v : FieldImages F T D I.hide tail)
    (hd : ∀ C, ComputableInPolyTime (fun k => word (SimQPT.stateCode I D sid T tail k C)
      (fallback k C)) encUnary encBits)
    (init : SimQPT.InitPPT I D sid T tail draw fallback)
    (handle : ExplicitHandlePPT I D sid T tail d draw fallback external)
    {circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid)}
    (a : Widths F sidCode coords) (hn : port.UniformNormalization)
    (hs : ∀ p, Nonempty (senderController I D sid port circuit p))
    (hp : ∀ p, Nonempty (passiveController I D sid port circuit p)) :
    Computational.Global.EmulatesOn (CertifiedSetupWords.setup F sid)
      (source F D sid (LA := LA) external) (target F D sid (LA := LA) external)
      (explicitReal D sid (LA := LA) external B) (ideal D sid (LA := LA) external) := by
  let cert := explicitCertificate I D sid T tail d draw fallback external wf v hd init handle
  refine explicit_emulates I D sid (LA := LA) external d draw B coords sidCode format noise law hard rates
    b hw count messageWidth messageValid valid width hcap control cert _
    (explicit_bound I D T tail wf) ?_ ?_
  · intro p st
    exact le_of_eq (explicit_codec_width I D sid T tail d draw fallback p.secParam p.corrupted st)
  · intro A _
    exact tests_of_controllers I D sid (LA := LA) external A a hw hn hs hp

end QromOT.BatchOT.Global.CertifiedProfile
