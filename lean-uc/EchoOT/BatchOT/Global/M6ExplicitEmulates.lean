import EchoOT.BatchOT.Global.M6ExplicitError
import EchoOT.BatchOT.Global.M6DeckHonestCertificate

/-! # Emulation for the two strict machines with explicit defaults -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
namespace EchoOT.BatchOT.Global.M6Profile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open EchoOT.BatchOTq AuthenticatedLayout M6NetworkPorts M6NetworkBounds
open EchoOT.BatchOT.M6Hash
open M6Sender (KeyReplyPort Implementation)
open Turing.MultiTapeTM DepWordInterface Cslib.Probability
open M6Resample


variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]



variable (I : Instances F) (D : ∀ k, M6NetworkCodecs.Fields (F k))
    (sid : Sid) {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
    (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
    (A : Computational.Global.Adversary (M6SetupWords.deployment F sid)
      (boundary (LA := LA) F D external) (realNetwork F))
open M6SimQPTExplicit
open M6HonestQPTFamily (Data)
variable (d : ∀ k, M6SimQPTExplicit.Defaults (F k)) (draw : Samplers I sid)


variable (B : Data F)

variable [∀ k, Nonempty (F k).Row] [∀ k, Nonempty (F k).RowPub] [∀ k, Nonempty (F k).Key]
variable (coords : ∀ k, Codecs (F k)) {s : ℕ} (sidCode : Sid ↪ BitString s)
    {n m w : ℕ → ℕ} {port : KeyReplyPort F} (format : M6Sender.MatrixReplyFormat F n m w port)
    (noise : ∀ k, PMF (ZMod (2 ^ w k)))
    (law : ∀ k, (M6Sender.realRow (I.key k)).map (format.codec k) =
      LWE.publicMatrixLaw (n k) (m k) (noise k))
    (hard : QuantumAdviceDecisionLWE n m w noise) (rates : Rates I)


include rates law hard in
/-- The two one-time sampling errors are paid outside the cryptographic
reduction. They do not inherit a factor for the number of rows or reads. -/
theorem explicit_emulates (b : Tapes I B)
    (hw : M6NetworkWidths.PrimitiveBounds F D)
    (count : M6PartyUniform.Count F)
    (messageWidth : M6PartyUniform.MessageWidth F D)
    (messageValid : M6PartyUniform.MessageValidation F D)
    (valid : ComputableInPolyTime (fun x : ℕ × List Bool =>
      M6SetupWords.inCode (M6SetupWords.entryEnc (F x.1) sid) x.2)
      (encProd encUnary encBits) encBool)
    (width : ComputableInPolyTime (fun k =>
      GlobalLayout.addressBits (F k) Sid + GlobalLayout.answerBits (F k)) encUnary encUnary)
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (cert : ExplicitCert I D sid d draw external) (size : PPTParam 2 → ℕ)
    (hsize : PolyBounded (fun p => (encPPTParam 2 p).length) size)
    (bounded : ∀ (p : PPTParam 2) (st : (explicitMachine I sid d draw p.secParam p.corrupted).State),
      ((cert.codec p.secParam p.corrupted).enc st).length ≤ size p)
    (tests : ∀ A, (source F D sid (LA := LA) external).Eligible A →
      Tests I D sid (LA := LA) external A coords sidCode port) :
    Computational.Global.EmulatesOn (M6SetupWords.setup F sid)
      (source F D sid (LA := LA) external) (target F D sid (LA := LA) external)
      (explicitReal D sid (LA := LA) external B) (ideal D sid (LA := LA) external) := by
  intro A ha
  refine ⟨attached I D sid d draw external A,
    explicit_sampled_eligible I D sid d draw external A ha hw valid width cert size hsize bounded,
    fun _ _ ht => ⟨ht.1,trivial⟩, ?_⟩
  intro C Z hZ z hz
  have hA := M6AdversaryLift.liftQPT_of_fields F D sid (LA := LA) external ha count
    messageWidth messageValid valid width
  obtain ⟨a,had,T,hT,hb⟩ := joint_budget F D sid (LA := LA) external A C Z hw hcap control hA hZ z hz
  have mid := close_at_input I D sid (LA := LA) external A coords sidCode format noise law hard rates
    (tests A ha) C Z z T (fun k => T k * T k) T
    ⟨⟨a,had⟩,hz,hT,hT.mul hT,hT,fun k => (hb k).1,fun k => (hb k).2⟩

  apply negligible_of_le (((b.smallS.add b.smallR).add mid).add draw.negligibleSim)
  intro k
  have hr := explicit_real_error I D sid (LA := LA) external A B b C Z k (z k)
  rw [Game.advantage_comm] at hr
  have hi := explicit_ideal_error I D sid (LA := LA) external A d draw C Z k (z k)
  exact (Game.advantage_triangle _ _ _).trans
    (add_le_add ((Game.advantage_triangle _ _ _).trans (add_le_add hr le_rfl)) hi)

end EchoOT.BatchOT.Global.M6Profile
