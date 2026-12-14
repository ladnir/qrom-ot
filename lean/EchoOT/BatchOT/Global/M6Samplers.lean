import EchoOT.BatchOT.Global.M6Close
import EchoOT.BatchOT.Global.M6Resample

/-! # Accounting for bounded samplers in authenticated global OT -/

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



structure Samplers where
  honest : ∀ k j C, ProbComp (M6Real.protocol sid (I.enc k) (I.key k) j C).State
  simulator : ∀ k j C, ProbComp ((controller I sid k).machine j C).State
  realError : ℕ → NNReal
  simError : ℕ → NNReal
  negligibleReal : Negligible realError
  negligibleSim : Negligible simError
  honestClose : ∀ k C, CloseTo (M6Real.protocol sid (I.enc k) (I.key k) k C).init.eval
    (honest k k C).eval (realError k)
  simClose : ∀ k C, CloseTo ((controller I sid k).machine k C).init.eval
    (simulator k k C).eval (simError k)

variable (draw : Samplers I sid)

def sampledReal : Computational.Global.Family (M6SetupWords.deployment F sid)
    (boundary (LA := LA) F D external) (realNetwork F) where
  reg k _ := ReceiverReal.Reg (F k) Sid
  protocol k j C := reinit (M6Real.protocol sid (I.enc k) (I.key k) j C) (draw.honest k j C)

abbrev sampledController := fun k => reboot (controller I sid k) (draw.simulator k)

def sampledSim : Computational.Global.Adversary (M6SetupWords.deployment F sid)
    (boundary (LA := LA) F D external) (M6NetworkIdeal.idealNetwork F) :=
  fun k => AuthenticatedAbsorb.compSim (A k) (sampledController I sid draw k)

theorem ideal_error (C : Finset (Fin 2)) (Z : Computational.Global.Tester
    (M6SetupWords.deployment F sid) (boundary (LA := LA) F D external) C)
    (k : ℕ) (z : List Bool) :
    Game.advantage
      (Computational.Global.run (M6SetupWords.setup F sid) (ideal D sid (LA := LA) external)
        (sim I D sid external A) C Z k z)
      (Computational.Global.run (M6SetupWords.setup F sid) (ideal D sid (LA := LA) external)
        (sampledSim I D sid external A draw) C Z k z) ≤ draw.simError k := by
  unfold Computational.Global.run sim sampledSim M6SimLowerController.simulator
  rw [AuthenticatedAbsorb.exec_compSim, AuthenticatedAbsorb.exec_compSim]
  exact simulator_shift _ _ (controller I sid k) _ _ _ _ _ (draw.simClose k C)

theorem real_error (C : Finset (Fin 2)) (Z : Computational.Global.Tester
    (M6SetupWords.deployment F sid) (boundary (LA := LA) F D external) C)
    (k : ℕ) (z : List Bool) :
    Game.advantage
      (Computational.Global.run (M6SetupWords.setup F sid) (real I D sid (LA := LA) external)
        A C Z k z)
      (Computational.Global.run (M6SetupWords.setup F sid) (sampledReal I D sid (LA := LA) external draw)
        A C Z k z) ≤ draw.realError k :=
  real_shift _ _ _ _ _ _ _ _ ⟨_,rfl,draw.honestClose k C⟩

abbrev SampledCert :=
  DepQPTCertificate (fun k C => (Quantum.GlobalPort.routeAccess (sampledController I sid draw k)) k C)
    ((M6NetworkIdeal.idealRouted F D sid (LA := LA) external).words.sum (M6SetupWords.words F sid))
    (realRouted F D (LA := LA) external).words
    (lendSum (M6NetworkIdeal.idealRouted F D sid (LA := LA) external).lend
      (M6SetupWords.presentation F sid).lend) (realRouted F D (LA := LA) external).lend

theorem sampled_eligible (A : Computational.Global.Adversary (M6SetupWords.deployment F sid)
    (boundary (LA := LA) F D external) (realNetwork F))
    (ha : (source F D sid (LA := LA) external).Eligible A)
    (hw : M6NetworkWidths.PrimitiveBounds F D)
    (valid : ComputableInPolyTime (fun x : ℕ × List Bool =>
      M6SetupWords.inCode (M6SetupWords.entryEnc (F x.1) sid) x.2)
      (encProd encUnary encBits) encBool)
    (width : ComputableInPolyTime (fun k =>
      GlobalLayout.addressBits (F k) Sid + GlobalLayout.answerBits (F k)) encUnary encUnary)
    (s : SampledCert I D sid (LA := LA) external draw) (size : PPTParam 2 → ℕ)
    (hsize : PolyBounded (fun p => (encPPTParam 2 p).length) size)
    (bounded : ∀ (p : PPTParam 2) (st : ((Quantum.GlobalPort.routeAccess
        (sampledController I sid draw p.secParam)) p.secParam p.corrupted).State),
      ((s.codec p.secParam p.corrupted).enc st).length ≤ size p) :
    (target F D sid (LA := LA) external).Eligible (sampledSim I D sid external A draw) := by
  obtain ⟨⟨a⟩,_⟩ := ha
  obtain ⟨b,hb⟩ := (M6NetworkWidths.replyCap_poly F D hw).exists_polynomial_le
  refine ⟨⟨M6GlobalComp.certificate (M := M6NetworkIdeal.idealNetwork F) A
    (sampledController I sid draw) (realRouted F D external) (M6NetworkIdeal.idealRouted F D sid external)
    a s (M6SetupWords.uniformNormalization F sid valid)
    (M6SetupWords.hasLendCard F sid width) b ?_ size hsize bounded⟩,trivial⟩
  intro k q r
  apply le_trans _ (hb k).2
  rcases q with q|q
  · exact realReplyBound F D sid k (.inl (.inr q)) r
  · exact realReplyBound F D sid k (.inr q) r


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
theorem sampled_emulates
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
    (cert : SampledCert I D sid (LA := LA) external draw) (size : PPTParam 2 → ℕ)
    (hsize : PolyBounded (fun p => (encPPTParam 2 p).length) size)
    (bounded : ∀ (p : PPTParam 2) (st : ((Quantum.GlobalPort.routeAccess
        (sampledController I sid draw p.secParam)) p.secParam p.corrupted).State),
      ((cert.codec p.secParam p.corrupted).enc st).length ≤ size p)
    (tests : ∀ A, (source F D sid (LA := LA) external).Eligible A →
      Tests I D sid (LA := LA) external A coords sidCode port) :
    Computational.Global.EmulatesOn (M6SetupWords.setup F sid)
      (source F D sid (LA := LA) external) (target F D sid (LA := LA) external)
      (sampledReal I D sid (LA := LA) external draw) (ideal D sid (LA := LA) external) := by
  intro A ha
  refine ⟨sampledSim I D sid external A draw, sampled_eligible I D sid (LA := LA) external draw A ha hw valid width cert size hsize bounded,
    fun _ _ ht => ⟨ht.1,trivial⟩, ?_⟩
  intro C Z hZ z hz
  have hA := M6AdversaryLift.liftQPT_of_fields F D sid (LA := LA) external ha count
    messageWidth messageValid valid width
  obtain ⟨a,had,T,hT,hb⟩ := joint_budget F D sid (LA := LA) external A C Z hw hcap control hA hZ z hz
  have mid := close_at_input I D sid (LA := LA) external A coords sidCode format noise law hard rates
    (tests A ha) C Z z T (fun k => T k * T k) T
    ⟨⟨a,had⟩,hz,hT,hT.mul hT,hT,fun k => (hb k).1,fun k => (hb k).2⟩

  apply negligible_of_le ((draw.negligibleReal.add mid).add draw.negligibleSim)
  intro k
  have hr := real_error I D sid (LA := LA) external A draw C Z k (z k)
  rw [Game.advantage_comm] at hr
  have hi := ideal_error I D sid (LA := LA) external A draw C Z k (z k)
  exact (Game.advantage_triangle _ _ _).trans
    (add_le_add ((Game.advantage_triangle _ _ _).trans (add_le_add hr le_rfl)) hi)

end EchoOT.BatchOT.Global.M6Profile
