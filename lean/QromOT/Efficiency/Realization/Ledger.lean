import QromOT.Efficiency.Realization.Default
import QromOT.Efficiency.Execution.InputLedger

/-! A pre-hardness bound for the deployed machines, with both tests compiled from fields. -/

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

abbrev simulator (A : Computational.Global.Adversary (CertifiedSetupWords.deployment F sid)
    (boundary (LA := LA) F D external) (realNetwork F)) :=
  attached I D sid (defaults I D sid r) (draws I D sid r d a) external A

theorem ledger
    {n m w : ℕ → ℕ} (format : CertifiedSender.MatrixReplyFormat F n m w port)
    (noise : ∀ k, PMF (ZMod (2 ^ w k)))
    (law : ∀ k, (CertifiedSender.realRow (I.key k)).map (format.codec k) =
      LWE.publicMatrixLaw (n k) (m k) (noise k))
    (rates : Rates I)
    (A : Computational.Global.Adversary (CertifiedSetupWords.deployment F sid)
      (boundary (LA := LA) F D external) (realNetwork F))
    (C : Finset (Fin 2)) (Z : Computational.Global.Tester
      (CertifiedSetupWords.deployment F sid) (boundary (LA := LA) F D external) C)
    (z : ℕ → List Bool) (Q W N : ℕ → ℕ)
    (caller : Caller D sid (LA := LA) external A C Z z Q W N) :
    ∃ loss, MatrixCharge C F n m w noise loss ∧
      ∀ k, Game.advantage
        (Computational.Global.run (CertifiedSetupWords.setup F sid)
          (explicitReal D sid (LA := LA) external (realData I D sid r d)) A C Z k (z k))
        (Computational.Global.run (CertifiedSetupWords.setup F sid)
          (ideal D sid (LA := LA) external) (simulator I D sid external r d a A) C Z k (z k)) ≤
      (realTapes I D sid r d a).εS k + (realTapes I D sid r d a).εR k +
        (loss k + rates.slack (Q + W) k) + (draws I D sid r d a).simError k := by
  obtain ⟨circuit⟩ := exists_doubleQuery (enc := encUnary) (fun _ => sidCode) coords (fun _ => sid)
    r.publicWords.addr r.publicWords.ans r.publicWords.route r.publicWords.encode
  exact input_ledger I D sid (LA := LA) external A (defaults I D sid r) (draws I D sid r d a)
    (realData I D sid r d) coords sidCode format noise law rates (realTapes I D sid r d a)
    (tests_of_fields I D sid (LA := LA) external A circuit r (CertifiedStrictInitFamily.netBounds r.sizes))
    C Z z Q W N caller

end QromOT.BatchOT.Global.CertifiedStrictDefault

namespace QromOT.BatchOT.Global.CertifiedProfile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedSender

theorem MatrixCharge.negligible {C : Finset (Fin 2)} {F : ℕ → Params}
    {n m w : ℕ → ℕ} {port : KeyReplyPort F} (format : MatrixReplyFormat F n m w port)
    {noise : ∀ k, PMF (ZMod (2 ^ w k))} (hard : QuantumAdviceDecisionLWE n m w noise)
    {loss : ℕ → NNReal} (charge : MatrixCharge C F n m w noise loss) : Negligible loss := by
  cases charge with
  | zero _ => exact negligible_zero
  | test a T aux ε ht ha he =>
    have rows : PolynomiallyBounded (fun k => Fintype.card (F k).Row) := by
      have e (k : ℕ) : Fintype.card (F k).Row = format.rows k := by
        simpa using Fintype.card_congr (format.rowIndex k)
      simpa only [e] using format.rowsBound
    exact ((((hard a T ht aux ha).polynomiallyBounded_mul rows).add he).add he)

end QromOT.BatchOT.Global.CertifiedProfile
