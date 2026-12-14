import QromOT.Efficiency.Execution.SeededOT
import QromOT.Efficiency.Execution.Real
import QromOT.Efficiency.Simulator.Link.LowerAll

/-! # Global OT with elementary private operations

Both private controllers use the elementary read and reset sequences. The
adversary and environment retain their full quantum interfaces. Equality of
the execution laws preserves the loss and the budgets of the seeded tests.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.AuthenticatedOT
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedLayout AuthenticatedAbsorb AuthReceiverReplayCaller
open AuthenticatedReceiver (RealAdv IdealAdv)
variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

theorem elementary_seeded_bound (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (cfg : CorruptSender.SimConfig P)
    (H : Receiver.Rows.RowHiding P) {p : ℝ} (h : OTSecurity.Assumptions encS keyS cfg H p)
    (hout : ∀ d, Nonempty (P.Out d)) :
    ∀ A : RealAdv P sid AQ AR LA,
      ∀ (C : Finset (Fin 2)) (Z : ScopedCaller P sid C AQ AR LA)
        (k : ℕ) (z : List Bool) (Q Qw N : ℕ) (c : ℝ)
        (hsh : FS.Seeded.Hashes P) (foreign : ForeignSeed.Hashes P Sid),
        0 < c → Queries sid C A Z k z Q Qw →
        OracleComp.IsCostBounded (portCost CertifiedSender.localCalls) (joint A C Z k z) N →
        |((Quantum.GlobalPort.exec (nativeSetup P Sid) (CertifiedReal.protocol sid encS keyS)
            A C Z k z) true).toReal -
          ((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol sid)
            (CertifiedSimLowerController.simulator sid encS keyS cfg H A) C Z k z) true).toReal| ≤
          seededBound sid encS keyS H h.sound p c hsh foreign A C Z k z (Q + Qw) N := by
  intro A C Z k z Q Qw N c hsh foreign hc hq hn
  rw [CertifiedReal.exec_eq, CertifiedSimLowerAll.exec_eq]
  exact simulator_seeded_bound sid encS keyS cfg H h hout A C Z k z Q Qw N c hsh foreign hc hq hn

theorem exists_elementary_simulator (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (cfg : CorruptSender.SimConfig P)
    (H : Receiver.Rows.RowHiding P) {p : ℝ} (h : OTSecurity.Assumptions encS keyS cfg H p)
    (hout : ∀ d, Nonempty (P.Out d)) :
    ∀ A : RealAdv P sid AQ AR LA, ∃ S : IdealAdv P sid AQ AR LA,
      ∀ (C : Finset (Fin 2)) (Z : ScopedCaller P sid C AQ AR LA)
        (k : ℕ) (z : List Bool) (Q Qw N : ℕ) (c : ℝ)
        (hsh : FS.Seeded.Hashes P) (foreign : ForeignSeed.Hashes P Sid),
        0 < c → Queries sid C A Z k z Q Qw →
        OracleComp.IsCostBounded (portCost CertifiedSender.localCalls) (joint A C Z k z) N →
        |((Quantum.GlobalPort.exec (nativeSetup P Sid) (CertifiedReal.protocol sid encS keyS)
            A C Z k z) true).toReal -
          ((Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol sid)
            S C Z k z) true).toReal| ≤
          seededBound sid encS keyS H h.sound p c hsh foreign A C Z k z (Q + Qw) N := by
  intro A
  exact ⟨CertifiedSimLowerController.simulator sid encS keyS cfg H A,
    elementary_seeded_bound sid encS keyS cfg H h hout A⟩

end QromOT.BatchOT.Global.AuthenticatedOT
