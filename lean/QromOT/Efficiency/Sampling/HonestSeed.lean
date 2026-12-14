import QromOT.Efficiency.Sampling.Unpack

/-! # Native passive tables recovered from the packed header -/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOTq.Receiver.Rows QromOT.BatchOT.FS.Domains
open AuthenticatedLayout AuthReceiverReplay SessionRouting CertifiedHash

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

variable {X : Type} {F : X → Params} {S : X → Type} [∀ p, Session (S p)] [∀ p, DecidableEq (S p)]
  {b : X → ℕ} {code : ∀ p, S p ↪ BitString (b p)} {C : ∀ p, Codecs (F p)} {sid : ∀ p, S p}
  {enc : X ↪ List Bool} (D : DoubleCircuit enc code C sid)

variable (p : X) [Nonempty (F p).Table] [Nonempty (F p).Seed] [Nonempty (F p).OutSeed]
    [Nonempty {Δ : (F p).L // (F p).π Δ = 1}] [Nonempty (F p).Salt] [Nonempty (F p).Offset]
    [Nonempty (F p).OutSalt] {c : Dom4 → ℕ} {Q : ℕ}

theorem deckHonest_seed (t : MixedCoefficients (code p) (C p) c Q)
    (H : RowHiding (F p)) (encS : ProbComp (F p).EncCoins) (keyS : ProbComp (F p).KeyCoins)
    (κ scratch : ℕ) (ch : CorruptSender.Lattice.Challenge (F p)) :
    let pair := mixedSeedEquiv (code p) (C p) c Q t
    let ds := mixedBank (code p) (C p) t
    deckHonest D p H encS keyS κ scratch (ds,ch) =
      honestClean H (sid p) encS keyS (honestFixedTables (target (C p)) c pair.1)
        (unpack (ForeignSeed.table (CertifiedHash.foreign (code p) (C p)) pair.2))
        ch κ (honestPlan D p ds) scratch := by
  intro pair ds
  refine unpack_clean H (sid p) encS keyS (CertifiedHash.lookup code C sid p ds)
    (honestFixedTables (CertifiedHash.target (C p)) c pair.1)
    (ForeignSeed.table (CertifiedHash.foreign (code p) (C p)) pair.2)
    ch κ (honestPlan D p ds) scratch ?_ ?_
  · unfold ds
    rw [lookup_mixed]
    exact mixed_target (code p) (C p) (sid p) t
  · unfold ds
    rw [lookup_mixed]
    exact fun j hj x => mixed_foreign (code p) (C p) (sid p) t (j,x) hj

end QromOT.BatchOT.Global.CertifiedFixed
