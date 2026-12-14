import EchoOT.BatchOT.Global.M6DeckUnpack

/-! # Native passive tables recovered from the packed header -/
noncomputable section
namespace EchoOT.BatchOT.Global.M6Fixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq EchoOT.BatchOT.FS EchoOT.BatchOTq.Receiver.Rows EchoOT.BatchOT.FS.Domains
open AuthenticatedLayout AuthReceiverReplay SessionRouting M6Hash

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
        (unpack (ForeignSeed.table (M6Hash.foreign (code p) (C p)) pair.2))
        ch κ (honestPlan D p ds) scratch := by
  intro pair ds
  refine unpack_clean H (sid p) encS keyS (M6Hash.lookup code C sid p ds)
    (honestFixedTables (M6Hash.target (C p)) c pair.1)
    (ForeignSeed.table (M6Hash.foreign (code p) (C p)) pair.2)
    ch κ (honestPlan D p ds) scratch ?_ ?_
  · unfold ds
    rw [lookup_mixed]
    exact mixed_target (code p) (C p) (sid p) t
  · unfold ds
    rw [lookup_mixed]
    exact fun j hj x => mixed_foreign (code p) (C p) (sid p) t (j,x) hj

end EchoOT.BatchOT.Global.M6Fixed
