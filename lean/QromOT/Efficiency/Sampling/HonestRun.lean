import QromOT.Efficiency.Sampling.HonestSeed
import QromOT.Efficiency.Sampling.Mixture

/-! # Exact passive reduction on a fixed coefficient tape -/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CorruptSender QromOT.BatchOT.FS QromOT.BatchOT.FS.KeyMemory
open QromOT.BatchOT.FS.Seeded QromOT.BatchOT.FS.Domains
open AuthenticatedLayout AuthReceiverReplay CertifiedHash AuthenticatedAbsorb
open AuthReceiverReplayCaller (LocalL LocalR LegacyL LegacyR ScopedCaller environment)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {X : Type} {F : X → Params} {S : X → Type}
  [∀ p, Session (S p)] [∀ p, DecidableEq (S p)]
  {enc : X ↪ List Bool} {s : X → ℕ} {code : ∀ p, S p ↪ BitString (s p)}
  {C : ∀ p, Codecs (F p)} {sid : ∀ p, S p}
  {AQ AR : Type} {LA : ℕ → AQ → Type}

open Cslib.Probability.PMF (uniformOfFintype)

open QromOT.BatchOTq.Receiver.Rows

theorem deckHonest_run {D : DoubleCircuit enc code C sid} (budget : GateBudget D)
    (p : X) [Nonempty (F p).Table] [Nonempty (F p).Seed] [Nonempty (F p).OutSeed]
    [Nonempty (F p).RowPub] [Nonempty {Δ : (F p).L // (F p).π Δ = 1}]
    [Nonempty (F p).Salt] [Nonempty (F p).Offset] [Nonempty (F p).OutSalt]
    (H : RowHiding (F p)) (encS : ProbComp (F p).EncCoins) (keyS : ProbComp (F p).KeyCoins)
    {c : Dom4 → ℕ} {Q : ℕ} (t : MixedCoefficients (code p) (C p) c Q)
    (A : AuthenticatedReceiver.RealAdv (F p) (sid p) AQ AR LA)
    (Z : ScopedCaller (F p) (sid p) ∅ AQ AR LA)
    (κ : ℕ) (z : List Bool) (ch : Lattice.Challenge (F p))
    {reads writes : ℕ} (calls : AuthenticatedOT.Queries (sid p) ∅ A Z κ z reads writes)
    {a w b k : ℕ} (ha : ∀ d, domainAddressWidth (code p) (C p) d ≤ a)
    (hw : ∀ d, domainWidth (code p) (C p) d ≤ w) (hb : ∀ i, (C p i).replyWidth ≤ b)
    (hk : ∀ j, mixedDegree c Q j ≤ k)
    {scratch : ℕ}
    (hs : budget.work.eval (spaceInput (F p) (S p) (enc p).length a w b k (writes + 2)) ≤ scratch) :
    let pair := mixedSeedEquiv (code p) (C p) c Q t
    let base := honestFixedTables (CertifiedHash.target (C p)) c pair.1
    let other := unpack (ForeignSeed.table (CertifiedHash.foreign (code p) (C p)) pair.2)
    let ds := mixedBank (code p) (C p) t
    (deckHonest D p H encS keyS κ scratch (ds,ch)).run
      (joint A ∅ Z κ z) ((joint A ∅ Z).init κ z) =
    (honestDirectMachine H (sid p) encS keyS base other ch κ).run
      (joint A ∅ Z κ z) ((joint A ∅ Z).init κ z) := by
  intro pair base other ds
  unfold ds
  rw [deckHonest_seed]
  refine honestClean_run _ _ _ _ _ _ _ _ _ _ writes ?_ calls.entries _
  intro u v r hr
  have ht : ∀ x, CertifiedHash.lookup code C sid p ds (sid p,x) =
      readTables (fun _ : S p => base) (sid p,x) := by
    unfold ds
    rw [lookup_mixed]
    exact mixed_target (code p) (C p) (sid p) t
  have hf : ∀ j, j ≠ sid p → ∀ x, CertifiedHash.lookup code C sid p ds (j,x) =
      readTables other (j,x) := by
    unfold ds other
    rw [lookup_mixed,read_unpack]
    exact fun j hj x => mixed_foreign (code p) (C p) (sid p) t (j,x) hj
  have h := (honestPlan_bound budget p ds base other ht hf (mixedBank_fits _ _ t ha hw hb hk)
    u v r hr).1
  exact ⟨h.1.trans hs,h.2⟩

end QromOT.BatchOT.Global.CertifiedFixed
