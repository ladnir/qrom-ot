import QromOT.Efficiency.Sampling.HonestRun
import QromOT.Efficiency.Reduction.HonestRun

/-! # Honest-test mixture with an input independent of the challenge -/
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

theorem honest_mixture {D : DoubleCircuit enc code C sid} (budget : GateBudget D)
    (p : X) [Nonempty (F p).Table] [Nonempty (F p).Seed] [Nonempty (F p).OutSeed]
    [Nonempty (F p).RowPub] [Nonempty {Δ : (F p).L // (F p).π Δ = 1}]
    [Nonempty (F p).Salt] [Nonempty (F p).Offset] [Nonempty (F p).OutSalt]
    (H : RowHiding (F p)) (encS : ProbComp (F p).EncCoins) (keyS : ProbComp (F p).KeyCoins) (Q : ℕ)
    (A : AuthenticatedReceiver.RealAdv (F p) (sid p) AQ AR LA)
    (Z : ScopedCaller (F p) (sid p) ∅ AQ AR LA)
    (κ : ℕ) (z : List Bool) (ch : Lattice.Challenge (F p))
    {reads writes : ℕ} (calls : AuthenticatedOT.Queries (sid p) ∅ A Z κ z reads writes)
    {a w b k : ℕ} (ha : ∀ d, domainAddressWidth (code p) (C p) d ≤ a)
    (hw : ∀ d, domainWidth (code p) (C p) d ≤ w) (hb : ∀ i, (C p i).replyWidth ≤ b)
    (hk : ∀ j, mixedDegree (honestDegrees (F p) (fun _ => Q) κ) Q j ≤ k)
    {scratch : ℕ}
    (hs : budget.work.eval (spaceInput (F p) (S p) (enc p).length a w b k (writes + 2)) ≤ scratch) :
    let c := honestDegrees (F p) (fun _ => Q) κ
    readOnlyTest (CertifiedHonest.fullySeededKeyTest (sid p) encS keyS H (CertifiedHash.target (C p))
      (CertifiedHash.foreign (code p) (C p)) A Z (fun _ => Q)) κ z ch =
    (uniformOfFintype (HonestTape (code p) (C p) c Q)).bind fun t =>
      (deckHonest D p H encS keyS κ scratch
        (mixedBank (code p) (C p) (mixedSeedTape (code p) (C p) c Q t), ch)).run
        (joint A ∅ Z κ z) ((joint A ∅ Z).init κ z) := by
  intro c
  rw [honest_readOnly_tape]
  refine congrArg _ (funext fun t => ?_)
  rw [honestTape_direct_run]
  simp only [Function.update_self]
  symm
  exact deckHonest_run budget p H encS keyS (mixedSeedTape (code p) (C p) c Q t)
    A Z κ z ch calls ha hw hb hk hs

end QromOT.BatchOT.Global.CertifiedFixed
