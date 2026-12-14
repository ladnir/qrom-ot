import QromOT.Efficiency.Reduction.DirectRun
import QromOT.Efficiency.Oracle.Gate.Budget
import QromOT.Global.Authenticated.Simulator

/-! # Exact sender test with a uniformly compiled global gate and bounded scratch -/
noncomputable section

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CorruptSender QromOT.BatchOT.FS QromOT.BatchOT.FS.KeyMemory
open QromOT.BatchOT.FS.Seeded QromOT.BatchOT.FS.Domains
open AuthenticatedLayout AuthReceiverReplay CertifiedHash AuthenticatedAbsorb
open AuthReceiverReplayCaller (LocalL LocalR LegacyL LegacyR ScopedCaller environment)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {X : Type} {F : X → Params} {S : X → Type}
  [∀ p, Session (S p)] [∀ p, DecidableEq (S p)]
  {enc : X ↪ List Bool} {s : X → ℕ} {code : ∀ p, S p ↪ BitString (s p)}
  {C : ∀ p, Codecs (F p)} {sid : ∀ p, S p}
  {AQ AR : Type} {LA : ℕ → AQ → Type}

def bankBound (a w b k : ℕ) := 22 * (2 * (4*a + 2*w + 2*b + 6 + k * (2*w + 1)) + 1)

/-- Allocate the scratch before seeing any challenge, advice, private randomness,
or requests. The degree parameters determine the bounded-independence bank.
Submitted entries alone bound the dynamic portion of the input. -/
theorem senderTape_clean_run {D : DoubleCircuit enc code C sid} (budget : GateBudget D)
    (p : X) [Nonempty (F p).Table] [Nonempty (F p).Seed] [Nonempty (F p).OutSeed]
    [Nonempty (F p).RowPub]
    (keyS : ProbComp (F p).KeyCoins) (B Q : ℕ) (t : SenderTape (code p) (C p) B Q)
    (A : AuthenticatedReceiver.RealAdv (F p) (sid p) AQ AR LA)
    (Z : ScopedCaller (F p) (sid p) {0} AQ AR LA)
    (κ : ℕ) (z : List Bool) (ch : Lattice.Challenge (F p)) (ghost : FS.State (F p))
    {reads writes : ℕ} (calls : AuthenticatedOT.Queries (sid p) {0} A Z κ z reads writes)
    {a w b k : ℕ} (ha : ∀ d, domainAddressWidth (code p) (C p) d ≤ a)
    (hw : ∀ d, domainWidth (code p) (C p) d ≤ w) (hb : ∀ i, (C p i).replyWidth ≤ b)
    (hk : ∀ j, senderDegrees B Q j ≤ k) :
    let seeds := bankSeedTape (code p) (C p) (senderDegrees B Q) t
    let cap := inputCap (enc p).length (bankBound a w b k)
      (Fintype.card (F p).Row) (frameWidth (F p) (S p)) writes
    readOnlyTest (senderTapeTest (code p) (C p) (sid p) keyS B Q t A Z) κ z ch =
      (senderClean (code p) (C p) (sid p) keyS seeds ch κ
        (senderPlan D p seeds ch) (budget.work.eval cap)).run
          (joint A {0} Z κ z) ((joint A {0} Z).init κ z) := by
  dsimp only
  rw [senderTape_direct_run _ _ _ _ _ _ _ _ _ _ _ _ ghost]
  symm
  refine senderClean_run _ _ _ _ _ _ _ _ _ writes ?_ calls.entries _
  intro st hst
  exact (senderPlan_bound budget p _ ch (nativeBank_encoding_budget _ _ _ ha hw hb hk)
    st hst).1

end QromOT.BatchOT.Global.CertifiedFixed
