import QromOT.Efficiency.Sampling.Sender

/-! # The exact independent-tape mixture of the sender reduction -/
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

def senderHeader (p : X) (B Q : ℕ) (t : SenderTape (code p) (C p) B Q)
    (ch : Lattice.Challenge (F p)) : Header (F p) :=
  (nativeBank (code p) (C p) (bankSeedTape (code p) (C p) (senderDegrees B Q) t), ch)

def spaceInput (P : Params) (Sid : Type) [Session Sid] (pub a w b k writes : ℕ) :=
  inputCap pub (bankBound a w b k) (Fintype.card P.Row) (frameWidth P Sid) writes

theorem sender_mixture {D : DoubleCircuit enc code C sid} (budget : GateBudget D)
    (p : X) [Nonempty (F p).Table] [Nonempty (F p).Seed] [Nonempty (F p).OutSeed]
    [Nonempty (F p).RowPub]
    (keyS : ProbComp (F p).KeyCoins) (B Q : ℕ)
    (A : AuthenticatedReceiver.RealAdv (F p) (sid p) AQ AR LA)
    (Z : ScopedCaller (F p) (sid p) {0} AQ AR LA)
    (κ : ℕ) (z : List Bool) (ch : Lattice.Challenge (F p)) (ghost : FS.State (F p))
    {reads writes : ℕ} (calls : AuthenticatedOT.Queries (sid p) {0} A Z κ z reads writes)
    {a w b k : ℕ} (ha : ∀ d, domainAddressWidth (code p) (C p) d ≤ a)
    (hw : ∀ d, domainWidth (code p) (C p) d ≤ w) (hb : ∀ i, (C p i).replyWidth ≤ b)
    (hk : ∀ j, senderDegrees B Q j ≤ k)
    {scratch : ℕ}
    (hs : budget.work.eval (spaceInput (F p) (S p) (enc p).length a w b k writes) ≤ scratch) :
    readOnlyTest (CertifiedSender.seededTest (sid p) keyS (CertifiedHash.target (C p))
      (CertifiedHash.foreign (code p) (C p)) B Q A Z) κ z ch =
    (uniformOfFintype (SenderTape (code p) (C p) B Q)).bind fun t =>
      (deckSender D p keyS κ scratch (senderHeader (code := code) (C := C) p B Q t ch)).run
        (joint A {0} Z κ z) ((joint A {0} Z).init κ z) := by
  rw [sender_readOnly_tape]
  refine congrArg _ (funext fun t => ?_)
  rw [senderTape_direct_run _ _ _ _ _ _ _ _ _ _ _ _ ghost, senderHeader, deckSender_seed]
  symm
  refine senderClean_run _ _ _ _ _ _ _ _ _ writes ?_ calls.entries _
  intro st hst
  have h := (senderPlan_bound budget p (bankSeedTape (code p) (C p) (senderDegrees B Q) t)
    ch (nativeBank_encoding_budget _ _ _ ha hw hb hk) st hst).1
  exact ⟨h.1.trans hs,h.2⟩

end QromOT.BatchOT.Global.CertifiedFixed
