import QromOT.Efficiency.Sampling.Tables

/-! # A sender test driven by raw descriptors and a single key vector -/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CorruptSender QromOT.BatchOT.FS QromOT.BatchOT.FS.KeyMemory
open QromOT.BatchOT.FS.Seeded QromOT.BatchOT.FS.Domains
open AuthenticatedLayout AuthReceiverReplay CertifiedHash AuthenticatedAbsorb
open AuthReceiverReplayCaller (LocalL LocalR LegacyL LegacyR ScopedCaller environment)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 430000

variable {X : Type} {F : X → Params} {S : X → Type}
  [∀ p, Session (S p)] [∀ p, DecidableEq (S p)]
  {enc : X ↪ List Bool} {s : X → ℕ} {code : ∀ p, S p ↪ BitString (s p)}
  {C : ∀ p, Codecs (F p)} {sid : ∀ p, S p}
  {AQ AR : Type} {LA : ℕ → AQ → Type}

variable (D : DoubleCircuit enc code C sid)

def deckPlan (p : X) (h : Header (F p)) : SenderPlan (F p) (S p) := fun st =>
  let base := nativeReply code C sid (p,h.1)
  CertifiedGate.compile D (((p,h.1), CertifiedReplay.frame (targetPatch (sid p) base h.2 st.1.1)),
    CertifiedReplay.frame st.2)

def deckSender (p : X) [Nonempty (F p).Seed] [Nonempty (F p).OutSeed]
    (keyS : ProbComp (F p).KeyCoins) (κ b : ℕ) (h : Header (F p)) :=
  senderWith (sid p) keyS κ (deckTables (code := code) (C := C) (sid := sid) p h) (deckPlan D p h) b

theorem deckPlan_seed (p : X) {k : Bool → ℕ} (seeds : DomainSeed (code p) (C p) k)
    (ch : Lattice.Challenge (F p)) :
    deckPlan D p (nativeBank (code p) (C p) seeds,ch) = senderPlan D p seeds ch := by
  have h : nativeReply code C sid (p,nativeBank (code p) (C p) seeds) =
      seedBase (code p) (C p) (sid p) seeds := funext (nativeReply_eq code C sid p seeds)
  unfold deckPlan senderPlan patchedInput
  dsimp only
  rw [h]

theorem deckSender_seed (p : X) [Nonempty (F p).Seed] [Nonempty (F p).OutSeed]
    (keyS : ProbComp (F p).KeyCoins) (κ b : ℕ)
    {k : Bool → ℕ} (seeds : DomainSeed (code p) (C p) k) (ch : Lattice.Challenge (F p)) :
    deckSender D p keyS κ b (nativeBank (code p) (C p) seeds,ch) =
      senderClean (code p) (C p) (sid p) keyS seeds ch κ (senderPlan D p seeds ch) b := by
  unfold deckSender senderClean
  rw [deckTables_seed,deckPlan_seed]

end QromOT.BatchOT.Global.CertifiedFixed
