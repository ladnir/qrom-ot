import QromOT.Security.FiatShamir.Sim.Exact

/-! # Resource-bounded ideal simulator for the four-round corrupt-sender case -/
noncomputable section
namespace QromOT.BatchOT.FS.SenderReads
open QromOT.BatchOTq Cslib Cslib.Quantum CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open OracleComp (IsQueryBounded)
variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]

def simBudget (P : Params) (ck : ℕ) := max (Fintype.card (P.Row × ZMod 2) * ck + 2) (activation P) * 4 + 3

theorem compressed_bound {keyS : ProbComp P.KeyCoins} {ck : ℕ} (hk : IsQueryBounded keyS ck) (cfg : SimConfig P) :
    (withCompressed keyS cfg).IsBounded (simBudget P ck) :=
  (controller_bound keyS hk cfg).comp (Compact.keepRight_bound _ _ _ (KeyMemory.fourBound (P := P)))

variable {Q R : Type} {L : ℕ → Q → Type}

abbrev simAdv (A : SenderSim.RealAdv P Q R L) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) :=
  SimWorld.attach A (fun _ _ => withCompressed keyS cfg)

def simPoly (P : Params) (ck : ℕ) (pA : Polynomial ℕ) :=
  pA * Polynomial.C (simBudget P ck + 1) + Polynomial.C (simBudget P ck)

theorem simAdv_bound (A : SenderSim.RealAdv P Q R L) {pA : Polynomial ℕ} (hA : A.PolyBounded pA)
    {keyS : ProbComp P.KeyCoins} {ck : ℕ} (hk : IsQueryBounded keyS ck) (cfg : SimConfig P) :
    (simAdv A keyS cfg).PolyBounded (simPoly P ck pA) := by
  intro κ C
  simp only [simPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
  exact (hA κ C).comp (compressed_bound hk cfg)

variable [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

theorem gap_eq (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) (κ : ℕ) (z : List Bool) :
    qAdvantage (protocol P encS keyS) (Compact.idealProtocol P) A (simAdv A keyS cfg) {0} Z κ z =
      senderGap encS keyS cfg A Z κ z := by
  unfold senderGap qAdvantage qExec
  rw [compressed_execution A keyS cfg κ {0} (Z κ z) (Z.init κ z)]

open QromOT.BatchOTq.Final.Batch169
section
local instance : Nonempty reference.Seed := inferInstanceAs (Nonempty Instance.batch169.Seed)
local instance : Nonempty reference.OutSeed := inferInstanceAs (Nonempty Instance.batch169.OutSeed)
local instance : Nonempty reference.Salt := inferInstanceAs (Nonempty Instance.batch169.Salt)
local instance : Nonempty reference.Offset := inferInstanceAs (Nonempty Instance.batch169.Offset)
local instance : Nonempty reference.OutSalt := inferInstanceAs (Nonempty Instance.batch169.OutSalt)
local instance : Nonempty reference.RowPub := inferInstanceAs (Nonempty Instance.batch169.RowPub)
local instance : Nonempty {Δ : reference.L // reference.π Δ = 1} := inferInstanceAs (Nonempty {Δ : Instance.batch169.L // Instance.batch169.π Δ = 1})

theorem referenceSender (A : SenderSim.RealAdv reference Q R L) (Z : Env reference Q R L)
    (pA pZ : Polynomial ℕ) (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) :
    (Final.switchDist (KeyMemory.test (P := reference) keyS169 A Z)).PolyBounded (KeyMemory.testPoly reference 1 pA pZ) ∧
    (qAdvantage (protocol reference encS169 keyS169) (Compact.idealProtocol reference) A (simAdv A keyS169 refSimConfig) {0} Z κ z : ℝ) ≤
      (Final.MLWEGame.adv (Final.switchDist (KeyMemory.test (P := reference) keyS169 A Z)) κ z / Final.pivotSucc : NNReal) +
      fsLoss ((countPoly pA pZ).eval κ) (1/2^41) := by
  erw [gap_eq (P := reference) encS169 keyS169 refSimConfig A Z κ z]
  exact KeyMemory.referenceReduction A Z pA pZ hA hZ κ z
end

section
local instance : Nonempty compact.Seed := inferInstanceAs (Nonempty Soft169.profile.Seed)
local instance : Nonempty compact.OutSeed := inferInstanceAs (Nonempty Soft169.profile.OutSeed)
local instance : Nonempty compact.Salt := inferInstanceAs (Nonempty Soft169.profile.Salt)
local instance : Nonempty compact.Offset := inferInstanceAs (Nonempty Soft169.profile.Offset)
local instance : Nonempty compact.OutSalt := inferInstanceAs (Nonempty Soft169.profile.OutSalt)
local instance : Nonempty compact.RowPub := inferInstanceAs (Nonempty Soft169.profile.RowPub)
local instance : Nonempty {Δ : compact.L // compact.π Δ = 1} := inferInstanceAs (Nonempty {Δ : Soft169.profile.L // Soft169.profile.π Δ = 1})

theorem compactSender (A : SenderSim.RealAdv compact Q R L) (Z : Env compact Q R L)
    (pA pZ : Polynomial ℕ) (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) :
    (Soft169.Game.switchDist (KeyMemory.test (P := compact) Soft169.keyS A Z)).PolyBounded (KeyMemory.testPoly compact 1 pA pZ) ∧
    (qAdvantage (protocol compact Soft169.encS Soft169.keyS) (Compact.idealProtocol compact) A (simAdv A Soft169.keyS compactSimConfig) {0} Z κ z : ℝ) ≤
      (Soft169.Game.MLWEGame.adv (Soft169.Game.switchDist (KeyMemory.test (P := compact) Soft169.keyS A Z)) κ z / Soft169.Game.pivotSucc : NNReal) +
      fsLoss ((countPoly pA pZ).eval κ) (1/2^41) := by
  erw [gap_eq (P := compact) Soft169.encS Soft169.keyS compactSimConfig A Z κ z]
  exact KeyMemory.compactReduction A Z pA pZ hA hZ κ z
end

end QromOT.BatchOT.FS.SenderReads
