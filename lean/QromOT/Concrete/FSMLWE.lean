import QromOT.Security.FiatShamir.Key.Tests

/-! # Reducing the four-round key experiment to one module-LWE instance -/
noncomputable section
namespace QromOT.BatchOT.FS
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Final.Batch169
variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    [Nonempty P.RowPub] {Q R : Type} {L : ℕ → Q → Type}

section
local instance : Nonempty reference.Seed := inferInstanceAs (Nonempty Instance.batch169.Seed)
local instance : Nonempty reference.OutSeed := inferInstanceAs (Nonempty Instance.batch169.OutSeed)
local instance : Nonempty reference.Salt := inferInstanceAs (Nonempty Instance.batch169.Salt)
local instance : Nonempty reference.Offset := inferInstanceAs (Nonempty Instance.batch169.Offset)
local instance : Nonempty reference.OutSalt := inferInstanceAs (Nonempty Instance.batch169.OutSalt)
local instance : Nonempty reference.RowPub := inferInstanceAs (Nonempty Instance.batch169.RowPub)
local instance : Nonempty {Δ : reference.L // reference.π Δ = 1} := inferInstanceAs (Nonempty {Δ : Instance.batch169.L // Instance.batch169.π Δ = 1})

theorem referencePassiveMLWE (A : SenderSim.RealAdv reference Q R L) (Z : Env reference Q R L)
    (κ : ℕ) (z : List Bool) (Qm Qb : ℕ) (hm : passiveCount A Z true κ z Qm) (hb : passiveCount A Z false κ z Qb) :
    (passiveGap (P := reference) encS169 keyS169 refSimConfig referenceHiding A Z κ z : ℝ) ≤
      BatchOTq.Passive.εP reference referenceSound referenceHiding Qm Qb +
        (Final.MLWEGame.adv (Final.switchDist (passiveTest (P := reference) encS169 keyS169 referenceHiding A Z)) κ z / Final.pivotSucc : NNReal) := by
  have h := referencePassiveCase A Z κ z Qm Qb hm hb
  exact h.trans_eq (congrArg (fun x : NNReal => BatchOTq.Passive.εP reference referenceSound referenceHiding Qm Qb + (x : ℝ))
    (Final.keyGame_adv_eq_div keyS169 keyS169_eval _ κ z))

theorem referenceSenderMLWE (A : SenderSim.RealAdv reference Q R L) (Z : Env reference Q R L)
    (pA pZ : Polynomial ℕ) (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) :
    (senderGap (P := reference) encS169 keyS169 refSimConfig A Z κ z : ℝ) ≤
      (Final.MLWEGame.adv (Final.switchDist (senderTest (P := reference) encS169 keyS169 A Z)) κ z / Final.pivotSucc : NNReal) +
      fsLoss ((countPoly pA pZ).eval κ) (1/2^41) := by
  have h := senderGap_le _ _ _ referenceSenderCase A Z pA pZ hA hZ κ z
  exact h.trans_eq (congrArg (fun x : NNReal => (x : ℝ) + fsLoss ((countPoly pA pZ).eval κ) (1/2^41))
    (Final.keyGame_adv_eq_div keyS169 keyS169_eval _ κ z))
end

section
local instance : Nonempty compact.Seed := inferInstanceAs (Nonempty Soft169.profile.Seed)
local instance : Nonempty compact.OutSeed := inferInstanceAs (Nonempty Soft169.profile.OutSeed)
local instance : Nonempty compact.Salt := inferInstanceAs (Nonempty Soft169.profile.Salt)
local instance : Nonempty compact.Offset := inferInstanceAs (Nonempty Soft169.profile.Offset)
local instance : Nonempty compact.OutSalt := inferInstanceAs (Nonempty Soft169.profile.OutSalt)
local instance : Nonempty compact.RowPub := inferInstanceAs (Nonempty Soft169.profile.RowPub)
local instance : Nonempty {Δ : compact.L // compact.π Δ = 1} := inferInstanceAs (Nonempty {Δ : Soft169.profile.L // Soft169.profile.π Δ = 1})

theorem compactPassiveMLWE (A : SenderSim.RealAdv compact Q R L) (Z : Env compact Q R L)
    (κ : ℕ) (z : List Bool) (Qm Qb : ℕ) (hm : passiveCount A Z true κ z Qm) (hb : passiveCount A Z false κ z Qb) :
    (passiveGap (P := compact) Soft169.encS Soft169.keyS compactSimConfig compactHiding A Z κ z : ℝ) ≤
      BatchOTq.Passive.εP compact compactSound compactHiding Qm Qb +
        (Soft169.Game.MLWEGame.adv (Soft169.Game.switchDist (passiveTest (P := compact) Soft169.encS Soft169.keyS compactHiding A Z)) κ z / Soft169.Game.pivotSucc : NNReal) := by
  have h := compactPassiveCase A Z κ z Qm Qb hm hb
  exact h.trans_eq (congrArg (fun x : NNReal => BatchOTq.Passive.εP compact compactSound compactHiding Qm Qb + (x : ℝ))
    (Soft169.Game.keyGame_adv_eq_div Soft169.keyS (ProbComp.eval_uniform Soft169.KeyCoins) _ κ z))

theorem compactSenderMLWE (A : SenderSim.RealAdv compact Q R L) (Z : Env compact Q R L)
    (pA pZ : Polynomial ℕ) (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) :
    (senderGap (P := compact) Soft169.encS Soft169.keyS compactSimConfig A Z κ z : ℝ) ≤
      (Soft169.Game.MLWEGame.adv (Soft169.Game.switchDist (senderTest (P := compact) Soft169.encS Soft169.keyS A Z)) κ z / Soft169.Game.pivotSucc : NNReal) +
      fsLoss ((countPoly pA pZ).eval κ) (1/2^41) := by
  have h := senderGap_le _ _ _ compactSenderCase A Z pA pZ hA hZ κ z
  exact h.trans_eq (congrArg (fun x : NNReal => (x : ℝ) + fsLoss ((countPoly pA pZ).eval κ) (1/2^41))
    (Soft169.Game.keyGame_adv_eq_div Soft169.keyS (ProbComp.eval_uniform Soft169.KeyCoins) _ κ z))
end

end QromOT.BatchOT.FS
