import QromOT.Security.FiatShamir.Passive.Bounded

/-! # A bounded MLWE distinguisher for the passive four-round execution -/
noncomputable section
namespace QromOT.BatchOT.FS.PassiveReads
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open OracleComp (IsQueryBounded)
variable {P : Params} [Nonempty P.Seed] [Nonempty P.Table] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] [Nonempty P.RowPub]
  {Q R : Type} {L : ℕ → Q → Type}

def interactive (A : SenderSim.RealAdv P Q R L) : BatchOTq.RealAdv P Q R L where
  Reg κ := A.Reg κ ⊕ _
  machine κ C := (A κ C).comp withCompressed

abbrev red (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : Receiver.Rows.RowHiding P)
    (A : SenderSim.RealAdv P Q R L) := Compact.Dispatch.redC keyS (interactive A) (fun _ => Compact.Dispatch.redSel P encS keyS H)

abbrev test (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : Receiver.Rows.RowHiding P)
    (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) := Z.linkWith (red encS keyS H A) ∅

theorem test_adv (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : Receiver.Rows.RowHiding P)
    (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) (κ : ℕ) (z : List Bool) :
    (Sender.KeyGame P keyS).adv (test encS keyS H A Z) κ z =
      (Sender.KeyGame P keyS).adv (passiveTest encS keyS H A Z) κ z := by
  apply Compact.reduction_adv_eq
  all_goals
    intro W Ref α _ _ _ Y σ
    let party := partySpec 2 (BatchInput P) (OTOutput P.Output)
    let A' := (A κ ∅).liftRight (LP P) party
    let B := (withCompressed (P := P)).liftRight (LP P) party
    let D := (PassiveExchange.adapter (P := P)).liftRight (LP P) party
    let S := Compact.Dispatch.redSel P encS keyS H ∅
    change (((((A κ ∅).comp withCompressed).liftRight _ _).comp S).comp _).run Y σ =
      (((((A κ ∅).comp PassiveExchange.adapter).liftRight _ _).comp S).comp _).run Y σ
    rw [QMachine.liftRight_comp _ _ (A κ ∅) withCompressed,QMachine.liftRight_comp _ _ (A κ ∅) PassiveExchange.adapter]
    refine (QMachine.run_comp_assoc (A'.comp B) S _ Y σ).trans ?_
    refine (QMachine.run_comp_assoc A' B _ Y σ).trans ?_
    refine (Compact.RunEq.comp (world _) A' Y σ).trans ?_
    exact (QMachine.run_comp_assoc A' D _ Y σ).symm.trans (QMachine.run_comp_assoc (A'.comp D) S _ Y σ).symm

def redPoly (P : Params) (ck ce : ℕ) (pA : Polynomial ℕ) :=
  let t := Compact.Dispatch.redConst P ck ce
  (pA * 105 + 104 + 1) * Polynomial.C (t+1) + Polynomial.C t

def testPoly (P : Params) (ck ce : ℕ) (pA pZ : Polynomial ℕ) :=
  let r := redPoly P ck ce pA
  r + pZ * (r + 1)

theorem test_bound {encS : ProbComp P.EncCoins} {keyS : ProbComp P.KeyCoins} {ce ck : ℕ}
    (he : IsQueryBounded encS ce) (hk : IsQueryBounded keyS ck) (H : Receiver.Rows.RowHiding P)
    (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) {pA pZ : Polynomial ℕ}
    (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ) :
    (test encS keyS H A Z).PolyBounded (testPoly P ck ce pA pZ) := by
  apply QEnvironmentOn.linkWith_polyBounded hZ
  intro κ
  simp only [redPoly,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one]
  have hai : ((interactive A) κ ∅).IsBounded ((pA.eval κ)*105+104) := (hA κ ∅).comp (compressedBound (P := P))
  exact (QMachine.isBounded_liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
    hai).comp (Compact.Dispatch.redSel_budget P H hk he ∅)

open QromOT.BatchOTq.Final.Batch169
section
local instance : Nonempty reference.Seed := inferInstanceAs (Nonempty Instance.batch169.Seed)
local instance : Nonempty reference.OutSeed := inferInstanceAs (Nonempty Instance.batch169.OutSeed)
local instance : Nonempty reference.Salt := inferInstanceAs (Nonempty Instance.batch169.Salt)
local instance : Nonempty reference.Offset := inferInstanceAs (Nonempty Instance.batch169.Offset)
local instance : Nonempty reference.OutSalt := inferInstanceAs (Nonempty Instance.batch169.OutSalt)
local instance : Nonempty reference.RowPub := inferInstanceAs (Nonempty Instance.batch169.RowPub)
local instance : Nonempty {Δ : reference.L // reference.π Δ = 1} := inferInstanceAs (Nonempty {Δ : Instance.batch169.L // Instance.batch169.π Δ = 1})

theorem referencePassive (A : SenderSim.RealAdv reference Q R L) (Z : Env reference Q R L)
    (pA pZ : Polynomial ℕ) (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool)
    (Qm Qb : ℕ) (hm : passiveCount A Z true κ z Qm) (hb : passiveCount A Z false κ z Qb) :
    (Final.switchDist (test (P := reference) encS169 keyS169 referenceHiding A Z)).PolyBounded (testPoly reference 1 1 pA pZ) ∧
    (qAdvantage (protocol reference encS169 keyS169) (Compact.idealProtocol reference) A
      (SimWorld.attach A (sim encS169 keyS169 refSimConfig referenceHiding)) ∅ Z κ z : ℝ) ≤
      BatchOTq.Passive.εP reference referenceSound referenceHiding Qm Qb + (Final.MLWEGame.adv (Final.switchDist (test (P := reference) encS169 keyS169 referenceHiding A Z)) κ z / Final.pivotSucc : NNReal) := by
  constructor
  · intro j aux
    exact Final.isQueryBounded_liftReply _ (test_bound (P := reference) encS169_isQueryBounded keyS169_isQueryBounded referenceHiding A Z hA hZ j aux)
  erw [gap_eq (P := reference) encS169 keyS169 refSimConfig referenceHiding A Z κ z]
  have h := referencePassiveCase A Z κ z Qm Qb hm hb
  dsimp only at h
  erw [← test_adv (P := reference) encS169 keyS169 referenceHiding A Z κ z] at h
  exact h.trans_eq (congrArg (fun x : NNReal => BatchOTq.Passive.εP reference referenceSound referenceHiding Qm Qb + (x : ℝ))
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

theorem compactPassive (A : SenderSim.RealAdv compact Q R L) (Z : Env compact Q R L)
    (pA pZ : Polynomial ℕ) (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool)
    (Qm Qb : ℕ) (hm : passiveCount A Z true κ z Qm) (hb : passiveCount A Z false κ z Qb) :
    (Soft169.Game.switchDist (test (P := compact) Soft169.encS Soft169.keyS compactHiding A Z)).PolyBounded (testPoly compact 1 1 pA pZ) ∧
    (qAdvantage (protocol compact Soft169.encS Soft169.keyS) (Compact.idealProtocol compact) A
      (SimWorld.attach A (sim Soft169.encS Soft169.keyS compactSimConfig compactHiding)) ∅ Z κ z : ℝ) ≤
      BatchOTq.Passive.εP compact compactSound compactHiding Qm Qb + (Soft169.Game.MLWEGame.adv (Soft169.Game.switchDist (test (P := compact) Soft169.encS Soft169.keyS compactHiding A Z)) κ z / Soft169.Game.pivotSucc : NNReal) := by
  constructor
  · intro j aux
    exact Final.isQueryBounded_liftReply _ (test_bound (P := compact) (uniform_isQueryBounded Soft169.EncCoins) (uniform_isQueryBounded Soft169.KeyCoins) compactHiding A Z hA hZ j aux)
  erw [gap_eq (P := compact) Soft169.encS Soft169.keyS compactSimConfig compactHiding A Z κ z]
  have h := compactPassiveCase A Z κ z Qm Qb hm hb
  dsimp only at h
  erw [← test_adv (P := compact) Soft169.encS Soft169.keyS compactHiding A Z κ z] at h
  exact h.trans_eq (congrArg (fun x : NNReal => BatchOTq.Passive.εP compact compactSound compactHiding Qm Qb + (x : ℝ))
    (Soft169.Game.keyGame_adv_eq_div Soft169.keyS (ProbComp.eval_uniform Soft169.KeyCoins) _ κ z))
end

end QromOT.BatchOT.FS.PassiveReads
