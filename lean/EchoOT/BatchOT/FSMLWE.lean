import EchoOT.BatchOT.FSBothCase

/-! # Reducing the four-round key experiment to one module-LWE instance -/
noncomputable section
namespace EchoOT.BatchOT.FS
open EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq.Final.Batch169
variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    [Nonempty P.RowPub] {Q R : Type} {L : ℕ → Q → Type}

abbrev Env (P : Params) (Q R : Type) (L : ℕ → Q → Type) :=
  QEnvironment 2 (BatchInput P) (OTOutput P.Output) Q R (fun _ => LP P) L

/-- The sender proof's actual distinguisher, with the environment's original advice
and zero-initialized adversary wires. -/
def senderTest (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) :
    QEnvironmentOn (Sender.KeyGame P keyS).L (Sender.KeyGame P keyS).spec where
  Reg κ := Z.Reg κ ⊕ A.Reg κ
  wires _ := inferInstance
  init κ z := zeroExtend (Z.init κ z) (Wires.card (A.Reg κ))
  prog κ z := keyProgram encS keyS κ (ProbOracleComp.simulate (senderCall (P := P))
    ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
      (Z.Reg κ)).link (Z κ z)))

/-- Challenge reads are counted separately from the work implementing the local oracle. -/
theorem senderTest_oneRead (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) (κ : ℕ) (z : List Bool) :
    OracleComp.IsCostBounded (portCost (fun _ : Sender.KeyQ => 1)) ((senderTest encS keyS A Z) κ z) 1 :=
  keyProgram_oneRead encS keyS κ _

def senderGap (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (cfg : CorruptSender.SimConfig P)
    (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) (κ : ℕ) (z : List Bool) :=
  qAdvantage (protocol P encS keyS) ((fbatchOT P).toQ (LP := fun _ => LP P)
    (LB := fun _ _ => Empty)).toQProtocol A (SenderSim.adversary A keyS cfg) {0} Z κ z

theorem senderGap_le (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (cfg : CorruptSender.SimConfig P)
    (h : NativeSenderCase encS keyS cfg) (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L)
    (pA pZ : Polynomial ℕ) (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) :
    (senderGap encS keyS cfg A Z κ z : ℝ) ≤ ((Sender.KeyGame P keyS).adv (senderTest encS keyS A Z) κ z : ℝ) +
      fsLoss ((countPoly pA pZ).eval κ) (1/2^41) := by
  rw [senderGap,qAdvantage,QGame.adv, QWorld.dist,Game.coe_advantage,Game.coe_advantage]
  simp only [Game.coe_succProbability]
  rw [abs_sub_comm (((((Sender.KeyGame P keyS).left κ).run _ _) true).toReal)]
  exact h A Z pA pZ hA hZ κ z
abbrev passiveGap (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (cfg : CorruptSender.SimConfig P)
    (H : Receiver.Rows.RowHiding P) (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) (κ : ℕ) (z : List Bool) :=
  qAdvantage (protocol P encS keyS) ((fbatchOT P).toQ (LP := fun _ => LP P)
    (LB := fun _ _ => Empty)).toQProtocol A (Final.idealAdvC (PassiveExchange.interactiveAdversary A)
    (Compact.Dispatch.simAll P encS keyS cfg H)) ∅ Z κ z

abbrev passiveTest (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) :=
  Z.linkWith (Compact.Dispatch.redC keyS (PassiveExchange.interactiveAdversary A)
    (fun _ => Compact.Dispatch.redSel P encS keyS H)) ∅

abbrev passiveCount (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L)
    (main : Bool) (κ : ℕ) (z : List Bool) (q : ℕ) :=
  OracleComp.IsCostBounded (portCost (ReceiverExchange.outerPrice main))
    (((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host (Z.Reg κ)).link (Z κ z))) q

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

end EchoOT.BatchOT.FS
