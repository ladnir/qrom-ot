import QromOT.Security.FiatShamir.FSBothCase

/-! # Tests for the public-key distribution in the four-round execution -/
noncomputable section
namespace QromOT.BatchOT.FS
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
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

end QromOT.BatchOT.FS
