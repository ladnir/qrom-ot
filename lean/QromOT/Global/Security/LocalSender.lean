import QromOT.Security.FiatShamir.Key.Trial
import QromOT.Security.General.RealizationSender
import QromOT.Global.Receiver.PublicCaller

/-! # The four-round corrupt-sender key test for a global caller -/
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.OTSecurity

/-- Structural error at inverse challenge space p. This includes both early
checks as well as the coherent search term. -/
def growthLoss (q : ℕ) (p : ℝ) : ℝ := ((2 * (q : ℝ) + 1)^2 + 2) * p

/-- The rank test adds one more p to the structural error. -/
def senderLoss (q : ℕ) (p : ℝ) : ℝ := growthLoss q p + p

end QromOT.BatchOT.Global.OTSecurity

namespace QromOT.BatchOT.Global.OTLocalSender
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq FS CorruptSender
variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty P.RowPub] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt]
variable {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

private theorem triangle (a b c ε : ℝ) (h : |b-c| ≤ ε) : |a-c| ≤ |a-b|+ε :=
  (abs_sub_le a b c).trans (by linarith)

/-- The reduction reads a single vector challenge. The caller's query bound
controls the statistical term. Its evaluation time is a separate resource. -/
theorem flat (hpad : ∀ x : P.Pad, x+x=0) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (κ : ℕ) (cfg : SimConfig P) (rows : ∀ i, i ∈ cfg.rows) (solve : cfg.solve.Correct)
    {p : ℝ} (hp : 0 ≤ p)
    (bound : ∀ n k, General.Realization.RankedBound P (fun q => OTSecurity.growthLoss q p) (fun _ _ _ => Function.curry k) p (SenderSim.programmed n k))
    (Y : ProbOracleComp (QPorts W (SenderSim.RL P) (RoutedReply P)) Bool)
    (ψ : DeviceState (Wires.card W) Ref Unit) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (portCost routedBindCost) Y Q) :
    let D := keyProgram encS keyS κ (ProbOracleComp.simulate senderCall Y)
    |((((protocol P encS keyS κ {0}).routeCorrupt {0}).run Y ψ) true).toReal -
      ((((SenderSim.flat keyS cfg).routeCorrupt {0}).run Y ψ) true).toReal| ≤
        |((((Sender.KeyGame P keyS).right κ).run D ψ) true).toReal -
         ((((Sender.KeyGame P keyS).left κ).run D ψ) true).toReal| + OTSecurity.senderLoss Q p := by
  intro D
  let U := ProbOracleComp.simulate (senderCall (P := P)) Y
  have law (l : ProbComp (Lattice.Challenge P)) :
      keyTrial encS keyS κ U ψ l = ((((l >>= challengeSampler encS keyS).eval).bind
          (realBit encS keyS κ U (zeroExtend ψ (Wires.card Empty)))) true).toReal := by
    unfold keyTrial
    simp only [QMachine.run_eq_bind,ProbComp.eval_bind,PMF.bind_bind]
    rfl
  have endpoints := nativeSamplerEndpoints hpad encS keyS κ {0}
  have hr := law (Sender.keyUniform P)
  rw [endpoints.1] at hr
  have hreal : keyTrial encS keyS κ U ψ (Sender.keyUniform P) =
      (((protocol P encS keyS κ {0}).run U ψ) true).toReal := by
    rw [hr,QMachine.run_eq_bind]; rfl
  have hk := law (Sender.keyReal P keyS)
  rw [endpoints.2] at hk
  have he : ∀ q, 0 ≤ OTSecurity.growthLoss q p := by
    intro q
    unfold OTSecurity.growthLoss
    positivity
  have hs := General.Realization.switchedBound he hpad encS keyS κ cfg rows solve hp bound U Q (senderCost Y hq) ψ
  have hstat : |keyTrial encS keyS κ U ψ (Sender.keyReal P keyS) -
      (((SenderSim.flat keyS cfg).run U ψ) true).toReal| ≤ OTSecurity.senderLoss Q p := hk ▸ hs
  change _ ≤ |(((Sender.keyWorld P (Sender.keyUniform P) κ).run (keyProgram encS keyS κ U) ψ) true).toReal -
    (((Sender.keyWorld P (Sender.keyReal P keyS) κ).run (keyProgram encS keyS κ U) ψ) true).toReal| + _
  rw [nativeKeyTrial,nativeKeyTrial,senderRun,senderRun]
  change |(((protocol P encS keyS κ {0}).run U ψ) true).toReal - _| ≤ _
  rw [← hreal]
  exact triangle _ (keyTrial encS keyS κ U ψ (Sender.keyReal P keyS)) _ _ hstat

end QromOT.BatchOT.Global.OTLocalSender
