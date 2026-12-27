import QromOT.Grouped.EightTheorem
import QromOT.Grouped.EightPivotLaw

/-! # The one-head schedules with one shared secret per decision challenge -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight
open Suite.Encoding Schedule
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring
open Suite.Encoding.Transcript.MaskGame.Stop (senderCoins receiverLoss)
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000

variable {Sid : Type} [Fintype Sid] [DecidableEq Sid]
    (p : Parameters) (E : p.protocol.Encoding Sid) (sid : Sid)
    (e : ZMod (Fintype.card Coins) ≃ Coins) {W Ref : Type}
    [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Y : E.CallerProgram W Bool) (ρ : Device W Ref)

def sharedGap {n : ℕ} (t : Lattice.Instance (Fin n) → PMF Bool) :=
  Pivot.advantage (Pivot.reduce t) / Pivot.success n

theorem shared_eq (n : ℕ) : sharedGap (n := n) = Lattice.gap (G := Fin n) :=
  funext fun t => (Pivot.gap_eq t).symm

def sharedHonest (Q : ℕ) :=
  let t := Lattice.passiveTest (S := { p.params with parity := BCH.parity })
    (dec := BCH.decoder) E sid (senderCoins e) Y ρ
  2 * (Fintype.card (Fin p.g) * (BCH.chargeMean p.params + (2:ℝ)⁻¹ ^ 289)) +
    sharedGap (n := p.g) (t false) + sharedGap (n := p.g) (t true) +
    PublicRun.loss (p.protocol) Q ((2:ℝ)⁻¹ ^ 282)

def sharedLoss (C : Finset (Fin 2)) (Q : ℕ) (c : ℝ) : ℝ :=
  if C = ∅ then sharedHonest p E sid e Y ρ Q
  else if C = {0} then
    ((Lattice.senderTests (S := { p.params with parity := BCH.parity }) (dec := BCH.decoder)
      E sid (senderCoins e) Y ρ).map (sharedGap (n := p.g))).sum + Lattice.senderLoss Q
  else if C = {1} then receiverLoss (p.protocol) Q c ((2:ℝ)⁻¹ ^ 282)
  else 0

theorem sharedLoss_eq (C : Finset (Fin 2)) (Q : ℕ) (c : ℝ) :
    sharedLoss p E sid e Y ρ C Q c = loss (S := p.params) E sid e Y ρ C Q c := by
  simp only [sharedLoss, sharedHonest, shared_eq]
  rfl

/-- The common-secret reduction. No uniform hardness assumption over unbounded
tests is needed to state the result. Each test retains the context and advice. -/
theorem one_head_shared :
    ∀ {AQ AR : Type} {LA : ℕ → AQ → Type} (A : E.RealAdv sid AQ AR LA),
    ∃ sim : E.IdealAdv sid AQ AR LA, sim = simulator E sid (senderCoins e) Lattice.key A ∧
      ∀ (C : Finset (Fin 2)) (Z : E.Caller sid C AQ AR LA)
        (j : ℕ) (z : List Bool) (Q : ℕ) (c : ℝ), 0 < c →
        let J := joint A C Z
        OracleComp.IsCostBounded (E.count _) (J j z) Q →
        |(Quantum.GlobalPort.exec E.setup (E.real sid (senderCoins e) Lattice.key) A C Z j z true).toReal -
         (Quantum.GlobalPort.exec E.setup (E.ideal sid) sim C Z j z true).toReal| ≤
          sharedLoss p E sid e (J j z) (J.init j z) C Q c := by
  intro AQ AR LA A
  obtain ⟨sim,hs,h⟩ := one_head_ot p E sid e A
  refine ⟨sim,hs,?_⟩
  intro C Z j z Q c hc
  dsimp only
  intro hq
  rw [sharedLoss_eq]
  exact h C Z j z Q c hc hq

end QromOT.BatchOT.Grouped.Eight
