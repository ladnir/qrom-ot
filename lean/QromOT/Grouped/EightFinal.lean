import QromOT.Grouped.EightConcrete
import QromOT.Grouped.EightCertTable

/-! # Eight-way OT with the decoder loss discharged

The bound applies to the authenticated global executions for either
schedule. The remaining computational terms are the advantages of the
explicit shared-secret module-LWE tests. The budget Q counts queries by
the joint caller. It places no bound on the running time T. -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight
open Suite.Encoding Schedule
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring
open Suite.Encoding.Transcript.MaskGame.Stop (senderCoins receiverLoss)
set_option synthInstance.maxSize 3500
set_option exponentiation.threshold 600
set_option maxHeartbeats 1500000

namespace BCH
open Moment.Calc Finset

/-- Total decoder contribution for both endpoints, including the small
additive term in the honest comparison. All seventeen numerical estimates
are proved using kernel-checked integer certificates. -/
theorem decoder_rate {g : ℕ} (hg : g ≤ 108) :
    2 * (g : ℝ) * noiseMean + (2:ℝ)⁻¹ ^ 201 ≤ (2:ℝ)⁻¹ ^ 43 := by
  apply numerical_corollary _ _ all19 hg
  · intro j hj
    rw [mem_Icc] at hj
    have e : j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl
    · exact all10
    · exact all11
    · exact all12
    · exact all13
    · exact all14
    · exact all15
  · intro j hj
    rw [mem_Icc] at hj
    have e : j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact packed9
    · exact packed10
    · exact packed11
    · exact packed12
    · exact packed13
    · exact packed14
    · exact packed15
    · exact packed16
    · exact packed17
    · exact packed18

end BCH

variable {Sid : Type} [Fintype Sid] [DecidableEq Sid]
    (p : Parameters) (E : p.protocol.Encoding Sid) (sid : Sid)
    (e : ZMod (Fintype.card Coins) ≃ Coins) {W Ref : Type}
    [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Y : E.CallerProgram W Bool) (ρ : Device W Ref)

/-- The lattice terms are actual test gaps, each divided by the pivot
success probability. The bound uses two tests for an honest execution
and seven for a corrupt sender. -/
def advantageBound (C : Finset (Fin 2)) (x : ℝ) : ℝ :=
  if C = ∅ then
    let t := Lattice.passiveTest (S := { p.params with parity := BCH.parity })
      (dec := BCH.decoder) E sid (senderCoins e) Y ρ
    sharedGap (n := p.g) (t false) + sharedGap (n := p.g) (t true) + (x / 16 + (2:ℝ)⁻¹ ^ 43)
  else if C = {0} then
    ((Lattice.senderTests (S := { p.params with parity := BCH.parity }) (dec := BCH.decoder)
      E sid (senderCoins e) Y ρ).map (sharedGap (n := p.g))).sum + (2*x^2 + (2:ℝ)⁻¹ ^ 40)
  else if C = {1} then x / 15
  else 0

theorem rate_le (C : Finset (Fin 2)) (x : ℝ) :
    queryRate p E sid e Y ρ C x ≤ advantageBound p E sid e Y ρ C x := by
  have hg : p.g ≤ 108 := by
    have hh := p.shape
    simp only [Prod.mk.injEq] at hh
    omega
  unfold queryRate advantageBound
  split
  · unfold honestRate
    dsimp only
    linarith only [BCH.decoder_rate hg]
  · exact le_rfl

/-- Real versus ideal for one-head OT in the programmable global oracle
model. The simulator is chosen before the static corruption set, caller,
advice and query cap. For Q at most 2^128 one may take x = max(4,Q)/2^128. -/
theorem one_head_bound :
    ∀ {AQ AR : Type} {LA : ℕ → AQ → Type} (A : E.RealAdv sid AQ AR LA),
    ∃ sim : E.IdealAdv sid AQ AR LA, sim = simulator E sid (senderCoins e) Lattice.key A ∧
      ∀ (C : Finset (Fin 2)) (Z : E.Caller sid C AQ AR LA)
        (j : ℕ) (z : List Bool) (Q : ℕ) (x : ℝ),
        4 ≤ x * 2^128 → x ≤ 1 → (Q : ℝ) ≤ x * 2^128 →
        let J := joint A C Z
        OracleComp.IsCostBounded (E.count _) (J j z) Q →
        |(Quantum.GlobalPort.exec E.setup (E.real sid (senderCoins e) Lattice.key) A C Z j z true).toReal -
         (Quantum.GlobalPort.exec E.setup (E.ideal sid) sim C Z j z true).toReal| ≤
          advantageBound p E sid e (J j z) (J.init j z) C x := by
  intro AQ AR LA A
  obtain ⟨sim,hs,h⟩ := one_head_concrete p E sid e A
  refine ⟨sim,hs,?_⟩
  intro C Z j z Q x hlo hhi hq
  dsimp only
  intro budget
  exact (h C Z j z Q x hlo hhi hq budget).trans (rate_le p E sid e _ _ C x)

end QromOT.BatchOT.Grouped.Eight
