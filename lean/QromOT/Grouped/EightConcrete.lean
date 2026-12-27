import QromOT.Grouped.EightRates
import QromOT.Grouped.EightResidualLaw

/-! # Concrete one-head OT with a normalized joint query cap -/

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

variable {Sid : Type} [Fintype Sid] [DecidableEq Sid]
    (p : Parameters) (E : p.protocol.Encoding Sid) (sid : Sid)
    (e : ZMod (Fintype.card Coins) ≃ Coins) {W Ref : Type}
    [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Y : E.CallerProgram W Bool) (ρ : Device W Ref)

def honestRate (x : ℝ) :=
  let t := Lattice.passiveTest (S := { p.params with parity := BCH.parity })
    (dec := BCH.decoder) E sid (senderCoins e) Y ρ
  2 * (p.g : ℝ) * BCH.noiseMean +
    sharedGap (n := p.g) (t false) + sharedGap (n := p.g) (t true) +
    (x / 16 + (2:ℝ)⁻¹ ^ 201)

def queryRate (C : Finset (Fin 2)) (x : ℝ) : ℝ :=
  if C = ∅ then honestRate p E sid e Y ρ x
  else if C = {0} then
    ((Lattice.senderTests (S := { p.params with parity := BCH.parity }) (dec := BCH.decoder)
      E sid (senderCoins e) Y ρ).map (sharedGap (n := p.g))).sum + (2*x^2 + (2:ℝ)⁻¹ ^ 40)
  else if C = {1} then x / 15
  else 0

theorem query_bound (C : Finset (Fin 2)) (Q : ℕ) (x : ℝ)
    (hlo : 4 ≤ x * 2^128) (hhi : x ≤ 1) (hq : (Q : ℝ) ≤ x * 2^128) :
    sharedLoss p E sid e Y ρ C Q (x/2^21) ≤ queryRate p E sid e Y ρ C x := by
  have hg : Fintype.card p.protocol.G ≤ 108 := by
    change Fintype.card (Fin p.g) ≤ _
    rw [Fintype.card_fin]
    have hh := p.shape
    simp only [Prod.mk.injEq] at hh
    omega
  unfold sharedLoss queryRate
  split
  · have hp := Rate.honest hq _ hg
    change PublicRun.loss p.protocol Q _ + 2 * Fintype.card (Fin p.g) * _ ≤ _ at hp
    rw [Fintype.card_fin] at hp
    have hm := mul_le_mul_of_nonneg_left (BCH.noise_bound p.params)
      (show (0:ℝ) ≤ 2 * p.g by positivity)
    unfold sharedHonest honestRate
    rw [Fintype.card_fin]
    linarith only [hp,hm]
  · split
    · exact add_le_add le_rfl (Rate.sender hhi hq)
    · split
      · exact Rate.receiver (by linarith : 1 ≤ x*2^128) hhi hq _ hg
      · exact le_rfl

/-- The two schedules share the same query-only bounds. The lattice terms are
advantages of explicit tests on a uniform-secret rank-two challenge with
five samples per group. The honest term uses the finite, matrix-independent
expectation of decoder witnesses. -/
theorem one_head_concrete :
    ∀ {AQ AR : Type} {LA : ℕ → AQ → Type} (A : E.RealAdv sid AQ AR LA),
    ∃ sim : E.IdealAdv sid AQ AR LA, sim = simulator E sid (senderCoins e) Lattice.key A ∧
      ∀ (C : Finset (Fin 2)) (Z : E.Caller sid C AQ AR LA)
        (j : ℕ) (z : List Bool) (Q : ℕ) (x : ℝ),
        4 ≤ x * 2^128 → x ≤ 1 → (Q : ℝ) ≤ x * 2^128 →
        let J := joint A C Z
        OracleComp.IsCostBounded (E.count _) (J j z) Q →
        |(Quantum.GlobalPort.exec E.setup (E.real sid (senderCoins e) Lattice.key) A C Z j z true).toReal -
         (Quantum.GlobalPort.exec E.setup (E.ideal sid) sim C Z j z true).toReal| ≤
          queryRate p E sid e (J j z) (J.init j z) C x := by
  intro AQ AR LA A
  obtain ⟨sim,hs,h⟩ := one_head_shared p E sid e A
  refine ⟨sim,hs,?_⟩
  intro C Z j z Q x hlo hhi hq
  dsimp only
  intro budget
  have hx : 0 < x := by linarith
  exact (h C Z j z Q (x/2^21) (by positivity) budget).trans
    (query_bound p E sid e _ _ C Q x hlo hhi hq)

end QromOT.BatchOT.Grouped.Eight
