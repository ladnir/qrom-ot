import QromOT.Grouped.LatticeReduction
import QromOT.Grouped.LatticeAdvice

/-! # Four-way OT reduced to single-word Gaussian decision LWE

This is a per-context bound in the native authenticated global experiment.
It makes no computational restriction on the caller. Applying computational
hardness also needs QPT certificates for the derived word tests. The simulator
is chosen before the corruption set and the environment.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice
open Cslib Cslib.Crypto QromOT.BatchOTq
open FS.Growing FS.Growing.Regev
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Shape Shape.Encoding
variable (k : ℕ) {Sid W Ref : Type} [DecidableEq Sid] [Fintype Sid]
    [Wires W] [Fintype Ref] [DecidableEq Ref]
    (E : (shape k).Encoding Sid) (sid : Sid)
    (Y : E.CallerProgram W Bool) (ρ : Device W Ref)

/-- Only one column is changed on each side of the honest comparison. -/
def honestTest (fake : Bool) : Switch.Test (shape k) :=
  Switch.test (key k) (E.honestView sid (enc k) (key k) Y ρ fake) ∅ ((shape k).bits.symm 0)

/-- One test per unselected column. -/
def senderTests : List (Switch.Test (shape k)) :=
  let a := (shape k).bits.symm 0
  tests k (E.senderView sid (enc k) (key k) Y ρ a) {a} (Finset.univ.erase a).toList

theorem senderTests_length : (senderTests k E sid Y ρ).length = 3 := three k _ _

/-- All computational terms come from these tests. -/
def keyTests (C : Finset (Fin 2)) : List (Switch.Test (shape k)) :=
  if C = ∅ then [honestTest k E sid Y ρ false, honestTest k E sid Y ρ true]
  else if C = {0} then senderTests k E sid Y ρ
  else []

def residual (C : Finset (Fin 2)) (Q : ℕ) (c : ℝ) : ℝ :=
  if C = ∅ then PublicRun.publicCost (rowBound k) (shape k) Q
  else if C = {0} then senderError (shape k) (n k) k Q
  else if C = {1} then Transcript.receiverError (shape k) (rowBound k) Q c
  else 0

def gaussianLoss (C : Finset (Fin 2)) (Q : ℕ) (c : ℝ) : ℝ :=
  ((keyTests k E sid Y ρ C).map (charge k)).sum + residual k C Q c

theorem loss_le (C : Finset (Fin 2)) (Q : ℕ) (c : ℝ) :
    E.loss sid (enc k) (key k) (rowBound k) (n k) k C Y ρ Q c ≤
      gaussianLoss k E sid Y ρ C Q c := by
  unfold gaussianLoss keyTests residual loss
  by_cases he : C = ∅
  · simp only [he,↓reduceIte,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    have t (b : Bool) : PublicRun.decodingError (enc k) (key k) (shape k) +
        E.honestFee sid (enc k) (key k) Y ρ b ≤ charge k (honestTest k E sid Y ρ b) :=
      (add_le_add (decoding k) (column_le k (honestTest k E sid Y ρ b))).trans_eq (zero_add _)
    unfold honestError
    rw [add_right_comm (charge k _),add_assoc (charge k _)]
    exact add_le_add (t false) (add_le_add le_rfl (t true))
  simp only [he,↓reduceIte]
  by_cases h : C = {0}
  · simp only [h,↓reduceIte]
    exact add_le_add (chain_le k _ _ _) le_rfl
  simp only [h,↓reduceIte,List.map_nil,List.sum_nil,zero_add,le_refl]

/-- Q counts the adversary's and environment's joint oracle evaluations.
No running-time bound is inferred from Q. -/
theorem gaussian_reduction (hk : 2 ≤ k)
    {AQ AR : Type} {LA : ℕ → AQ → Type} (A : E.RealAdv sid AQ AR LA) :
    ∃ sim : E.IdealAdv sid AQ AR LA, sim = E.simulator sid (enc k) (key k) A ∧
      ∀ (C : Finset (Fin 2)) (Z : E.Caller sid C AQ AR LA)
      (t : ℕ) (z : List Bool) (Q : ℕ) (c : ℝ), 0 < c →
      let ctx := Global.AuthenticatedAbsorb.joint A C Z
      OracleComp.IsCostBounded (E.count _) (ctx t z) Q →
      |(Quantum.GlobalPort.exec E.setup (E.real sid (enc k) (key k)) A C Z t z true).toReal -
        (Quantum.GlobalPort.exec E.setup (E.ideal sid) sim C Z t z true).toReal| ≤
          gaussianLoss k E sid (ctx t z) (ctx.init t z) C Q c := by
  obtain ⟨sim,eq,hs⟩ := reduction k hk E sid A
  exact ⟨sim,eq,fun C Z t z Q c hc hq =>
    (hs C Z t z Q c hc hq).trans (loss_le k E sid _ _ C Q c)⟩

end QromOT.BatchOT.Grouped.Lattice
