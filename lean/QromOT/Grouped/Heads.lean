module

public import QromOT.Grouped.Protocol
public import QromOT.Grouped.QuantumBound
public import QromOT.Security.Receiver.Rows.Score

/-!
# Connecting the quantum comparison to the two-tail row guarantee

In each ciphertext head the score keeps the actual sibling key fixed.
The selected pair of branches in the quantum proof may cross heads.
-/

@[expose] public noncomputable section

namespace QromOT.BatchOT.Grouped.Shape

open QromOT.BatchOTq.Receiver.Rows QromOT.BatchOTq.Receiver.Rows.Score
open Cslib Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
open scoped BigOperators

variable {P : Params} (S : Shape P) (H : RowHiding P)

/-- The two public keys of the head containing branch a. -/
def headKeys (k : S.A → P.Key) (a : S.A) (b : ZMod 2) :=
  k (S.tail.symm ((S.tail a).1,b))

def rms (i : S.G) : Cells.Score S.A P.Key S.Value :=
  fun T k a => √(sqScore H (T ⟨.matrix,i⟩) (T ⟨.shared,()⟩) (S.headKeys k a) (S.tail a).2)

theorem rms_le (i : S.G) (T : S.Table) (k : S.A → P.Key) (a : S.A) :
    S.rms H i T k a ≤ 1 :=
  Real.sqrt_le_one.mpr (sqScore_le_one ..)

theorem rms_side (i : S.G) (T : S.Table) (a : S.A) (z : P.Pad)
    (v : S.Value ((S.cells i).f a z)) :
    S.rms H i (Function.update T ((S.cells i).f a z) v) = S.rms H i T := by
  have e₁ : (⟨.matrix,i⟩ : S.Address) ≠ (S.cells i).f a z := by intro h; cases h
  have e₂ : (⟨.shared,()⟩ : S.Address) ≠ (S.cells i).f a z := by intro h; cases h
  funext k b
  unfold rms
  rw [Function.update_of_ne e₁, Function.update_of_ne e₂]

theorem head_update (k : S.A → P.Key) (a : S.A) (x : P.Key) :
    S.headKeys (Function.update k a x) a =
      fun b => if b = (S.tail a).2 then x else S.headKeys k a ((S.tail a).2 + 1) := by
  funext b
  by_cases he : b = (S.tail a).2
  · subst b
    simp [headKeys]
  · have hne : S.tail.symm ((S.tail a).1,b) ≠ a := by
      intro e
      have he' := congrArg S.tail e
      rw [Equiv.apply_symm_apply] at he'
      exact he (Prod.mk.inj he').2
    have hb : ∀ b c : ZMod 2, b ≠ c → b = c + 1 := by decide
    simp only [headKeys, Function.update_of_ne hne, he, ↓reduceIte]
    rw [hb b _ he]

theorem rms_mean (i : S.G) (T : S.Table) (k : S.A → P.Key) (a : S.A) :
    (𝔼 x : P.Key, S.rms H i T (Function.update k a x) a ^ 2) ≤ H.τ^2 := by
  simp only [rms, Real.sq_sqrt (sqScore_nonneg ..), head_update]
  exact sqScore_mean ..

variable [∀ x, Nonempty (S.Value x)]
  {O ιE : Type} {LE : ιE → Type} {Rp : ιE → Type}
  {M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE Rp}
  {Rest : Type} {e : M.State ≃ S.Table × Rest} {μ : PMF Rest} {cost : ιE → ℕ}
  {WZ : Type} [Wires WZ] [Wires O] {β : Type}
  [Fintype β] [Fintype M.State] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- Apply the pairwise bound to the actual first message in any table-local
prefix, with no restriction on which keys the caller can reconstruct. -/
theorem head_bound (i : S.G) {c : ℝ} (hc : 0 < c)
    (hM : HandlerTableLocal M Rest e μ cost)
    {Z : ProbOracleComp (QPorts WZ LE Rp) β} {Q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost cost) Z Q) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (p : β → S.First) :
    ∃ keep : Layout.Packet P.Key S.D → S.Table → S.A,
      (∀ q T a, S.rms H i T ((S.cells i).keys S.layout T q) a ≤
        S.rms H i T ((S.cells i).keys S.layout T q) (keep q T)) ∧
      (∑ x, (M.runState Z ρ x).toReal *
        ∑ a ∈ Finset.univ.erase (keep (p x.1 i) (e x.2).1),
          S.rms H i (e x.2).1 (keys (e x.2).1 (p x.1) i) a) ≤
      (↑(Fintype.card S.A - 1) : ℝ) * c +
        (Fintype.card S.A : ℝ) * (↑(Fintype.card S.A - 1) : ℝ) / 2 *
          (pairLoss Q * (√(H.τ^2 / (4*c)) + √((Q : ℝ) / Fintype.card P.Pad)) ^ 2) := by
  have : Nonempty S.A := ⟨S.bits.symm 0⟩
  exact (S.cells i).discarded_quantum S.layout (S.rms H i)
    (S.rms_le H i) (S.rms_side H i) hc (S.rms_mean H i) hM hZ ρ (fun y => p y i)

end QromOT.BatchOT.Grouped.Shape
