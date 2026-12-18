import QromOT.Grouped.Reach

/-! # A single expected tail charge, including executions without a response -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

open Cslib.Probability QromOT.BatchOTq.Receiver.Rows

theorem close_weighted {α : Type} [Fintype α] (p q : PMF α) {u e : ℝ}
    (he : 0 ≤ e) (hu : 0 ≤ u) (h : CloseTo p q (ENNReal.ofReal e))
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (hf' : ∀ a, f a ≤ u) :
    |average p f - average q f| ≤ u * e := by
  have one (p q : PMF α) (h : CloseTo p q (ENNReal.ofReal e)) :
      average p f - average q f ≤ u * e := by
    have hl := closeTo_iff_tsum_tsub_le.mp h
    rw [tsum_fintype] at hl
    have hl' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hl
    rw [ENNReal.toReal_sum (fun x _ => ne_top_of_le_ne_top (p.apply_ne_top x) tsub_le_self),
      ENNReal.toReal_ofReal he] at hl'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl' hu)
    simp only [average, ← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← sub_mul,mul_comm u]
    by_cases hp : q x ≤ p x
    · rw [ENNReal.toReal_sub_of_le hp (p.apply_ne_top x)]
      exact mul_le_mul_of_nonneg_left (hf' _) (sub_nonneg.mpr (ENNReal.toReal_mono (p.apply_ne_top _) hp))
    · have hle := le_of_not_ge hp
      have hle' := ENNReal.toReal_mono (q.apply_ne_top _) hle
      exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle') (hf _)).trans
        (mul_nonneg ENNReal.toReal_nonneg hu)
  exact abs_sub_le_iff.mpr ⟨one p q h,one q p h.symm⟩

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

variable (H : RowHiding P) (r : Strategy S)

def charge (T : S.Table) (k : S.First) := scoreCost H T k (only (S.retain H T k))

theorem charge_nonneg (T : S.Table) (k : S.First) : 0 ≤ charge H T k :=
  sum_nonneg fun i _ => sum_nonneg fun a _ => by split <;> first | exact le_rfl | exact Real.sqrt_nonneg _

def budget (T : S.Table) :=
  ∑ k, (reach sid E Y ρ g T r (some k)).toReal * charge H T k

theorem budget_le [∀ z, Nonempty (S.Value z)] [Nonempty S.First] {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q) {c : ℝ} (hc : 0 < c) :
    (𝔼 T, budget sid E Y ρ g H r T) ≤ S.tailLoss H Q c := by
  let p : Option S.First → S.First := fun k => k.getD Classical.ofNonempty
  have h := closed_tail (S := S) (fun T => prefixKeys sid E Y g T r {}) ρ p H
    (E.local_compile sid Ref some (fun (T : S.Table) (_ : Log S) => T)
      (fun _ a _ _ h => h a rfl) (watch E r) (fun _ => none) Y {} g hq) hc
  refine le_trans (expect_le_expect fun T _ => ?_) h
  rw [Fintype.sum_option]
  exact le_add_of_nonneg_left (mul_nonneg ENNReal.toReal_nonneg (charge_nonneg H T _))

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
