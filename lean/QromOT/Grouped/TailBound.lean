module

public import QromOT.Grouped.Independent
public import QromOT.Grouped.Redact
public import QromOT.Security.Passive.Tails.Step3

/-! # Cost of replacing an arbitrary subset of the ciphertext tails -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped

open Cslib Cslib.Probability QromOT.BatchOTq QromOT.BatchOTq.Receiver.Rows
open QromOT.BatchOTq.Passive.Tails
open scoped ENNReal
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
variable {P : Params} (H : RowHiding P) (enc : ProbComp P.EncCoins)

def tailCoins : ProbComp (P.EncCoins × (ZMod 2 → H.Tail)) := do
  let e ← enc
  let w ← ProbComp.uniform (ZMod 2 → H.Tail)
  return (e,w)

def tailCost (keep : ZMod 2 → Bool) (D : ZMod 2 → ℝ) :=
  ∑ i, if keep i then 0 else D i

theorem draw_eq {Y : Type} (f : P.EncCoins → (ZMod 2 → H.Tail) → Y) :
    (tailCoins H enc).eval.map (fun x => f x.1 x.2) =
      enc.eval.bind fun e => (𝒰 (ZMod 2 → H.Tail)).map (f e) := by
  simp only [tailCoins, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map]
  rfl

theorem tail_bound (law : enc.eval = P.encLaw) (A : P.RowPub) (U : P.SharedPub)
    (k : ZMod 2 → P.Key) (μ : ZMod 2 → P.L) (D : ZMod 2 → P.Offset) (keep : ZMod 2 → Bool) :
    CloseTo ((tailCoins H enc).eval.map fun t => P.encrypt A U k μ D t.1)
      ((tailCoins H enc).eval.map fun t => redact H keep t.2 (P.encrypt A U k μ D t.1))
      (ENNReal.ofReal (tailCost keep (H.dist A U k D))) := by
  have h : (tailCoins H enc).eval.map (fun t => P.encrypt A U k μ D t.1) =
      enc.eval.map (P.encrypt A U k μ D) := by
    simp only [tailCoins, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map, PMF.bind_const]
    rfl
  rw [h, draw_eq H enc (fun e v => redact H keep v (P.encrypt A U k μ D e))]
  have hs : tailCost keep (H.dist A U k D) =
      (if keep 0 then 0 else H.dist A U k D 0) + (if keep 1 then 0 else H.dist A U k D 1) := by
    rw [tailCost, show (Finset.univ : Finset (ZMod 2)) = {0,1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  rw [hs]
  cases h0 : keep 0 <;> cases h1 : keep 1 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, redact,h0,h1]
  · exact two_tails_close enc H law A U k μ D
  · have hw (ct : P.RowCt) :
        (𝒰 (ZMod 2 → H.Tail)).map (fun w => H.replaceTail 0 ct (w 0)) =
          (𝒰 H.Tail).map (H.replaceTail 0 ct) := by
      rw [uniform_pair (fun v _ => H.replaceTail 0 ct v), PMF.bind_const]
    simp_rw [hw]
    exact closeTo_replace H enc law A U k μ D 0
  · have hw (ct : P.RowCt) :
        (𝒰 (ZMod 2 → H.Tail)).map (fun w => H.replaceTail 1 ct (w 1)) =
          (𝒰 H.Tail).map (H.replaceTail 1 ct) := by
      rw [uniform_pair (fun _ v => H.replaceTail 1 ct v)]
      simp only [PMF.map, Function.comp_def, PMF.bind_const]
    simp_rw [hw]
    exact closeTo_replace H enc law A U k μ D 1
  · simp only [PMF.map, Function.comp_def, PMF.bind_const, ENNReal.ofReal_zero]
    exact CloseTo.refl _

end QromOT.BatchOT.Grouped
