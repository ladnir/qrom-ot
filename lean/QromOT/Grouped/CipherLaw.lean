module

public import QromOT.Grouped.TailBound

/-! # Joint tail comparison under the shared offsets -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape

open Cslib Cslib.Probability QromOT.BatchOTq QromOT.BatchOTq.Receiver.Rows
open QromOT.BatchOTq.Receiver.Rows.Score
open scoped BigOperators ENNReal
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {P : Params} {S : Shape P} (H : RowHiding P) (enc : ProbComp P.EncCoins)
  (T : S.Table) (k : S.First) (keep : S.Keep)

def price (D : ZMod 2 → P.Offset) (i : S.G) (a : S.A) :=
  if keep i a then 0 else
    H.dist (T ⟨.matrix,i⟩) (T ⟨.shared,()⟩) (S.headKeys (keys T k i) a) D (S.tail a).2

theorem price_nonneg (D : ZMod 2 → P.Offset) (i : S.G) (a : S.A) :
    0 ≤ price H T k keep D i a := by
  unfold price
  split
  · exact le_rfl
  · exact H.dist_nonneg ..

def fieldCost (D : ZMod 2 → P.Offset) :=
  ∑ i, ∑ a, price H T k keep D i a

def scoreCost :=
  ∑ i, ∑ a, if keep i a then 0 else S.rms H i T (keys T k i) a

theorem mean_price :
    (𝔼 u, 𝔼 v, fieldCost H T k keep (P.offset u v)) ≤ scoreCost H T k keep := by
  unfold fieldCost scoreCost
  simp only [Finset.expect_sum_comm]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
  by_cases e : keep i a = true
  · simp [price,e]
  · simp only [price,e]
    exact meanDist_le ..

abbrev Coin (P : Params) (H : RowHiding P) := P.EncCoins × (ZMod 2 → H.Tail)

def ct (D : ZMod 2 → P.Offset) (p : S.Packed) (i : S.G × S.H) (e : P.EncCoins) :=
  P.encrypt (T ⟨.matrix,i.1⟩) (T ⟨.shared,()⟩)
    (fun b => keys T k i.1 (S.tail.symm (i.2,b)))
    (fun b => (p i.1 (S.tail.symm (i.2,b))).1) D e

def hiddenCt (D : ZMod 2 → P.Offset) (p : S.Packed) (i : S.G × S.H) (t : Coin P H) :=
  redact H (fun b => keep i.1 (S.tail.symm (i.2,b))) t.2 (ct T k D p i t.1)

def headLaw (D : ZMod 2 → P.Offset) (p : S.Packed) :=
  (samplePi (ι := S.G × S.H) (tailCoins H enc)).eval.map fun x i =>
    hiddenCt H T k keep D p i (x i)

theorem head_close (law : enc.eval = P.encLaw) (D : ZMod 2 → P.Offset) (p : S.Packed) :
    CloseTo (headLaw H enc T k (fun _ _ => true) D p) (headLaw H enc T k keep D p)
      (ENNReal.ofReal (fieldCost H T k keep D)) := by
  let loss (i : S.G × S.H) := ∑ b, price H T k keep D i.1 (S.tail.symm (i.2,b))
  have hsum : fieldCost H T k keep D = ∑ i, loss i := by
    rw [fieldCost, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp S.tail.symm, Fintype.sum_prod_type]
  rw [hsum, ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun _ _ => price_nonneg H T k keep D i.1 _)]
  apply independent_bound
  intro i
  have he : loss i = tailCost (fun b => keep i.1 (S.tail.symm (i.2,b)))
      (H.dist (T ⟨.matrix,i.1⟩) (T ⟨.shared,()⟩)
        (fun b => keys T k i.1 (S.tail.symm (i.2,b))) D) := by
    have hkeys (b : ZMod 2) : S.headKeys (keys T k i.1) (S.tail.symm (i.2,b)) =
        fun b' => keys T k i.1 (S.tail.symm (i.2,b')) := by
      funext c
      simp [headKeys]
    simp [loss, price, hkeys, tailCost]
  unfold loss at he
  rw [he]
  exact tail_bound H enc law _ _ _ (fun b => (p i.1 (S.tail.symm (i.2,b))).1) D (fun b => keep i.1 (S.tail.symm (i.2,b)))

variable [Nonempty P.Offset]

def offsetLaw (p : S.Packed) :=
  (𝒰 P.Offset).bind fun u => (𝒰 P.Offset).bind fun v =>
    (headLaw H enc T k keep (P.offset u v) p).map fun c => (u,v,c)

/-- The offsets themselves are included in the comparison. They are
sampled once for the whole batch. -/
theorem offset_close (law : enc.eval = P.encLaw) (p : S.Packed) :
    CloseTo (offsetLaw H enc T k (fun _ _ => true) p) (offsetLaw H enc T k keep p)
      (ENNReal.ofReal (scoreCost H T k keep)) := by
  have hn (u v : P.Offset) : 0 ≤ fieldCost H T k keep (P.offset u v) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => price_nonneg ..
  apply CloseTo.mono _ (ENNReal.ofReal_le_ofReal (mean_price H T k keep))
  exact closeTo_bind_unif _ (fun u => Finset.expect_nonneg fun v _ => hn u v) fun u =>
    closeTo_bind_unif _ (hn u) fun v => (head_close H enc T k keep law _ p).map _

end QromOT.BatchOT.Grouped.Shape
