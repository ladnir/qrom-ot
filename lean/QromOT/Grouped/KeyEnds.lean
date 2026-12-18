module

public import QromOT.Grouped.FirstSwitch

/-! # The two end distributions of the public-key hybrids -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Switch

open Cslib QromOT.BatchOTq QromOT.BatchOTq.Receiver.Rows
open Cslib.Probability.PMF
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {P : Params} {S : Shape P} (key : ProbComp P.KeyCoins) (r : S.Receiver) (a : S.A)

theorem permute_law {β : Type} (f : (S.Index → P.KeyCoins) → PMF β) :
    ((samplePi (ι := S.A) (samplePi (ι := S.G) key)).eval.bind
        fun y => f (permute S r.choice a y)) =
      (samplePi key).eval.bind f := by
  ext w
  simp only [PMF.bind_apply, tsum_fintype, samplePi_eval]
  refine Fintype.sum_equiv (permute S r.choice a) _ _ fun y => ?_
  congr 1
  rw [Fintype.prod_prod_type,Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact Fintype.prod_equiv (Equiv.swap a (r.choice i)) _ _ (by intro j; simp [permute])

variable [Nonempty S.Table] [Nonempty S.D]

def full (run : S.Table → S.First → S.Receiver → PMF Bool) :=
  (𝒰 S.Table).bind fun T => (samplePi (ι := S.Index) key).eval.bind fun y =>
  (𝒰 S.First).bind fun k => (𝒰 S.Masks).bind fun u =>
    run (program k u T (fun j => P.pubKey (T ⟨.matrix,j.1⟩) (y j))) k
      (restored {r with key := project r y} k u)

theorem all_law (run : S.Table → S.First → S.Receiver → PMF Bool) :
    hybrid key (initial r a run) Finset.univ = full key r run := by
  have col (T : S.Table) (x : S.A → Column S) (y : S.A → Coin S) :
      permute S r.choice a (columns (S := S) (S.matrices.read T) Finset.univ x y) =
        fun j => P.pubKey (T ⟨.matrix,j.1⟩) (permute S r.choice a y j) := by
    funext j
    simp [permute, columns, honest]
    rfl
  have sel (y : S.A → Coin S) : project r (permute S r.choice a y) = y a := by
    funext i
    simp [project,permute]
  unfold full hybrid
  refine congrArg _ (funext fun T => ?_)
  conv => rhs; rw [← permute_law key r a]
  simp only [initial,col,sel,PMF.bind_const]

def uniform (run : S.Table → S.First → PMF Bool) :=
  (𝒰 S.Table).bind fun T => (𝒰 S.Keys).bind fun K =>
  (𝒰 S.First).bind fun k => (𝒰 S.Masks).bind fun u =>
    run (program k u T K) k

theorem none_law (run : S.Table → S.First → PMF Bool) :
    hybrid key (initial r a (fun T k _ => run T k)) ∅ = uniform run := by
  have col (T : S.Table) (x : S.A → Column S) (y : S.A → Coin S) :
      columns (S := S) (S.matrices.read T) ∅ x y = x := by funext j; simp [columns]
  simp only [hybrid, initial, col, PMF.bind_const, uniform]
  refine congrArg _ (funext fun T => ?_)
  exact uniformOfFintype_bind_bijective (permute S r.choice a).bijective (fun _ => rfl)

variable [Nonempty P.RowPub]

/-- Three changes for four branches, one for two branches. The receiver's
secret for the selected key is still available in the continuation. -/
theorem adversarial_sender (run : S.Table → S.First → S.Receiver → PMF Bool)
    (hp : ∀ z : P.Pad, z + z = 0) :
    |(full key r run true).toReal - (original key r run true).toReal| ≤
      chain key (initial r a run) {a} (Finset.univ.erase a).toList := by
  rw [← all_law key r a run]
  exact sender_switch key r a run hp

/-- The passive switch applies after replacing decryption by the intended
selected plaintext. Only one challenge is needed. -/
theorem passive (run : S.Table → S.First → PMF Bool) (hp : ∀ z : P.Pad, z + z = 0) :
    |(original key r (fun T k _ => run T k) true).toReal - (uniform run true).toReal| =
      advantage key (test key (initial r a (fun T k _ => run T k)) ∅ a) := by
  rw [← initial_law key r a _ hp, ← none_law key r a run]
  exact honest_switch key _ a (fun _ _ _ _ => rfl)

end QromOT.BatchOT.Grouped.Shape.Switch
