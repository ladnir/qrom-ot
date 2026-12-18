module

public import QromOT.Grouped.KeyChain

/-! # The public-key tests for the grouped first packet -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Switch

open Cslib QromOT.BatchOTq QromOT.BatchOTq.Receiver.Rows
open Cslib.Probability.PMF
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {P : Params} {S : Shape P} [Nonempty S.Table] [Nonempty S.D]
  (key : ProbComp P.KeyCoins) (r : S.Receiver) (a : S.A)
  (run : S.Table → S.First → S.Receiver → PMF Bool)

/-- The selected secret is locally generated. The unselected secrets
are never supplied to the caller, on either side of the reduction. -/
def initial : View S :=
  fun T K y => (𝒰 S.First).bind fun k => (𝒰 S.Masks).bind fun u =>
    run (program k u T (permute S r.choice a K)) k (restored {r with key := y a} k u)

omit [Nonempty S.Table] in
theorem blind_other {j : S.A} (hj : j ≠ a) : Blind (initial r a run) j := by
  intro T K y t
  simp only [initial, Function.update_of_ne (Ne.symm hj)]

def original :=
  (samplePi (ι := S.G) key).eval.bind fun kc =>
  (𝒰 S.Table).bind fun T => (𝒰 (S.G → P.Pad)).bind fun z =>
  (𝒰 (S.G → P.Pad)).bind fun l =>
    let t := {r with key := kc,z,l}
    run T (first T t) t

theorem initial_law (hp : ∀ z : P.Pad, z + z = 0) :
    hybrid key (initial r a run) {a} = original key r run := by
  have marg {α : Type} (f : Coin S → PMF α) :
      ((samplePi (ι := S.A) (samplePi (ι := S.G) key)).eval.bind fun y => f (y a)) =
        (samplePi (ι := S.G) key).eval.bind f := by
    rw [samplePi_resample _ a]
    simp [PMF.bind_const]
  have hcol (T : S.Table) (x : S.A → Column S) (y : S.A → Coin S) :
      permute S r.choice a (columns (S := S) (S.matrices.read T) {a} x y) =
        chosen r (permute S r.choice a x) (pub T {r with key := y a}) := by
    funext j
    exact selected_column r.choice a (S.matrices.read T) x y j
  unfold original hybrid
  have hraw : original key r run =
      (samplePi (ι := S.G) key).eval.bind fun kc =>
        (𝒰 S.Table).bind fun T => (𝒰 S.First).bind fun k => (𝒰 S.Masks).bind fun u =>
        (𝒰 S.Keys).bind fun K =>
          run (program k u T (chosen r K (pub T {r with key := kc}))) k
            (restored {r with key := kc} k u) :=
    congrArg (PMF.bind (samplePi (ι := S.G) key).eval)
      (funext fun kc => first_pmf {r with key := kc} hp run)
  unfold original at hraw
  rw [hraw]
  rw [PMF.bind_comm (samplePi (ι := S.G) key).eval]
  refine congrArg _ (funext fun T => ?_)
  simp only [initial,hcol]
  conv => lhs; arg 2; ext x; rw [marg (fun kc =>
    (𝒰 S.First).bind fun k => (𝒰 S.Masks).bind fun u =>
      run (program k u T (chosen r (permute S r.choice a x) (pub T {r with key := kc})))
        k (restored {r with key := kc} k u))]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun kc => ?_)
  rw [bind_comm_two]
  refine congrArg _ (funext fun k => congrArg _ (funext fun u => ?_))
  exact uniformOfFintype_bind_bijective (permute S r.choice a).bijective (fun _ => rfl)

variable [Nonempty P.RowPub]

theorem sender_switch (hp : ∀ z : P.Pad, z + z = 0) :
    |(hybrid key (initial r a run) Finset.univ true).toReal -
      (original key r run true).toReal| ≤
        chain key (initial r a run) {a} (Finset.univ.erase a).toList := by
  rw [← initial_law key r a run hp]
  exact sender key (initial r a run) a fun _ hj => blind_other r a run hj

end QromOT.BatchOT.Grouped.Shape.Switch
