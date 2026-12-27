import QromOT.Grouped.EightKeyTest
import QromOT.Grouped.EightHonestReduction
import QromOT.Grouped.EightGlobals

/-! # Pooling the public-key tests over the actual ambient oracle -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Switch
open Cslib QromOT.BatchOTq QromOT.BatchOTq.Receiver.Rows Cslib.Probability.PMF
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000
variable {S : Suite}


/-- Draw the surrounding randomness inside the test. In particular an entire
foreign-session oracle table never becomes fixed nonuniform advice. -/
def mix {X : Type} (p : PMF X) (f : X → View S) : View S :=
  fun T K r => p.bind fun x => f x T K r

theorem hybrid_mix (key : ProbComp S.SK) {X : Type}
    (p : PMF X) (f : X → View S) (A : Finset Digit) :
    hybrid key (mix p f) A = p.bind fun x => hybrid key (f x) A := by
  unfold hybrid mix
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg _ (funext fun T => ?_)
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg _ (funext fun z => ?_)
  rw [PMF.bind_comm]

theorem blind_mix {X : Type} (p : PMF X) (f : X → View S) {a : Digit}
    (h : ∀ x, Blind (f x) a) : Blind (mix p f) a := by
  intro T K r t
  exact congrArg (PMF.bind p) (funext fun x => h x T K r t)


variable (key : ProbComp S.SK) (r : S.TapeR) (a : Digit)

theorem permute_law [Fintype S.SK] {β : Type} (f : (S.CellIndex → S.SK) → PMF β) :
    ((samplePi (ι := Digit) (samplePi (ι := S.G) key)).eval.bind
        fun y => f (permute S r.choice a y)) =
      (samplePi key).eval.bind f := by
  ext w
  simp only [PMF.bind_apply, tsum_fintype, samplePi_eval]
  refine Fintype.sum_equiv (permute S r.choice a) _ _ fun y => ?_
  congr 1
  rw [Fintype.prod_prod_type,Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact Fintype.prod_equiv (Equiv.swap a (r.choice i)) _ _ (by intro j; simp [permute])


def full (run : S.Book → S.KeysMsg → S.TapeR → PMF Bool) :=
  (𝒰 S.Book).bind fun T => (samplePi (ι := S.CellIndex) key).eval.bind fun y =>
  (𝒰 S.KeysMsg).bind fun k => (𝒰 S.Masks).bind fun u =>
    run (program k u T (fun j => S.pub (T ⟨.matrix,j.1⟩) (y j))) k
      (restored {r with secret := project r y} k u)

theorem all_law [Fintype S.SK] (run : S.Book → S.KeysMsg → S.TapeR → PMF Bool) :
    hybrid key (initial r a run) Finset.univ = full key r run := by
  have col (T : S.Book) (x : Digit → Column S) (y : Digit → Coin S) :
      permute S r.choice a (columns (S := S) (S.publicMatrices.read T) Finset.univ x y) =
        fun j => S.pub (T ⟨.matrix,j.1⟩) (permute S r.choice a y j) := by
    funext j
    simp [permute, columns, honest]
    rfl
  have sel (y : Digit → Coin S) : project r (permute S r.choice a y) = y a := by
    funext i
    simp [project,permute]
  unfold full hybrid
  refine congrArg _ (funext fun T => ?_)
  conv => rhs; rw [← permute_law key r a]
  simp only [initial,col,sel,PMF.bind_const]

def uniform (run : S.Book → S.KeysMsg → PMF Bool) :=
  (𝒰 S.Book).bind fun T => (𝒰 S.CellKeys).bind fun K =>
  (𝒰 S.KeysMsg).bind fun k => (𝒰 S.Masks).bind fun u =>
    run (program k u T K) k

theorem none_law (run : S.Book → S.KeysMsg → PMF Bool) :
    hybrid key (initial r a (fun T k _ => run T k)) ∅ = uniform run := by
  have col (T : S.Book) (x : Digit → Column S) (y : Digit → Coin S) :
      columns (S := S) (S.publicMatrices.read T) ∅ x y = x := by funext j; simp [columns]
  simp only [hybrid, initial, col, PMF.bind_const, uniform]
  refine congrArg _ (funext fun T => ?_)
  exact uniformOfFintype_bind_bijective (permute S r.choice a).bijective (fun _ => rfl)


/-- Seven changes for eight branches. The receiver's
secret for the selected key is still available in the continuation. -/
theorem adversarial_sender [Fintype S.SK] (run : S.Book → S.KeysMsg → S.TapeR → PMF Bool)
    (hp : ∀ z : Pad, z + z = 0) :
    |(full key r run true).toReal - (original key r run true).toReal| ≤
      chain key (initial r a run) {a} (Finset.univ.erase a).toList := by
  rw [← all_law key r a run]
  exact sender_switch key r a run hp

/-- The passive switch applies after replacing decryption by the intended
selected plaintext. Only one challenge is needed. -/
theorem passive [Fintype S.SK] (run : S.Book → S.KeysMsg → PMF Bool) (hp : ∀ z : Pad, z + z = 0) :
    |(original key r (fun T k _ => run T k) true).toReal - (uniform run true).toReal| =
      advantage key (test key (initial r a (fun T k _ => run T k)) ∅ a) := by
  rw [← initial_law key r a _ hp, ← none_law key r a run]
  exact honest_switch key _ a (fun _ _ _ _ => rfl)

end QromOT.BatchOT.Grouped.Eight.Suite.Switch
