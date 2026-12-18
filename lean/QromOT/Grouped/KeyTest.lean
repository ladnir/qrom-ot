module

public import QromOT.Grouped.FirstPMF
public import QromOT.Security.Passive.Tails.Prob

/-! # Changing one public key per group

The challenge contains matrices and public keys only. The continuation
may be given the coins of a designated column, provided that column is
not the one being changed. Its output is a bit distribution.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape

open Cslib QromOT.BatchOTq QromOT.BatchOTq.Receiver.Rows QromOT.BatchOTq.Passive.Tails
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

def matrices {P : Params} (S : Shape P) : Slice S.Value S.G P.RowPub where
  cell := ⟨fun i => ⟨.matrix,i⟩, by intro i j h; simpa using h⟩
  code _ := Equiv.refl _

namespace Switch
variable {P : Params} (S : Shape P)

abbrev Coin := S.G → P.KeyCoins
abbrev Column := S.G → P.Key
abbrev Public := S.G → P.RowPub
abbrev Challenge := Public S × Column S

/-- The key test has no access to the coins used for the challenge. -/
abbrev Test := Challenge S → PMF Bool
abbrev View := S.Table → (S.A → Column S) → (S.A → Coin S) → PMF Bool

variable {S} (key : ProbComp P.KeyCoins)

def honest (B : Public S) (r : Coin S) : Column S := fun i => P.pubKey (B i) (r i)

def columns (B : Public S) (A : Finset S.A) (x : S.A → Column S) (r : S.A → Coin S)
    (a : S.A) : Column S := if a ∈ A then honest (S := S) B (r a) else x a

/-- The assumption on a view is an information-flow condition only. -/
def Blind (f : View S) (a : S.A) : Prop :=
  ∀ T K r t, f T K (Function.update r a t) = f T K r

variable [Nonempty P.RowPub]

def challenge (real : Bool) : PMF (Challenge S) :=
  (𝒰 (Public S)).bind fun B =>
    if real then (samplePi key).eval.map fun r => (B,honest (S := S) B r)
    else (𝒰 (Column S)).map fun K => (B,K)

def advantage (f : Test S) : ℝ :=
  |(((challenge key true).bind f) true).toReal - (((challenge key false).bind f) true).toReal|

variable [Nonempty S.Table]

def hybrid (f : View S) (A : Finset S.A) : PMF Bool :=
  (𝒰 S.Table).bind fun T =>
    (𝒰 (S.A → Column S)).bind fun x =>
    (samplePi (ι := S.A) (samplePi (ι := S.G) key)).eval.bind fun r =>
      f T (columns (S := S) (S.matrices.read T) A x r) r

def test (f : View S) (A : Finset S.A) (a : S.A) : Test S :=
  fun C => (𝒰 S.Table).bind fun T =>
    (𝒰 (S.A → Column S)).bind fun x =>
    (samplePi (ι := S.A) (samplePi (ι := S.G) key)).eval.bind fun r =>
      f (S.matrices.write T C.1)
        (Function.update (columns (S := S) C.1 A x r) a C.2) r

theorem test_real (f : View S) (A : Finset S.A) (a : S.A) (hf : Blind f a) :
    (challenge key true).bind (test key f A a) = hybrid key f (insert a A) := by
  simp only [challenge, ↓reduceIte, PMF.bind_bind, PMF.bind_map, Function.comp_def, test, hybrid]
  conv => rhs; rw [Slice.sample S.matrices, PMF.bind_comm]
  simp only [Slice.read_write]
  refine congrArg _ (funext fun B => ?_)
  rw [bind_comm_two]
  refine congrArg _ (funext fun T => congrArg _ (funext fun x => ?_))
  conv => rhs; rw [samplePi_resample _ a]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun r => congrArg _ (funext fun t => ?_))
  rw [hf]
  have hc : columns (S := S) B (insert a A) x (Function.update r a t) =
      Function.update (columns (S := S) B A x r) a (honest (S := S) B t) := by
    funext i
    by_cases h : i = a
    · subst i; simp [columns]
    · simp [columns,h]
  rw [hc]

theorem test_uniform (f : View S) (A : Finset S.A) (a : S.A) (ha : a ∉ A) :
    (challenge key false).bind (test key f A a) = hybrid key f A := by
  simp only [challenge, Bool.false_eq_true, ↓reduceIte, PMF.bind_bind, PMF.bind_map,
    Function.comp_def, test, hybrid]
  conv => rhs; rw [Slice.sample S.matrices, PMF.bind_comm]
  simp only [Slice.read_write]
  refine congrArg _ (funext fun B => ?_)
  rw [bind_comm_two]
  refine congrArg _ (funext fun T => ?_)
  conv => rhs; rw [uniform_resample a]
  refine congrArg _ (funext fun x => congrArg _ (funext fun v =>
    congrArg _ (funext fun r => ?_)))
  have hc : columns (S := S) B A (Function.update x a v) r =
      Function.update (columns (S := S) B A x r) a v := by
    funext i
    by_cases h : i = a
    · subst i; simp [columns,ha]
    · simp [columns,h]
  rw [hc]

theorem step (f : View S) (A : Finset S.A) (a : S.A) (ha : a ∉ A) (hf : Blind f a) :
    |(hybrid key f (insert a A) true).toReal - (hybrid key f A true).toReal| =
      advantage key (test key f A a) := by
  rw [advantage, test_real key f A a hf, test_uniform key f A a ha]

end Switch
end QromOT.BatchOT.Grouped.Shape
