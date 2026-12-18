import QromOT.Grouped.SlotBound
import CslibFrontier.Probability.Product

/-! # Sampling the codec randomness by a uniform vector of seeds -/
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
open QromOT.BatchOTq.Receiver.Rows
open Hidden (Odd Masks Noise)


def SeedLaw (S : Shape P) [Disclosure S.codec] :=
  ∀ f : (S.G → S.A → S.codec.Random) → ℝ,
    (𝔼 y, f y) = 𝔼 z : S.Seeds, f (fun i a => Disclosure.coins (c := S.codec) (z (i,a)))

theorem direct_seed [Disclosure S.codec] [Subsingleton S.codec.Random] : SeedLaw S := by
  intro f
  let y : S.G → S.A → S.codec.Random := fun _ _ => Disclosure.coins (c := S.codec) 0
  have e : f = fun _ => f y := funext fun _ => congrArg f (Subsingleton.elim _ _)
  let : Nonempty (S.G → S.A → S.codec.Random) := ⟨y⟩
  rw [e,expect_const univ_nonempty,expect_const univ_nonempty]

theorem bijective_seed [Disclosure S.codec]
    (hc : Function.Bijective (Disclosure.coins (c := S.codec))) : SeedLaw S := by
  intro f
  let e : S.Seeds ≃ (S.G → S.A → S.codec.Random) :=
    (Equiv.arrowCongr (Equiv.refl _) (Equiv.ofBijective _ hc)).trans (Equiv.curry _ _ _)
  exact (Fintype.expect_equiv e _ _ (fun _ => rfl)).symm

theorem coins_projection (S : Shape P) (H : RowHiding P) (enc : ProbComp P.EncCoins) :
    (sample S H enc).map (fun w i => (w i).1) =
      (samplePi (ι := S.G × S.H) enc).eval := by
  have law {A : Type} [Finite A] (p : ProbComp A) :
      (samplePi (ι := S.G × S.H) p).eval = pi (fun _ => p.eval) := by
    ext x
    rw [Receiver.Rows.samplePi_eval,pi_apply]
  unfold sample
  rw [law,law,← pi_map (fun _ : S.G × S.H => (tailCoins H enc).eval) (fun _ => Prod.fst)]
  simp only [tailCoins,ProbComp.eval_bind,ProbComp.eval_pure,PMF.map_bind,
    PMF.pure_map,PMF.bind_const,PMF.bind_pure]

theorem point_average {X : Type} [Fintype X] (x : X) (f : X → ℝ) :
    average (PMF.pure x) f = f x := by
  simp [average,PMF.pure_apply,apply_ite ENNReal.toReal,ite_mul]

variable [Nonempty (Odd P)] [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty P.Offset]
  [Nonempty S.codec.Random] (enc : ProbComp P.EncCoins)

def mean (f : S.Sender → ℝ) := average (S.senderCoins enc).eval f

theorem mean_eq (f : S.Sender → ℝ) :
    mean enc f = 𝔼 r, 𝔼 d, 𝔼 n, 𝔼 D, average (samplePi (ι := S.G × S.H) enc).eval
      fun y => 𝔼 z, 𝔼 l, f ⟨r,d,n,D,Function.curry y,z,l⟩ := by
  simp only [mean,senderCoins,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,
    average_bind,average_uniform,point_average]

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
