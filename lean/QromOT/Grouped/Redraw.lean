import QromOT.Grouped.SeedLaw
/-! # Independent blocks of the actual sender tape -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 260000
variable {P : Params} {S : Shape P}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
open QromOT.BatchOTq.Receiver.Rows
open Hidden (Odd Masks Noise)

theorem across {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] (p : PMF Y)
    (f : X → Y → ℝ) :
    (𝔼 x, average p (f x)) = average p (fun y => 𝔼 x, f x y) := by
  simp only [← average_uniform,average_comm (𝒰 X) p f]

variable [Nonempty (Odd P)] [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty P.Offset]
  [Nonempty S.codec.Random] (enc : ProbComp P.EncCoins) (f : S.Sender → ℝ)

theorem redraw_salt :
    mean enc f = mean enc (fun s => 𝔼 n, f {s with salt := n}) := by
  rw [mean_eq,mean_eq]
  simp only [expect_const univ_nonempty]
  refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun _ _ => ?_
  rw [across]
  refine congrArg _ (funext fun _ => ?_)
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm ..

theorem redraw_final :
    mean enc f = mean enc (fun s => 𝔼 d, 𝔼 l, f {s with difference := d,finalSalt := l}) := by
  rw [mean_eq,mean_eq]
  simp only [expect_const univ_nonempty]
  refine expect_congr rfl fun _ _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun _ _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun _ _ => ?_
  rw [across]
  exact congrArg _ (funext fun _ => expect_comm ..)

omit [Nonempty P.Offset] [Nonempty (Odd P)] [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty S.codec.Random] in
theorem move_joint {X : Type} [Fintype X] [Nonempty X] (H : RowHiding P)
    (a : X → (ZMod 2 → P.Offset) → Vector S H → ℝ) :
    (𝔼 x, joint H enc (a x)) = joint H enc (fun D w => 𝔼 x, a x D w) :=
  (joint_comm H enc _).symm

variable [Disclosure S.codec] (H : RowHiding P) (hseed : SeedLaw S)
include hseed in
theorem expanded :
    mean enc f = 𝔼 r, 𝔼 d, 𝔼 n, joint H enc fun D w => 𝔼 z, 𝔼 l,
      f (withSeeds (⟨r,d,n,D,(fun i j => (w (i,j)).1),Classical.ofNonempty,l⟩ : S.Sender) z) := by
  rw [mean_eq]
  simp only [← coins_projection S H enc,average_map,joint]
  refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
    expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
  exact congrArg _ (funext fun _ => hseed _)

include hseed in
theorem redraw_body :
    mean enc f = mean enc (fun s =>
      joint H enc fun D w => 𝔼 r, 𝔼 z, f (withSeeds {(resample H s D w) with base := r} z)) := by
  rw [expanded enc f H hseed,mean_eq]
  simp only [withSeeds,resample,expect_const univ_nonempty,average_const]
  rw [expect_comm]
  refine expect_congr rfl fun _ _ => ?_
  rw [expect_comm]
  refine expect_congr rfl fun _ _ => ?_
  rw [move_joint,move_joint]
  refine expect_congr rfl fun _ _ => congrArg _ (funext fun _ => ?_)
  dsimp only
  conv_rhs => rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm ..

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
