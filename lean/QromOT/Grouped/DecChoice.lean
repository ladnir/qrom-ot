import QromOT.Grouped.SelectedHead
/-! # Distribution of the unused sibling and the selected public key -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 600000
variable {P : Params} {S : Shape P}

namespace Decoding
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

open PublicRun (Correct)
open QromOT.BatchOTq.Receiver.Rows
open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript (mean across)

variable [Nonempty S.Table] [Nonempty S.D] (D : P.Sound) (hf : Formats P)
    (s : S.Sender) (r : S.Receiver)

include D hf in
omit [Nonempty S.Table] in
theorem key_packet :
    (𝔼 T, 𝔼 z, 𝔼 l, bad T s {r with z,l}) = 𝔼 T, 𝔼 K, event T s r.choice K r.key := by
  rw [first_law r D.pad_two (fun U _ w => bad U s w)]
  simp only [bad_eq _ _ _ _ _ _ D.pad_two hf,expect_const univ_nonempty]

variable [Nonempty P.OutSeed] (key : ProbComp P.KeyCoins)

def outer (b : S.G → S.A) :=
  𝔼 T, 𝔼 K, average (samplePi key).eval (event T s b K)

include D hf in
theorem outer_exact :
    (𝔼 T, average (S.receiverCoins key).eval (bad T s)) =
      𝔼 b, outer s key b := by
  have : Nonempty S.A := ⟨S.bits.symm 0⟩
  simp only [receiverCoins,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,
    average_bind,Transcript.point_average,average_uniform]
  rw [expect_comm]
  refine expect_congr rfl fun b _ => ?_
  unfold outer
  simp only [across]
  refine congrArg _ (funext fun y => ?_)
  let v : P.OutSeed := Classical.ofNonempty
  have eq (T : S.Table) (z l) (u : P.OutSeed) :
      bad T s ⟨b,y,z,l,u⟩ = bad T s ⟨b,y,z,l,v⟩ := rfl
  have he (T : S.Table) (z l) :
      (𝔼 u, bad T s ⟨b,y,z,l,u⟩) = bad T s ⟨b,y,z,l,v⟩ :=
    (expect_congr rfl fun u _ => eq T z l u).trans (expect_const univ_nonempty _)
  simp only [he]
  exact key_packet D hf s ⟨b,y,0,0,v⟩

end Decoding
end QromOT.BatchOT.Grouped.Shape.Encoding
