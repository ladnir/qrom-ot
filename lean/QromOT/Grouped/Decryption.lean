import QromOT.Grouped.DecBound
import QromOT.Grouped.Instances

/-! # Bounding the actual honest error by the original row guarantee

The two ciphertexts of a four-way group may share a matrix. Only one
head per group is decrypted, and the injection selecting those heads
preserves the independent coin law. The batch bound incurs no union factor.
-/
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

open PublicRun (Correct decodingError)
open QromOT.BatchOTq.Receiver.Rows
open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript (mean across)

open Hidden (Odd)
variable [Nonempty (Odd P)] [Nonempty P.Offset] [Nonempty P.Salt]
    [Nonempty P.OutSalt] [Nonempty S.codec.Random] (enc : ProbComp P.EncCoins)
variable [Nonempty P.RowPub] [Nonempty P.SharedPub] [Nonempty S.Table] [Nonempty S.I]
  (key : ProbComp P.KeyCoins) (he : enc.eval = P.encLaw) (hk : key.eval = P.keyLaw)
  (D : P.Sound)

include he hk in
theorem over_tape (b : S.G → S.A) :
    mean enc (fun s => outer s key b) ≤ D.decFail := by
  rw [Transcript.mean_eq]
  refine expect_le univ_nonempty fun r _ => expect_le univ_nonempty fun a _ =>
    expect_le univ_nonempty fun n _ => ?_
  simp only [← across]
  rw [expect_comm]
  refine expect_le univ_nonempty fun z _ => ?_
  rw [expect_comm]
  refine expect_le univ_nonempty fun l _ => ?_
  let x := (samplePi (ι := S.G × S.H) enc).eval.support_nonempty.choose
  exact averaged D ⟨r,a,n,Classical.ofNonempty,Function.curry x,z,l⟩ b enc key he hk

variable [Nonempty S.D] [Nonempty P.OutSeed]
include he hk in
theorem decoding_bound (hf : Formats P) :
    decodingError enc key S ≤ D.decFail := by
  have : Nonempty S.A := ⟨S.bits.symm 0⟩
  have eq : decodingError enc key S =
      𝔼 b : S.G → S.A, mean enc (fun s => outer s key b) := by
    change average (𝒰 S.Table) (fun T => average (S.receiverCoins key).eval
      (fun r => mean enc (fun s => bad T s r))) = _
    unfold mean
    rw [average_uniform,across]
    conv_lhs =>
      arg 2
      ext r
      rw [across]
    rw [average_comm]
    conv_rhs => rw [across]
    refine congrArg _ (funext fun s => ?_)
    rw [← across]
    exact outer_exact D hf s key
  rw [eq]
  exact expect_le univ_nonempty fun b _ => over_tape enc key he hk D b

end Decoding
end QromOT.BatchOT.Grouped.Shape.Encoding
