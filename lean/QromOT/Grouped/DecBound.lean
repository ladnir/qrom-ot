import QromOT.Grouped.DecProject
/-! # The original batch failure bound covers the selected heads -/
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


variable (D : P.Sound) (s : S.Sender) (b : S.G → S.A) (K : S.Keys)
  (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)
  (he : enc.eval = P.encLaw) (hk : key.eval = P.keyLaw)
  [Nonempty P.RowPub] [Nonempty P.SharedPub] [Nonempty S.Table] [Nonempty S.I]

def embed (S : Shape P) [Nonempty S.I] : S.G ↪ P.Row where
  toFun i := S.coord (i,Classical.ofNonempty)
  inj' := fun _ _ h => (Prod.mk.inj (S.coord.injective h)).1

include he hk in
theorem at_matrix :
    (𝔼 T, atSetup T s b K enc key) ≤ D.decFail := by
  rw [random_matrix (fun T => atSetup T s b K enc key)]
  refine expect_le univ_nonempty fun T _ => ?_
  simp only [matrix_law,sampled,he,hk]
  refine le_trans ?_ (smaller D (side b) (messages T s b) (sibling b K) (embed S))
  refine expect_le_expect fun A _ => expect_le_expect fun U _ => ?_
  rw [Transcript.offsets_pair]
  refine expect_le_expect fun u _ => expect_le_expect fun v _ => average_mono _ fun y => ?_
  exact (project P.encLaw (show Function.Injective (head b) from fun _ _ h =>
    (Prod.mk.inj h).1) _).symm.le

include he hk in
theorem averaged :
    (𝔼 D, average (samplePi enc).eval fun x => outer (tapes s D x) key b) ≤ D.decFail := by
  have e : (𝔼 K, 𝔼 T, atSetup T s b K enc key) =
      𝔼 D, average (samplePi enc).eval fun x => outer (tapes s D x) key b := by
    unfold atSetup outer
    rw [expect_comm]
    conv_lhs =>
      arg 2
      ext T
      rw [expect_comm]
    rw [expect_comm]
    refine expect_congr rfl fun o _ => ?_
    simp only [across]
    exact average_comm ..
  rw [← e]
  exact expect_le univ_nonempty fun K _ => at_matrix D s b K enc key he hk

end Decoding
end QromOT.BatchOT.Grouped.Shape.Encoding
