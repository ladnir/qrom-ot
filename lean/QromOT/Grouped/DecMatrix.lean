import QromOT.Grouped.DecChoice
/-! # Fresh public matrices, independent of the pad cells -/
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

def shared (S : Shape P) : Slice S.Value Unit P.SharedPub where
  cell := ⟨fun _ => ⟨.shared,()⟩,fun _ _ _ => rfl⟩
  code _ := Equiv.refl _

variable (T : S.Table) (A : S.G → P.RowPub) (U : P.SharedPub)
def putMatrices := (shared S).write (S.matrices.write T A) (fun _ => U)

theorem matrix_eq (i : S.G) : putMatrices T A U ⟨.matrix,i⟩ = A i := by
  unfold putMatrices
  rw [Slice.miss _ _ _ (fun _ h => by cases h)]
  exact S.matrices.at_cell _ _ i

theorem shared_eq : putMatrices T A U ⟨.shared,()⟩ = U :=
  (shared S).at_cell _ _ ()

theorem matrix_pads : Shape.pad (putMatrices T A U) = Shape.pad T := by
  funext i a z
  unfold Shape.pad putMatrices
  rw [Slice.miss _ _ _ (fun _ h => by cases h),Slice.miss _ _ _ (fun _ h => by cases h)]

theorem random_matrix [Nonempty P.RowPub] [Nonempty P.SharedPub] (f : S.Table → ℝ) :
    (𝔼 T, f T) = 𝔼 T, 𝔼 A, 𝔼 U, f (putMatrices T A U) := by
  rw [Slice.resample (shared S) (fun T _ => f T)]
  rw [Slice.resample S.matrices (fun T _ => 𝔼 v, f ((shared S).write T v))]
  exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
    Fintype.expect_equiv (Equiv.funUnique Unit P.SharedPub) _ _ (fun _ => rfl)

variable (s : S.Sender) (b : S.G → S.A) (K : S.Keys)
    (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)
def tapes (D : ZMod 2 → P.Offset) (x : S.G × S.H → P.EncCoins) :=
  {s with offsets := D,coins := Function.curry x}

def atSetup :=
  𝔼 D, average (samplePi key).eval fun y => average (samplePi enc).eval fun x =>
    event T (tapes s D x) b K y

theorem matrix_law :
    atSetup (putMatrices T A U) s b K enc key =
      𝔼 D, average (samplePi key).eval fun y => average (samplePi enc).eval fun x =>
        failure (P := P) (side b) (messages T s b) (sibling b K) A U D y (x ∘ head b) := by
  have hm (D x) : messages (putMatrices T A U) (tapes s D x) b = messages T s b := by
    funext i a
    unfold messages encode
    rw [matrix_pads]
    rfl
  simp only [atSetup,event,matrix_eq,shared_eq,hm]
  rfl

end Decoding
end QromOT.BatchOT.Grouped.Shape.Encoding
