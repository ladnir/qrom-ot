import QromOT.Grouped.SlotGate
/-! # An independent check bit per actual check, even with adaptive keys -/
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


variable (T : S.Table) (s : S.Sender) (h : BitVec P.wb)
    (p : Hidden.Masks P)

def tagProjection (k : S.First) : Slice (fun _ : Hidden.Checks P => ZMod 2) P.Check (ZMod 2) where
  cell := ⟨fun i => (s.salt,preview T k h,i),by simp [Function.Injective]⟩
  code _ := Equiv.refl _

theorem bank_uniform (k : S.First) (f : (P.Check → ZMod 2) → ℝ) :
    (𝔼 w, f (bank T s h w k)) = 𝔼 y, f y := by
  have he := Slice.resample (tagProjection T s h k) (fun _ y => f y)
  rw [expect_const univ_nonempty] at he
  exact he

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)


def idealScore :=
  𝔼 y, score sid E Y ρ g (ordinary T s h) (masked T s h y p)

theorem tags_ideal [Nonempty S.First] :
    (𝔼 w, tagScore T s h w p sid E Y ρ g) = idealScore T s h p sid E Y ρ g := by
  simp only [tagScore,idealScore,score_sum sid E Y ρ g keyOf,expect_sum_comm]
  refine sum_congr rfl fun j _ => ?_
  let f (y : P.Check → ZMod 2) :=
    part sid E Y ρ g keyOf j (ordinary T s h) (masked T s h y p)
  refine Eq.trans ?_ (bank_uniform T s h (pick j) f)
  refine expect_congr rfl fun w _ => ?_
  apply switch_eq
  rintro k rfl
  exact ⟨rfl,rfl,rfl⟩

theorem tag_bound [Nonempty S.First] [Nonempty S.Table] [Nonempty (Odd P)] {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q) :
    |(𝔼 d, 𝔼 U, outputScore U s h d sid E Y ρ g false (some p)) -
     (𝔼 U, idealScore U s h p sid E Y ρ g)| ≤ Q * 2 / √(Fintype.card (Odd P)) := by
  have he :
      (𝔼 d, 𝔼 U, outputScore U s h d sid E Y ρ g false (some p)) =
      𝔼 U, 𝔼 w, 𝔼 d, outputScore (Hidden.embedded U s.base d w) s h d sid E Y ρ g false (some p) := by
    refine Eq.trans (expect_congr rfl fun d _ => Hidden.tags_mean s.base d
      (fun U => outputScore U s h d sid E Y ρ g false (some p))) ?_
    rw [expect_comm]
    exact expect_congr rfl fun _ _ => expect_comm ..
  rw [he]
  refine avg_le fun U => ?_
  rw [← tags_ideal]
  exact avg_le fun w => slots_bound U s h w p sid E Y ρ g hq

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
