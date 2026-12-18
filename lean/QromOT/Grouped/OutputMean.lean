import QromOT.Grouped.OutputSwap
/-! # Hiding the unselected payload with a late, adaptively chosen correction -/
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


variable (T : S.Table) (s : S.Sender) (h : BitVec P.wb) (δ : Odd P)
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)


def outputPart (j : Option (P.Pairs × Correction P)) (p : Option (Hidden.Masks P)) :=
  part sid E Y ρ g lastOf j (outputView T s h δ true p) (outputStrategy T s h δ p)

theorem no_output (p : Hidden.Masks P) :
    outputPart T s h δ sid E Y ρ g none none =
    outputPart T s h δ sid E Y ρ g none (some p) := by
  apply part_eq sid E Y ρ g lastOf (fun _ _ hp => hp.last)
  · intro x hx
    unfold outputView outputTable
    rw [hx.elim id id]
  · rintro ⟨_|_|_,_⟩ hx <;> first | rfl | simp [lastOf] at hx

theorem output_eq :
    (𝔼 U, outputScore U s h δ sid E Y ρ g true none) =
      𝔼 U, 𝔼 p, outputScore U s h δ sid E Y ρ g true (some p) := by
  simp only [outputScore,score_sum sid E Y ρ g lastOf,expect_sum_comm]
  refine sum_congr rfl fun j _ => ?_
  change (𝔼 U, outputPart U s h δ sid E Y ρ g j none) =
      𝔼 U, 𝔼 p, outputPart U s h δ sid E Y ρ g j (some p)
  cases j with
  | none =>
    simp_rw [← no_output, expect_const univ_nonempty]
  | some a =>
    rcases a with ⟨M,u⟩
    rw [Hidden.output_mean s δ u M]
    exact expect_congr rfl fun B _ => expect_congr rfl fun p _ =>
      swap_at B s h δ M u p sid E Y ρ g

theorem output_none :
    outputScore T s h δ sid E Y ρ g false none =
      score sid E Y ρ g (ordinary T s h) (literal T s h δ) := by
  have hv : outputView T s h δ false none = ordinary T s h := by
    funext x
    unfold outputView outputTable
    cases lastOf x <;> rfl
  unfold outputScore
  rw [hv]
  rfl

theorem output_bound [Nonempty S.Table] [Nonempty P.OutSalt] {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q) :
    |(𝔼 U, 𝔼 n, score sid E Y ρ g (ordinary U {s with finalSalt := n} h)
      (literal U {s with finalSalt := n} h δ)) -
      (𝔼 U, 𝔼 p, 𝔼 n, outputScore U {s with finalSalt := n} h δ sid E Y ρ g false (some p))| ≤
      2 * (Q * 2 / √(Fintype.card P.OutSalt)) := by
  let m := 𝔼 U, 𝔼 n, outputScore U {s with finalSalt := n} h δ sid E Y ρ g true none
  have hm : m = 𝔼 U, 𝔼 p, 𝔼 n, outputScore U {s with finalSalt := n} h δ sid E Y ρ g true (some p) := by
    unfold m
    rw [expect_comm]
    refine Eq.trans (expect_congr rfl fun n _ => output_eq {s with finalSalt := n} h δ sid E Y ρ g) ?_
    rw [expect_comm]
    exact expect_congr rfl fun _ _ => expect_comm ..
  rw [two_mul]
  refine (abs_sub_le _ m _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    refine avg_le fun U => ?_
    have he := output_cost U s h δ sid E Y ρ g hq none
    simp only [output_none] at he
    exact he
  · rw [hm]
    exact avg_le fun U => avg_le fun p => output_cost U s h δ sid E Y ρ g hq (some p)

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
