import QromOT.Grouped.PrivateReply
import QromOT.Grouped.OutputMean
/-! # From cancellation to ideal selected messages -/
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

theorem interchange {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, f a b c d) = 𝔼 c, 𝔼 d, 𝔼 a, 𝔼 b, f a b c d := by
  have he := expect_comm (s := (univ : Finset (A × B))) (t := (univ : Finset (C × D)))
    (f := fun x y => f x.1 x.2 y.1 y.2)
  simp only [expect_prod] at he
  exact he

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

variable (s : S.Sender) (h : BitVec P.wb)
    [Nonempty S.First] [Nonempty S.Table] [Nonempty (Odd P)] [Nonempty P.OutSalt]

def slotError (P : Params) (Q : ℕ) :=
  2 * (Q * 2 / √(Fintype.card P.OutSalt)) + Q * 2 / √(Fintype.card (Odd P))

def plainSplit :=
  𝔼 d, 𝔼 T, 𝔼 n, bodyScore sid E Y ρ g {s with difference := d, finalSalt := n} h T true

def finalScore :=
  𝔼 p, 𝔼 n, 𝔼 T, idealScore T {s with finalSalt := n} h p sid E Y ρ g

theorem slot_loss {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) :
    |plainSplit sid E Y ρ g s h - finalScore sid E Y ρ g s h| ≤ slotError P Q := by
  let a := fun d U n => score sid E Y ρ g (ordinary U {s with finalSalt := n} h)
      (literal U {s with finalSalt := n} h d)
  have ha : plainSplit sid E Y ρ g s h = 𝔼 d, 𝔼 U, 𝔼 n, a d U n := by
    unfold plainSplit
    rw [expect_comm,expect_comm (f := fun d U => 𝔼 n, a d U n)]
    refine expect_congr rfl fun U _ => ?_
    rw [expect_comm,expect_comm (f := fun d n => a d U n)]
    exact expect_congr rfl fun n _ => difference_swap U {s with finalSalt := n} h sid E Y ρ g
  rw [ha]
  let m := fun d U p n =>
    outputScore U {s with finalSalt := n} h d sid E Y ρ g false (some p)
  refine (abs_sub_le _ (𝔼 d, 𝔼 U, 𝔼 p, 𝔼 n, m d U p n) _).trans
    (add_le_add (avg_le fun d => output_bound s h d sid E Y ρ g hq) ?_)
  rw [interchange m]
  exact avg_le fun p => avg_le fun n => tag_bound {s with finalSalt := n} h p sid E Y ρ g hq

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
