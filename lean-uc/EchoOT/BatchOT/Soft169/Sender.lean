import EchoOT.BatchOT.Soft169.Instance
import EchoOT.BatchOTq.Sender.Case.Final
import EchoOT.BatchOTq.Final.Batch169.Hyps

/-!
# The corrupt-sender simulation for the compact profile

The Gaussian class solver, zero-difference event, separating code, and
rank-loss experiment depend only on the binary protocol. The profile therefore
inherits their reference bounds exactly; the remaining computational term
is the key game for the new modulus and error law.
-/

noncomputable section

namespace EchoOT.BatchOT.Soft169.Sender

open EchoOT.BatchOTq Cslib CorruptSender
open EchoOT.BatchOTq.Final.Batch169 (zeroBound169 sepBound169 rankBound169)
open EchoOT.BatchOT.CorruptSender.Batch169 (gaussSolver gaussSolver_correct)

variable (encode : Label → Word) (decode : (Fin 317 → ℤ) → Label)

def config : SimConfig (batchWith encode decode) where
  rows := List.finRange 169
  checks := List.finRange 1989
  solve := gaussSolver
  keyMuls := 6

theorem cfg_solver : (config encode decode).solve.Correct := by
  dsimp only [config]
  exact fun _ _ _ => ⟨fun _ h => CorruptSender.Batch169.finSolver_sound h,
    fun h => CorruptSender.Batch169.finSolver_complete h⟩

/-- The quantum corrupt-sender case, with a reduction to the 169-key game
of this instance, at its actual oracle budgets. -/
theorem sender_case :
    let P := batchWith encode decode
    let encS : ProbComp P.EncCoins := ProbComp.uniform EncCoins
    let keyS : ProbComp P.KeyCoins := ProbComp.uniform KeyCoins
    let cfg := config encode decode
    BatchOTq.Sender.SenderCase P encS keyS (fun _ => BatchOTq.Sender.SimS.simS P keyS cfg)
      (fun _ => BatchOTq.Sender.Key.R0 P keyS cfg)
      (BatchOTq.Sender.Case.senderBound P (169 / 2^271)
        ((Nat.choose (2^169) 2 : ℝ) * 7^1985 / 8^1985) (1 / 2^41)) := by
  apply BatchOTq.Sender.Case.senderCase
  · exact fun x => funext fun i => zmod2_add_self (x i)
  · intro i
    change i ∈ List.finRange 169
    exact List.mem_finRange i
  · exact cfg_solver encode decode
  · exact zeroBound169
  · exact sepBound169
  · exact rankBound169

end EchoOT.BatchOT.Soft169.Sender
