import QromOT.Grouped.BindSwap

/-! # The packet write in the actual receiver game -/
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

theorem avg_le {N : Type} [Fintype N] [Nonempty N] {u v : N → ℝ} {d : ℝ}
    (h : ∀ n, |u n - v n| ≤ d) : |(𝔼 n, u n) - (𝔼 n, v n)| ≤ d := by
  rw [← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun n _ => h n)

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

variable [Nonempty P.Salt] (s : S.Sender) {Q : ℕ}
  (hq : OracleComp.IsCostBounded (E.count W) Y Q)

def initialScore (T : S.Table) :=
  𝔼 n, score sid E Y ρ g (fun _ => T) (actual T {s with salt := n})

def programmedScore (T : S.Table) :=
  𝔼 h, 𝔼 n, setupScore sid E Y ρ g T {s with salt := n} h (raw T {s with salt := n})

include hq in
theorem local_digest (T : S.Table) :
    |(𝔼 B, initialScore sid E Y ρ g s (replaceBind T B)) -
     (𝔼 B, programmedScore sid E Y ρ g s (replaceBind T B))| ≤
       2 * (Q * 2 / √(Fintype.card P.Salt)) := by
  let m := 𝔼 B, 𝔼 n, score sid E Y ρ g (switch (blank T B n) (fun _ => replaceBind T B))
    (actual (replaceBind T B) {s with salt := n})
  rw [two_mul]
  refine (abs_sub_le _ m _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    refine avg_le fun B => ?_
    unfold initialScore
    rw [constant]
    exact key_loss sid E Y ρ g hq (fun n => actual (replaceBind T B) {s with salt := n})
      (blank T B) (replaceBind T B) (fun _ _ => replaceBind T B)
      (slice S) (unique_slice S) (off_slice T B)
  · have hm : m = 𝔼 B, 𝔼 h, 𝔼 n, score sid E Y ρ g
        (switch (blank T B n) (installed (replaceBind T B) h (raw T {s with salt := n})))
        (normal T {s with salt := n} h (raw T {s with salt := n})) := by
      unfold m
      rw [expect_comm]
      refine Eq.trans (expect_congr rfl fun n _ => bind_swap sid E Y ρ g T {s with salt := n}) ?_
      rw [expect_comm]
      exact expect_congr rfl fun _ _ => expect_comm ..
    rw [hm]
    refine avg_le fun B => avg_le fun h => ?_
    exact key_loss sid E Y ρ g hq (fun n => normal T {s with salt := n} h (raw T {s with salt := n}))
      (blank T B) (replaceBind T B)
      (fun n => installed (replaceBind T B) h (raw T {s with salt := n}))
      (slice S) (unique_slice S) (off_slice T B)

include hq in
theorem digest [∀ z, Nonempty (S.Value z)] :
    |(𝔼 T, initialScore sid E Y ρ g s T) -
      (𝔼 T, programmedScore sid E Y ρ g s T)| ≤ 2 * (Q * 2 / √(Fintype.card P.Salt)) := by
  rw [fresh_bind (initialScore sid E Y ρ g s),fresh_bind (programmedScore sid E Y ρ g s)]
  exact avg_le (local_digest sid E Y ρ g s hq)

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
