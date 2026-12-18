import QromOT.Grouped.PublicSender
/-! # The real first packet versus a uniform one -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 340000
variable {P : Params} {S : Shape P}

namespace PublicRun
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

open Hidden (Odd Noise Masks)
open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript (CoreSame avg_le)
open QromOT.BatchOTq.Receiver.Rows
open PadSwap (swap realView fakeView)
open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript (padSet pad_disjoint set_off toggle)
open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript (joint resample aux mean across move_joint)

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (B : Base S Sid)
variable (s : S.Sender) (b : S.G → S.A) (v : P.OutSeed) (fake : Bool)

def observeBook (T : S.Table) (k : S.First) :=
  showBook T sid E Y ρ B (mode fake (story T s k b v))

variable [Nonempty S.Table] [Nonempty S.D]

theorem uniform_book :
    (Switch.uniform (observeBook sid E Y ρ B s b v fake) true).toReal =
      𝔼 k, 𝔼 T, value sid E Y ρ B T (mode fake (story T s k b v)) := by
  simp only [Switch.uniform,Checkpoint.mean_draw]
  have e (k : S.First) := fresh_program k (fun T => value sid E Y ρ B T (mode fake (story T s k b v)))
  simp_rw [e]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun T _ => ?_
  conv_rhs => rw [expect_comm]
  rfl

omit [Nonempty S.Table] [Nonempty S.D] in
theorem choice_law {d : ℕ} (M : OutputSpec P d) (T : S.Table) (k : S.First) :
    (𝔼 b, value sid E Y ρ B T (mode fake (story T s k b v))) =
      𝔼 b : S.G → S.A, sent sid E Y ρ B k s (v,linear v b) (data P fake) T :=
  remove_choice sid E Y ρ B M T s k v (respond T s k).1
    ⟨(respond T s k).2, odd T s (hash T k (body T s k s.difference.val))⟩ fake

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
