import QromOT.Grouped.PublicTest
/-! # Endpoint laws and the actual decryption and format error -/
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
variable [Nonempty (Odd P)] [Nonempty P.Offset] [Nonempty P.Salt]
    [Nonempty P.OutSalt] [Nonempty S.codec.Random] (enc : ProbComp P.EncCoins)
variable [∀ x, Nonempty (S.Value x)] [Nonempty S.D] [Nonempty P.OutSeed] (key : ProbComp P.KeyCoins)
variable [LocalCodec S.codec] (fake : Bool)

def endpoint (T : S.Table) (s : S.Sender) (r : S.Receiver) :=
  if fake then dummy T r s sid E Y ρ B else actual T r s sid E Y ρ B

/-- Probability under the honest tapes and the actual random functions.
A single bad decryption or a rejected format suffices. -/
def decodingError (S : Shape P) [Nonempty S.Table] [Nonempty S.codec.Random] :=
  average (𝒰 S.Table) fun T => average (S.receiverCoins key).eval fun r =>
    mean enc fun s => if Correct T r s then (0:ℝ) else 1

omit [Nonempty S.D] in
theorem decoded (ok : E.allowed sid ∅ Y) :
    |(batch enc key (endpoint sid E Y ρ B fake) true).toReal -
      (batch enc key (readBook sid E Y ρ B fake) true).toReal| ≤ decodingError enc key S := by
  unfold batch decodingError mean
  refine bind_gap _ _ _ _ fun T => bind_gap _ _ _ _ fun r => bind_gap _ _ _ _ fun s => ?_
  by_cases hc : Correct T r s
  · have eq : endpoint sid E Y ρ B fake T s r = readBook sid E Y ρ B fake T s r := by
      cases fake
      · exact actual_eq T r s sid hc E Y ρ B ok
      · exact dummy_eq T r s sid hc E Y ρ B ok
    rw [eq,sub_self,abs_zero,ite_eq_left hc]
  · rw [ite_eq_right hc]
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (true_le _),
       (sub_le_self _ ENNReal.toReal_nonneg).trans (true_le _)⟩

variable [Fintype Sid]

omit [Nonempty S.D] in
theorem setup_real :
    E.realGame sid enc key ∅ Y ρ =
      (𝒰 (Base S Sid)).bind fun B => batch enc key (endpoint sid E Y ρ B false) := by
  unfold realGame play
  rw [PMF.bind_bind,setup_law sid E]
  simp only [draw,ProbComp.eval_bind,ProbComp.eval_pure,PMF.bind_map,PMF.bind_bind,
    PMF.pure_bind,Function.comp_def,batch,endpoint,actual,play,Bool.false_eq_true,↓reduceIte]

theorem setup_ideal :
    E.idealGame sid enc key ∅ Y ρ =
      (𝒰 (Base S Sid)).bind fun B => batch enc key (endpoint sid E Y ρ B true) := by
  unfold idealGame play
  rw [ite_eq_left rfl,PMF.bind_bind,setup_law sid E]
  simp only [draw,ProbComp.eval_bind,ProbComp.eval_pure,PMF.bind_map,PMF.bind_bind,
    PMF.pure_bind,Function.comp_def,batch,endpoint,dummy,play,↓reduceIte]

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
