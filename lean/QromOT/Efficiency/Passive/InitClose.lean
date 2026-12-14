import QromOT.Efficiency.Passive.InitAssemble

/-! Statistical loss of the simulator's independent initialization draws. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.PassiveQPTInit

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedProfile
open SimQPT
open HonestQPTFrame (FieldWidths)
open HonestQPTState (TapeFields rows sendCoins)
open CertifiedFixedCodec (HonestFields)
open Turing.MultiTapeTM ComputableInPolyTime
open scoped ENNReal

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}
  [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] [∀ k, Nonempty (F k).Salt]
  [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  {encS : ∀ k, ProbComp (F k).EncCoins} {keyS : ∀ k, ProbComp (F k).KeyCoins}
  (w : FieldWidths F D T) (sc : HonestFields (T := T) (D := D) (tail := tail) encS keyS)

def passiveError (k : ℕ) : ℝ≥0∞ :=
  (passiveNonce w sc).error k + (sc.seed.error k + (sc.outSeed.error k + ((sendTape w sc).error k +
    ((tailTape w sc).error k + (checkTape (D := D) w).error k))))

def senderError (k : ℕ) : ℝ≥0∞ := (passiveNonce w sc).error k + (senderKeyTape w sc.keygen).error k

def receiverError (k : ℕ) : ℝ≥0∞ :=
  (labelTape w sc).error k + (sc.salt.error k + (sc.offset.error k + (sc.offset.error k + ((encTape w sc).error k +
    ((digestSampler w).error k + ((outputTape w sc).error k + sc.outSalt.error k))))))

theorem passive_close (k : ℕ) :
    CloseTo (passiveCoins (encS k) (H k)).eval (passiveTape w sc k).eval (passiveError w sc k) := by
  simp only [passiveCoins,passiveTape,passiveDraw,passiveError,ProbComp.eval_bind,ProbComp.eval_pure,
    ProbComp.eval_uniform]
  apply ((passiveNonce w sc).close k).bind
  intro n _
  apply (sc.seed.close k).bind
  intro seed _
  apply (sc.outSeed.close k).bind
  intro ab _
  apply ((sendTape w sc).close k).bind
  intro s _
  apply ((tailTape w sc).close k).bind
  intro t _
  exact ((checkTape (D := D) w).close k).bind_left _

theorem sender_close (k : ℕ) :
    CloseTo (senderDraw (ProbComp.uniform (FirstNonce (F k))) (samplePi (keyS k))).eval
      (senderTape w sc k).eval (senderError w sc k) := by
  simp only [senderTape,senderDraw,senderError,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform]
  exact ((passiveNonce w sc).close k).bind fun n _ => ((senderKeyTape w sc.keygen).close k).bind_left _

theorem receiver_close (k : ℕ) :
    CloseTo (receiverDraw (ProbComp.uniform _) (ProbComp.uniform _) (ProbComp.uniform _)
      (samplePi (encS k)) (ProbComp.uniform _) (ProbComp.uniform _) (ProbComp.uniform _)).eval
      (receiverTape w sc k).eval (receiverError w sc k) := by
  unfold receiverTape
  rw [eval_receiverDrawPacked]
  simp only [receiverDraw,receiverError,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform]
  apply ((labelTape w sc).close k).bind
  intro r _
  apply (sc.salt.close k).bind
  intro salt _
  apply (sc.offset.close k).bind
  intro d₀ _
  apply (sc.offset.close k).bind
  intro d₁ _
  apply ((encTape w sc).close k).bind
  intro e _
  apply ((digestSampler w).close k).bind
  intro h _
  apply ((outputTape w sc).close k).bind
  intro o _
  exact (sc.outSalt.close k).bind_left _

end QromOT.BatchOT.Global.PassiveQPTInit
