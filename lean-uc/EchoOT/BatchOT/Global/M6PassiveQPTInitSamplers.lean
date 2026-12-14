import EchoOT.BatchOT.Global.M6PassiveQPTInitAccuracy
import EchoOT.BatchOT.Global.M6HonestQPTSeedBridgeSampled
import EchoOT.BatchOT.Global.M6ExplicitError

/-! Concrete simulator draw and statistical witness for global composition. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6PassiveQPTInit

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact Receiver.Rows M6NetworkCodecs M6Profile
open M6SimQPT
open M6HonestQPTFrame (FieldWidths)
open M6HonestQPTState (TapeFields)
open M6HonestQPTFamily (Data)
open M6FixedCodec (HonestFields)
open scoped ENNReal NNReal

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {Sid : Type} [Session Sid] [DecidableEq Sid]
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] [∀ k, Nonempty (F k).Salt]
  [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (sid : Sid) {tail : ∀ k, BitCode (I.hide k).Tail}
  (w : FieldWidths F D T) (sc : HonestFields (T := T) (D := D) (tail := tail) I.enc I.key)

omit [∀ k, Nonempty (F k).Table] in
theorem totalError_bound (a : ScalarAccuracy sc) (k : ℕ) :
    totalError I w sc k ≤ simError sc a k := by
  have h : totalError I w sc k = primitiveError w sc k + (passiveNonce w sc).error k := by
    unfold totalError passiveError senderError receiverError primitiveError
    ac_rfl
  rw [h]
  exact primitiveError_bound sc w a k

theorem simulator_close_finite (a : ScalarAccuracy sc) (k j : ℕ) (C : Finset (Fin 2)) :
    CloseTo ((controller I sid k).machine j C).init.eval
      (simulatorTape I sid w sc k j C).eval (simError sc a k) :=
  (simulator_close I sid w sc k j C).mono (totalError_bound I w sc a k)

def samplers (a : ScalarAccuracy sc) (B : Data F) (b : Tapes I B) : Samplers I sid where
  honest k j C := (M6HonestQPTInit.protocol sid (I.enc k) (I.key k) (B.sendDraw k) (B.recvDraw k) j C).init
  simulator := simulatorTape I sid w sc
  realError k := b.εS k + b.εR k
  simError := simError sc a
  negligibleReal := b.smallS.add b.smallR
  negligibleSim := simError_negligible sc w a
  honestClose k C := by
    have h := M6HonestQPTSeedBridge.init_shift sid (I.enc k) (I.key k) (B.seed k) (B.table k)
      (B.sendDraw k) (B.recvDraw k) (b.send k) (b.recv k) k C
    obtain ⟨d,hd,hc⟩ := h
    cases hd
    exact hc
  simClose k C := simulator_close_finite I sid w sc a k k C

theorem samplers_init_ppt (W : WidthFields F T D I.hide tail) (a : ScalarAccuracy sc) (B : Data F) (b : Tapes I B)
    (fallback : ∀ k C, NativeState I sid k C) :
    InitPPT I D sid T tail (samplers I sid w sc a B b) fallback :=
  init_ppt I sid w W sc (samplers I sid w sc a B b) fallback rfl

end EchoOT.BatchOT.Global.M6PassiveQPTInit
