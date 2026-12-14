import QromOT.Efficiency.Passive.InitClose

/-! Comparison of the field samplers with the native controller initializer. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.PassiveQPTInit

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedProfile
open SimQPT
open HonestQPTFrame (FieldWidths)
open HonestQPTState (TapeFields)
open CertifiedFixedCodec (HonestFields)
open Turing.MultiTapeTM
open scoped ENNReal NNReal

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {Sid : Type} [Session Sid] [DecidableEq Sid]
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] [∀ k, Nonempty (F k).Salt]
  [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (sid : Sid) {tail : ∀ k, BitCode (I.hide k).Tail}

abbrev idealReceiver (k : ℕ) : ProbComp (ReceiverRuntime.Memory (F k)) :=
  receiverDraw (ProbComp.uniform _) (ProbComp.uniform _) (ProbComp.uniform _) (samplePi (I.enc k))
    (ProbComp.uniform _) (ProbComp.uniform _) (ProbComp.uniform _)

abbrev idealSender (k : ℕ) : ProbComp (SenderRuntime.Memory (F k)) :=
  senderDraw (ProbComp.uniform (FirstNonce (F k))) (samplePi (I.key k))

private theorem four (C : Finset (Fin 2)) : C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ :=
  (show ∀ C : Finset (Fin 2), C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ by decide) C

set_option maxHeartbeats 2000000 in
theorem ideal_init (k j : ℕ) (C : Finset (Fin 2)) :
    ((controller I sid k).machine j C).init =
      simulatorInit I sid (fun k => passiveCoins (I.enc k) (I.hide k)) (idealSender I) (idealReceiver I) k j C := by
  rcases four C with rfl | rfl | rfl | rfl
  · change _ = id <$> _
    rw [id_map]
    rfl
  · change _ = id <$> (id <$> _)
    rw [id_map,id_map]
    rfl
  · change ((AuthenticatedReceiver.core sid (I.enc k)).machine j {1}).init = id <$> (id <$> _)
    rw [receiver_init_eq,id_map,id_map]
  · change _ = id <$> _
    rw [id_map]
    rfl

def totalError (w : FieldWidths F D T) (sc : HonestFields (T := T) (D := D) (tail := tail) I.enc I.key) (k : ℕ) :
    ℝ≥0∞ := passiveError w sc k + senderError w sc k + receiverError w sc k

private theorem initAt_close {P : Params} {H : RowHiding P} (C : Finset (Fin 2))
    {p p' : ProbComp (PassiveCoins H)} {s s' : ProbComp (SenderRuntime.Memory P)}
    {r r' : ProbComp (ReceiverRuntime.Memory P)} {e f g : ℝ≥0∞}
    (hp : CloseTo p.eval p'.eval e) (hs : CloseTo s.eval s'.eval f) (hr : CloseTo r.eval r'.eval g) :
    CloseTo (initAt p s r C).eval (initAt p' s' r' C).eval (e + f + g) := by
  unfold initAt
  split
  · simp only [ProbComp.eval_map]
    exact (hp.map _).mono (le_self_add.trans le_self_add)
  · split
    · simp only [ProbComp.eval_map]
      exact (hs.map _).mono (le_add_self.trans le_self_add)
    · split
      · simp only [ProbComp.eval_map]
        exact (hr.map _).mono le_add_self
      · exact (CloseTo.refl _).mono bot_le
set_option maxHeartbeats 1900000 in
theorem simulator_close (w : FieldWidths F D T) (sc : HonestFields (T := T) (D := D) (tail := tail) I.enc I.key)
    (k j : ℕ) (C : Finset (Fin 2)) :
    CloseTo ((controller I sid k).machine j C).init.eval (simulatorTape I sid w sc k j C).eval (totalError I w sc k) := by
  rw [ideal_init]
  unfold simulatorTape simulatorInit
  simp only [ProbComp.eval_map]
  exact (initAt_close C (passive_close w sc k) (sender_close w sc k) (receiver_close w sc k)).map _

end QromOT.BatchOT.Global.PassiveQPTInit
