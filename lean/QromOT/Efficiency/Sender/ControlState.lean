import QromOT.Efficiency.Execution.FullBranch
import QromOT.Efficiency.Simulator.Explicit.SenderFirstResult

/-! # Corrupt-sender simulator on packed words -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace QromOT.BatchOT.Global.CertifiedSenderControl

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkPorts CertifiedNetworkCodecs
open HonestQPTFrame HonestQPTState CertifiedPartyUniform SimQPT SimQPTExplicit
open Turing.MultiTapeTM ComputableInPolyTime
open CertifiedFixedCodec.PassiveSchedule (noMessage noMessage_exact)
open CertifiedFixedCodec (word_transfer)

variable {P : Params} {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, RowHiding (F k)} {tl : ∀ k, BitCode (H k).Tail}
  {X : Type} {e : X ↪ Word} {k : X → ℕ} {s : X → Word}

theorem front {Y : Type} (c : BitCode Y) (a : Y) (b : Word) :
    (word c a ++ b).take c.width = word c a := by
  simpa only [length_word] using (List.take_left (l₁ := word c a) (l₂ := b))

theorem rest {Y : Type} (c : BitCode Y) (a : Y) (b : Word) :
    (word c a ++ b).drop c.width = b := by
  simpa only [length_word] using (List.drop_left (l₁ := word c a) (l₂ := b))

theorem grab {Y : Type} (c : BitCode Y) (a : Y) (b : Word) (w : ℕ) :
    ((tag b (word c a) w).drop b.length).take c.width = word c a := by
  rw [tag,List.append_assoc,List.drop_left,front]

theorem grabTag (b z : Word) (w : ℕ) : (tag b z w).take b.length = b := by
  rw [tag,List.append_assoc,List.take_left]

def nonceAt (P : Params) (st : Word) := st.take (nonce P).width
def keysAt (T : TapeFields P) (st : Word) := (st.drop (nonce P).width).take (keyTape P T).width
def afterKeys (T : TapeFields P) (st : Word) := (st.drop (nonce P).width).drop (keyTape P T).width
def phaseAt (T : TapeFields P) (st : Word) := (afterKeys T st).take (senderStage P).width
def mail (T : TapeFields P) (st : Word) := (afterKeys T st).drop (senderStage P).width
def inbox (T : TapeFields P) (D : Fields P) (st : Word) := (mail T st).take (realReply P D).width
def outbox (T : TapeFields P) (D : Fields P) (st : Word) := (mail T st).drop (realReply P D).width
def set (T : TapeFields P) (st phase a b : Word) := nonceAt P st ++ (keysAt T st ++ (phase ++ (a ++ b)))
def save (T : TapeFields P) (D : Fields P) (st msg : Word) :=
  set T st (phaseAt T st) msg (outbox T D st)
def done (T : TapeFields P) (D : Fields P) (st : Word) :=
  noMessage D ++ set T st (tag [true,true] [] (senderStage P).width) (inbox T D st) (outbox T D st)

abbrev state (T : TapeFields P) (D : Fields P) := word (senderMemory P T D)
abbrev result (T : TapeFields P) (D : Fields P) :=
  word ((realReply P D).prod (senderMemory P T D))

theorem state_eq (T : TapeFields P) (D : Fields P) (m : SenderRuntime.Memory P) :
    state T D m = word (nonce P) m.n ++ (word (keyTape P T) m.k ++
      (word (senderStage P) m.phase ++ (word (realReply P D) m.fromSender ++ word (realReply P D) m.fromReceiver))) := by
  simp only [state,senderMemory,word_transfer,Equiv.coe_fn_mk,word_prod]

theorem getState (T : TapeFields P) (D : Fields P) (m : SenderRuntime.Memory P) :
    nonceAt P (state T D m) = word (nonce P) m.n ∧
    keysAt T (state T D m) = word (keyTape P T) m.k ∧
    phaseAt T (state T D m) = word (senderStage P) m.phase ∧
    inbox T D (state T D m) = word (realReply P D) m.fromSender ∧
    outbox T D (state T D m) = word (realReply P D) m.fromReceiver := by
  simp only [nonceAt,keysAt,phaseAt,inbox,outbox,mail,afterKeys,state_eq,front,rest,and_self]

theorem save_exact (T : TapeFields P) (D : Fields P) (m : SenderRuntime.Memory P) (a : FS.Message P) :
    save T D (state T D m) (word (realReply P D) (some a)) =
      state T D {m with fromSender := some a} := by
  obtain ⟨n,k,p,_,b⟩ := getState T D m
  rw [save,set,p,b,n,k,state_eq]

end QromOT.BatchOT.Global.CertifiedSenderControl
