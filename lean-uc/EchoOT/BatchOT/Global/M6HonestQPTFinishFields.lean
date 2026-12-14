import EchoOT.BatchOT.Global.M6HonestQPTRowCipher
import EchoOT.BatchOT.Global.M6HonestQPTMix

/-! Constant-arity word operations in the checked tag and payload flights. -/

noncomputable section
namespace EchoOT.BatchOT.Global.M6HonestQPTField

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6HonestQPTState

variable {F : ℕ → Params} {D : ∀ k, M6NetworkCodecs.Fields (F k)} {T : ∀ k, TapeFields (F k)}

def correctionBit (A : Algebra F D) (k : ℕ) (choice aggregate : Word) : Word :=
  xor choice (A.parity.run (k,aggregate))

theorem correctionBit_exact (A : Algebra F D) (k : ℕ) (r : RecvCoins (F k)) (σ : (F k).Choice)
    (labels : (F k).Row → (F k).L) (j : Fin (F k).n) :
    correctionBit A k (word zmod2Code (σ j)) (word (F k).labCode (mix ((F k).outRow r.ab j) labels)) =
      word zmod2Code ((σ j) + (F k).π (mix ((F k).outRow r.ab j) labels)) := by
  rw [correctionBit,A.parity.exact,xor_word]

theorem correctionBit_lift (A : Algebra F D)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {choice agg : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hc : ComputableInPolyTime choice input encBits)
    (ha : ComputableInPolyTime agg input encBits) :
    ComputableInPolyTime (fun p => correctionBit A (k p) (choice p) (agg p)) input encBits :=
  xor_lift hc (A.parity.lift hk ha)

/-- Sender tag bits come from the raw main-port answer, in canonical bit code. -/
theorem tagBit_exact (B : Crypto F D T) (k : ℕ) (bank : (F k).Table)
    (s : SendCoins (F k)) (ρ : (F k).Seed) (j : (F k).Check) (b : ZMod 2) :
    B.bitOut.run (k,mainWord (F k) .bit (bank.bit s.η ρ j b
      (lam (F k).π (Sender.delta bank s ρ) b (mix (bank.columns ρ j) s.r)))) =
      word zmod2Code (Sender.tags bank s ρ j b) := B.bitOut_exact k _

/-- At one selected tag position the check is a comparison of canonical bits. -/
def checkBit (B : Crypto F D T) (k : ℕ) (tagValue read : Word) : Bool :=
  decide (tagValue = B.bitOut.run (k,read))

theorem checkBit_exact (B : Crypto F D T) (k : ℕ) (tagValue read : ZMod 2) :
    checkBit B k (word zmod2Code tagValue) (mainWord (F k) .bit read) = decide (tagValue = read) := by
  rw [checkBit,B.bitOut_exact]
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using (word zmod2Code).injective.eq_iff

theorem checkBit_lift (B : Crypto F D T)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {tagValue read : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (ht : ComputableInPolyTime tagValue input encBits)
    (hr : ComputableInPolyTime read input encBits) :
    ComputableInPolyTime (fun p => checkBit B (k p) (tagValue p) (read p)) input encBool :=
  decide_eq' ht (B.bitOut.ppt.comp (hk.prod hr))

/-- Both sender and receiver payload equations end with one message-group
addition, using the actual encoded main-table reply. -/
def payloadEntry (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (message read : Word) : Word :=
  A.msgAdd.run (k,message,B.msgOut.run (k,read))

theorem senderPayloadEntry_exact (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (bank : (F k).Table)
    (s : SendCoins (F k)) (m : (F k).Pairs) (reply : (F k).Flight4 × (F k).L) (f5 : (F k).Flight5)
    (j : Fin (F k).n) (b : ZMod 2) :
    let a := b + f5.2 j
    let y := lam (F k).π reply.2 a (mix ((F k).outRow f5.1 j) s.r)
    payloadEntry A B k (word (D k).message (m j b)) (mainWord (F k) .out (bank.out s.ζ j a y)) =
      word (D k).message (m j b + bank.out s.ζ j a y) := by
  simp only [payloadEntry,B.msgOut_exact,A.msgAdd.exact]

theorem receiverPayloadEntry_exact (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (bank : (F k).Table)
    (r : RecvCoins (F k)) (σ : (F k).Choice) (labels : (F k).Row → (F k).L) (f6 : (F k).Flight6)
    (j : Fin (F k).n) :
    let y := mix ((F k).outRow r.ab j) labels
    let a := σ j + (σ j + (F k).π y)
    payloadEntry A B k (word (D k).message (f6.2 j (σ j))) (mainWord (F k) .out (bank.out f6.1 j a y)) =
      word (D k).message (f6.2 j (σ j) + bank.out f6.1 j a y) := by
  simp only [payloadEntry,B.msgOut_exact,A.msgAdd.exact]

theorem payloadEntry_lift (A : Algebra F D) (B : Crypto F D T)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {message read : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hm : ComputableInPolyTime message input encBits)
    (hr : ComputableInPolyTime read input encBits) :
    ComputableInPolyTime (fun p => payloadEntry A B (k p) (message p) (read p)) input encBits :=
  A.msgAdd.lift hk hm (B.msgOut.ppt.comp (hk.prod hr))

end EchoOT.BatchOT.Global.M6HonestQPTField
