import EchoOT.BatchOT.Global.M6HonestQPTPayloadRecvPPT
import EchoOT.BatchOT.Global.M6SimQPTExplicitSenderReads

/-! Encoded output-hash addresses and message extraction for the corrupt-sender simulator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOTq.Sender Compact CorruptSender
open M6NetworkCodecs M6NetworkPorts M6HonestQPTState M6HonestQPTField
open M6HonestQPTAddrWord M6HonestQPTReadWord M6HonestQPTOrder M6HonestQPTSparse M6HonestQPTRecord
open M6HonestQPTPayload
open M6HonestQPTFirst (LocalWidths readLocal readLocal_exact readLocal_lift)
open M6HonestQPTFrame (FieldWidths slice slice_lift)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {D : ∀ k, Fields (F k)}
  {T : ∀ k, TapeFields (F k)}

def extractAddr (A : Algebra F D) (k j : ℕ) (branch delta labels correction salt : Word) : Word :=
  let i := xor branch (choiceBit correction j)
  let z := slice labels (j * (F k).labCode.width) (F k).labCode.width
  addr (F k) .out (salt ++ outIndex (F k) j ++ i ++ lamWord A k delta i z)

theorem extractAddr_exact (A : Algebra F D) (k : ℕ) (j : Fin (F k).n) (b : ZMod 2)
    (fin : SimFin (F k)) (salt : (F k).OutSalt) :
    extractAddr A k j.val (word zmod2Code b) (word (F k).labCode fin.D)
      (word ((F k).labCode.pi (F k).n) fin.ystar) (word (choice (F k)) fin.u)
      (word (F k).outSaltCode salt) = addrWord (SimSender.outAddress salt fin (j,b)) := by
  rw [extractAddr,choiceBit_exact,xor_word,M6FixedCodec.slice_vector]
  dsimp only
  rw [lamWord_exact,outIndex,outIndex_exact]
  exact out_exact salt j _ _

theorem extractAddr_lift (A : Algebra F D) (w : FieldWidths F D T) (wa : LocalWidths F)
    {X : Type} {input : X ↪ Word} {k j : X → ℕ} {b d y u salt : X → Word}
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (hb : ComputableInPolyTime b input encBits) (hd : ComputableInPolyTime d input encBits)
    (hy : ComputableInPolyTime y input encBits) (hu : ComputableInPolyTime u input encBits)
    (hs : ComputableInPolyTime salt input encBits) :
    ComputableInPolyTime (fun x => extractAddr A (k x) (j x) (b x) (d x) (y x) (u x) (salt x)) input encBits := by
  let i := xor_lift hb (choiceBit_lift hu hj)
  let width := w.label.comp hk
  let z := slice_lift hy (unary_mul' hj width) width
  exact addr_lift .out wa hk (bitsAppend (bitsAppend (bitsAppend hs (index_lift' w hk hj)) i)
    (lamWord_lift A hk hd i z))

def extractMessage (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k j : ℕ) (b delta labels correction salt cipher : Word) (hist : List Word) : Word :=
  payloadEntry A B k (chosenCipher (F k) (D k) cipher b j)
    (readLocal sid R k hist (extractAddr A k j b delta labels correction salt))

theorem extractMessage_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    {X : Type} {input : X ↪ Word} {k j : X → ℕ} {b d y u salt cipher : X → Word} {hist : X → List Word}
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (hb : ComputableInPolyTime b input encBits) (hd : ComputableInPolyTime d input encBits)
    (hy : ComputableInPolyTime y input encBits) (hu : ComputableInPolyTime u input encBits)
    (hs : ComputableInPolyTime salt input encBits) (hc : ComputableInPolyTime cipher input encBits)
    (ht : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime
      (fun x => extractMessage sid R A B (k x) (j x) (b x) (d x) (y x) (u x) (salt x) (cipher x) (hist x))
      input encBits :=
  payloadEntry_lift A B hk (chosenCipher_lift w hk hj hc hb)
    (readLocal_lift sid R hk ht (extractAddr_lift A w wa hk hj hb hd hy hu hs))

theorem extractMessage_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (j : Fin (F k).n) (b : ZMod 2) (fin : SimFin (F k)) (Y : (F k).Flight6)
    (hist : List (Entry (F k))) :
    extractMessage sid R A B k j.val (word zmod2Code b) (word (F k).labCode fin.D)
      (word ((F k).labCode.pi (F k).n) fin.ystar) (word (choice (F k)) fin.u)
      (word (F k).outSaltCode Y.1) (word (pairs (F k) (D k)) Y.2) (hist.map (entry sid)) =
    word (D k).message
      (simPairs ((table (R.fallback k) hist).out Y.1) fin.D fin.ystar fin.u Y.2 j b) := by
  rw [extractMessage,chosenCipher_exact,extractAddr_exact,readLocal_exact]
  simp only [SimSender.outAddress,payloadEntry,B.msgOut_exact,A.msgAdd.exact,simPairs]
  rfl

end EchoOT.BatchOT.Global.M6SimQPTExplicit
