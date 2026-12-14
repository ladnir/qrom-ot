import EchoOT.BatchOT.Global.M6SimQPTExplicitReceiverBatch
import EchoOT.BatchOT.Global.M6SimQPTExplicitReceiverPoll
import EchoOT.BatchOT.Global.M6SimQPTFlightWords
import EchoOT.BatchOT.Global.M6HonestQPTPayloadRecvPPT

/-! # Actual correction output-pad addresses and selected payload pairs -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Receiver.Sim Receiver.HiddenSpike M6NetworkCodecs M6NetworkPorts
open M6HonestQPTAddrWord M6HonestQPTField M6HonestQPTReadWord M6HonestQPTOrder M6HonestQPTPayload
open M6HonestQPTFirst (LocalWidths readLocal readLocal_exact readLocal_lift)
open M6HonestQPTFrame (FieldWidths slice slice_lift)
open M6HonestQPTState (TapeFields rows)
open M6HonestQPTRecord (keyWord entry)
open M6HonestQPTSparse (Entry table)
open M6SimQPT (chosenWord chosenWord_exact chosenWord_ppt payloadPair payloadPair_exact payloadPair_ppt)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
    (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)

def correctionAddress (k j : ℕ) (seed labels salt : List Bool) : List Bool :=
  let y := outAgg A B k j seed labels
  addr (F k) .out (salt ++ outIndex (F k) j ++ A.parity.run (k,y) ++ y)

theorem correctionAddress_exact (k : ℕ) (j : Fin (F k).n) (r : (F k).Row → (F k).L)
    (ζ : (F k).OutSalt) (f : (F k).Flight5) :
    correctionAddress A B k j.val (word (D k).outSeed f.1) (word (rows (F k) (F k).labCode) r)
      (word (F k).outSaltCode ζ) =
      addrWord (⟨.out,(ζ,j,(F k).π (yj r f j),yj r f j)⟩ : (F k).Addr) := by
  unfold correctionAddress
  simp only [outAgg_exact,A.parity.exact,outIndex,outIndex_exact]
  exact out_exact ζ j _ _

def correctionPair (k j : ℕ) (seed correction labels salt selected other : List Bool)
    (trace : List (List Bool)) : List Bool :=
  let y := outAgg A B k j seed labels
  let c := choiceBit correction j
  let width := (D k).message.width
  let pad := readLocal sid R k trace (correctionAddress A B k j seed labels salt)
  payloadPair A k y c (slice selected (j*width) width) (B.msgOut.run (k,pad)) (slice other (j*width) width)

theorem correctionPair_exact (k : ℕ) (j : Fin (F k).n) (r : (F k).Row → (F k).L)
    (ζ : (F k).OutSalt) (f : (F k).Flight5) (v o : (F k).Output) (t : List (Entry (F k))) :
    correctionPair sid R A B k j.val (word (D k).outSeed f.1) (word (choice (F k)) f.2)
      (word (rows (F k) (F k).labCode) r) (word (F k).outSaltCode ζ)
      (word (output (F k) (D k)) v) (word (output (F k) (D k)) o) (t.map (entry sid)) =
      word (M6SimQPT.both (D k).message) (simF6 r ζ (table (R.fallback k) t) f o v j) := by
  simp only [correctionPair,outAgg_exact,choiceBit_exact,correctionAddress_exact,readLocal_exact,B.msgOut_exact]
  rw [show slice (word (output (F k) (D k)) v) (j.val * (D k).message.width) (D k).message.width =
    word (D k).message (v j) from M6FixedCodec.slice_vector (D k).message v j,
    show slice (word (output (F k) (D k)) o) (j.val * (D k).message.width) (D k).message.width =
    word (D k).message (o j) from M6FixedCodec.slice_vector (D k).message o j]
  exact payloadPair_exact A k r ζ (table (R.fallback k) t) f o v j

variable {X : Type} {i : X ↪ List Bool} {k j : X → ℕ}
    {seed correction labels salt selected other : X → List Bool} {trace : X → List (List Bool)}
    (w : FieldWidths F D T) (wa : LocalWidths F)

include w wa in
theorem correctionAddress_ppt (hk : ComputableInPolyTime k i encUnary) (hj : ComputableInPolyTime j i encUnary)
    (hs : ComputableInPolyTime seed i encBits) (hl : ComputableInPolyTime labels i encBits)
    (he : ComputableInPolyTime salt i encBits) :
    ComputableInPolyTime (fun x => correctionAddress A B (k x) (j x) (seed x) (labels x) (salt x)) i encBits := by
  have hy := outAgg_lift A B w hk hj hs hl
  exact addr_lift .out wa hk (bitsAppend (bitsAppend (bitsAppend he (index_lift' w hk hj)) (A.parity.lift hk hy)) hy)

include w wa in
theorem correctionPair_ppt (hk : ComputableInPolyTime k i encUnary) (hj : ComputableInPolyTime j i encUnary)
    (hs : ComputableInPolyTime seed i encBits) (hc : ComputableInPolyTime correction i encBits)
    (hl : ComputableInPolyTime labels i encBits) (he : ComputableInPolyTime salt i encBits)
    (hv : ComputableInPolyTime selected i encBits) (ho : ComputableInPolyTime other i encBits)
    (ht : ComputableInPolyTime trace i (encList encBits)) :
    ComputableInPolyTime (fun x => correctionPair sid R A B (k x) (j x) (seed x) (correction x) (labels x)
      (salt x) (selected x) (other x) (trace x)) i encBits := by
  have hy := outAgg_lift A B w hk hj hs hl
  have hpad := B.msgOut.ppt.comp (hk.prod (readLocal_lift sid R hk ht (correctionAddress_ppt A B w wa hk hj hs hl he)))
  have hw := w.message.comp hk
  have off := unary_mul' hj hw
  exact payloadPair_ppt A hk hy (choiceBit_lift hc hj) (slice_lift hv off hw) hpad (slice_lift ho off hw)

end EchoOT.BatchOT.Global.M6SimQPTExplicit
