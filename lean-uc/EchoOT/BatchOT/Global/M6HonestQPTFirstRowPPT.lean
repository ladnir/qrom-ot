import EchoOT.BatchOT.Global.M6HonestQPTFirstRow

/-! Strict complexity of the complete first-flight per-row word computations. -/

noncomputable section
namespace EchoOT.BatchOT.Global.M6HonestQPTFirst

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq M6NetworkCodecs M6HonestQPTState M6HonestQPTAddrWord
open M6HonestQPTFrame (FieldWidths recvKey_lift recvBit_lift recvPad_lift)
open M6HonestQPTReadWord M6HonestQPTField
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {α : Type} {input : α ↪ Word} {k j : α → ℕ} {tape : α → Word} {t : α → List Word}

abbrev LocalWidths (F : ℕ → Params) :=
  ComputableInPolyTime (fun k => bits (F k).Addr) encUnary encUnary

theorem rowWord_lift (w : FieldWidths F D T)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => rowWord (F (k a)) (j a)) input encBits :=
  index_lift (indexWidth (w.rows.comp hk)) hj

theorem setupAddr_lift (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => setupAddr (F (k a)) (j a)) input encBits :=
  addr_lift .setupRow wa hk (rowWord_lift w hk hj)

theorem fAddr_lift (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (ht : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => fAddr (T := T) (k a) (j a) (tape a)) input encBits :=
  addr_lift .addrF wa hk (bitsAppend (bitsAppend (rowWord_lift w hk hj)
    (recvBit_lift w hk hj ht)) (recvPad_lift w false hk hj ht))

theorem blindedWord_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (ht : ComputableInPolyTime tape input encBits) (hr : ComputableInPolyTime t input (encList encBits)) :
    ComputableInPolyTime (fun a => blindedWord sid R A B (k a) (j a) (tape a) (t a)) input encBits :=
  A.keySub.lift hk (B.pubKey.ppt.comp (hk.prod
    ((readLocal_lift sid R hk hr (setupAddr_lift w wa hk hj)).prod (recvKey_lift w hk hj ht))))
    (B.keyOut.ppt.comp (hk.prod (readLocal_lift sid R hk hr (fAddr_lift w wa hk hj ht))))

theorem hAddr_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (ht : ComputableInPolyTime tape input encBits) (hr : ComputableInPolyTime t input (encList encBits)) :
    ComputableInPolyTime (fun a => hAddr sid R A B (k a) (j a) (tape a) (t a)) input encBits :=
  addr_lift .addrH wa hk (bitsAppend (bitsAppend (bitsAppend (rowWord_lift w hk hj)
    (recvBit_lift w hk hj ht)) (blindedWord_lift sid R A B w wa hk hj ht hr)) (recvPad_lift w true hk hj ht))

theorem outputRow_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (ht : ComputableInPolyTime tape input encBits) (hr : ComputableInPolyTime t input (encList encBits)) :
    ComputableInPolyTime (fun a => outputRow sid R A B (k a) (j a) (tape a) (t a)) input encBits :=
  receiverFirstRow_lift A B hk (readLocal_lift sid R hk hr (setupAddr_lift w wa hk hj))
    (recvKey_lift w hk hj ht) (recvBit_lift w hk hj ht) (recvPad_lift w false hk hj ht)
    (recvPad_lift w true hk hj ht) (readLocal_lift sid R hk hr (fAddr_lift w wa hk hj ht))
    (readLocal_lift sid R hk hr (hAddr_lift sid R A B w wa hk hj ht hr))

end EchoOT.BatchOT.Global.M6HonestQPTFirst
