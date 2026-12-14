import QromOT.Efficiency.Honest.SenderPacket

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTSender

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState
open HonestQPTField HonestQPTAddrWord HonestQPTReadWord
open HonestQPTFirst (LocalWidths rowWord rowWord_lift setupAddr_lift readLocal readLocal_lift)
open HonestQPTFrame (FieldWidths slice_lift tapeRow_lift)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {α : Type} {input : α ↪ Word} {k j : α → ℕ} {tape keys bit : α → Word} {hist : α → List Word}

private theorem labelWidth (w : FieldWidths F D T) :
    CertifiedPartyUniform.HasWidth (fun k => rows (F k) (F k).labCode) := CertifiedPartyUniform.width_pi w.label w.rows

theorem tapeLabels_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k input encUnary)
    (ht : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => tapeLabels (F (k a)) (tape a)) input encBits :=
  bitsTakeWithInput ht ((labelWidth w).comp hk)

theorem tapeOdd_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k input encUnary)
    (ht : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => tapeOdd (T (k a)) (tape a)) input encBits :=
  slice_lift ht ((labelWidth w).comp hk) (w.odd.comp hk)

private theorem saltOff_ppt (w : FieldWidths F D T) :
    ComputableInPolyTime (fun k => saltOff (T k)) encUnary encUnary := unary_add' (labelWidth w) w.odd

theorem tapeSalt_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k input encUnary)
    (ht : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => tapeSalt (T (k a)) (tape a)) input encBits :=
  slice_lift ht ((saltOff_ppt w).comp hk) (w.salt.comp hk)

private theorem offsetOff_ppt (w : FieldWidths F D T) :
    ComputableInPolyTime (fun k => offsetOff (T k)) encUnary encUnary := unary_add' (saltOff_ppt w) w.salt

theorem tapeOffset_lift (w : FieldWidths F D T) (b : Bool) (hk : ComputableInPolyTime k input encUnary)
    (ht : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => tapeOffset (T (k a)) (tape a) b) input encBits :=
  slice_lift ht (unary_add' ((offsetOff_ppt w).comp hk)
    ((ComputableInPolyTime.const (encOut := encBool) b).ite (w.offset.comp hk) (ComputableInPolyTime.const 0)))
      (w.offset.comp hk)

private theorem encOff_ppt (w : FieldWidths F D T) :
    ComputableInPolyTime (fun k => encOff (T k)) encUnary encUnary :=
  unary_add' (offsetOff_ppt w) (unary_mul' (ComputableInPolyTime.const 2) w.offset)

theorem tapeEnc_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k input encUnary)
    (hj : ComputableInPolyTime j input encUnary) (ht : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => tapeEnc (T (k a)) (tape a) (j a)) input encBits :=
  tapeRow_lift w.encryption hk hj (slice_lift ht ((encOff_ppt w).comp hk)
    ((CertifiedPartyUniform.width_pi w.encryption w.rows).comp hk))

theorem tapeOutSalt_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k input encUnary)
    (ht : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => tapeOutSalt (T (k a)) (tape a)) input encBits :=
  slice_lift ht ((unary_add' (encOff_ppt w) (CertifiedPartyUniform.width_pi w.encryption w.rows)).comp hk) (w.outSalt.comp hk)

theorem firstRow_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k input encUnary)
    (hj : ComputableInPolyTime j input encUnary) (hx : ComputableInPolyTime keys input encBits) :
    ComputableInPolyTime (fun a => firstRow (F (k a)) (keys a) (j a)) input encBits :=
  tapeRow_lift (CertifiedPartyUniform.width_prod w.key
    (CertifiedPartyUniform.width_pi w.pad (ComputableInPolyTime.const 2))) hk hj hx

theorem firstKey_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k input encUnary)
    (hj : ComputableInPolyTime j input encUnary) (hx : ComputableInPolyTime keys input encBits) :
    ComputableInPolyTime (fun a => firstKey (F (k a)) (keys a) (j a)) input encBits :=
  bitsTakeWithInput (firstRow_lift w hk hj hx) (w.key.comp hk)

theorem firstPad_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k input encUnary)
    (hj : ComputableInPolyTime j input encUnary) (hx : ComputableInPolyTime keys input encBits)
    (hb : ComputableInPolyTime bit input encBits) :
    ComputableInPolyTime (fun a => firstPad (F (k a)) (keys a) (j a) (bit a)) input encBits :=
  slice_lift (bitsDropWithInput (firstRow_lift w hk hj hx) (w.key.comp hk))
    ((branch_lift hb).ite (w.pad.comp hk) (ComputableInPolyTime.const 0)) (w.pad.comp hk)

theorem hAddr_lift (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (hx : ComputableInPolyTime keys input encBits) (hb : ComputableInPolyTime bit input encBits) :
    ComputableInPolyTime (fun a => hAddr (F (k a)) (keys a) (bit a) (j a)) input encBits :=
  addr_lift .addrH wa hk (bitsAppend (bitsAppend (bitsAppend (rowWord_lift w hk hj) hb)
    (firstKey_lift w hk hj hx)) (firstPad_lift w hk hj hx hb))

theorem fAddr_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (hx : ComputableInPolyTime keys input encBits) (hb : ComputableInPolyTime bit input encBits)
    (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => fAddr sid R A B (k a) (j a) (keys a) (bit a) (hist a)) input encBits := by
  let h := B.padOut.ppt.comp (hk.prod (readLocal_lift sid R hk hh (hAddr_lift w wa hk hj hx hb)))
  exact addr_lift .addrF wa hk (bitsAppend (bitsAppend (rowWord_lift w hk hj) hb)
    (openedPad_lift A hk hb (firstPad_lift w hk hj hx (ComputableInPolyTime.const [false]))
      (firstPad_lift w hk hj hx (ComputableInPolyTime.const [true])) h))

theorem cipherRow_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (ht : ComputableInPolyTime tape input encBits) (hx : ComputableInPolyTime keys input encBits)
    (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => cipherRow sid R A B O (k a) (j a) (tape a) (keys a) (hist a)) input encBits := by
  have hf (b : Bool) := readLocal_lift sid R hk hh (fAddr_lift sid R A B w wa hk hj hx (ComputableInPolyTime.const [b]) hh)
  exact senderCipher_lift A B hk (readLocal_lift sid R hk hh (setupAddr_lift w wa hk hj))
    (readLocal_lift sid R hk hh (addr_lift .setupShared wa hk (ComputableInPolyTime.const [])))
    (senderKeys_lift A B hk (firstKey_lift w hk hj hx) (hf false) (hf true))
    (tapeRow_lift w.label hk hj (tapeLabels_lift w hk ht)) (O.lift hk (tapeOdd_lift w hk ht))
    (tapeOffset_lift w false hk ht) (tapeOffset_lift w true hk ht) (tapeEnc_lift w hk hj ht)

end QromOT.BatchOT.Global.HonestQPTSender
