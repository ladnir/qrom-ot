import EchoOT.BatchOT.Global.M6HonestQPTSenderRowsPPT

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTSender

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState
open M6HonestQPTField M6HonestQPTAddrWord M6HonestQPTReadWord
open M6HonestQPTFirst (LocalWidths setupAddr_lift)
open M6HonestQPTFrame (FieldWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {α : Type} {input : α ↪ Word} {k : α → ℕ} {tape keys : α → Word} {hist : α → List Word}

theorem packetFirst_lift (sid : Sid) (R : ReadFields F sid) (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hx : ComputableInPolyTime keys input encBits) :
    ComputableInPolyTime (fun a => packetFirst (F (k a)) sid (keys a)) input (encList encBits) := by
  let p := ComputableInPolyTime.fst input encUnary
  let j := ComputableInPolyTime.snd input encUnary
  let rr := ComputableInPolyTime.range.comp (w.rows.comp hk)
  have ha := mapWithInput rr (f := fun a i => M6HonestQPTFirst.setupAddr (F (k a)) i)
    (setupAddr_lift w wa (hk.comp p) j)
  have hh (b : Bool) := mapWithInput rr (f := fun a i => hAddr (F (k a)) (keys a) [b] i)
    (hAddr_lift w wa (hk.comp p) j (hx.comp p) (ComputableInPolyTime.const [b]))
  have hs := (cons encBits).comp ((addr_lift .setupShared wa hk (ComputableInPolyTime.const [])).prod
    (ComputableInPolyTime.const (encOut := encList encBits) []))
  let append := listAppend encBits
  exact physicalBatch_lift sid (R.addressWidth.comp hk) (append.comp
    ((append.comp ((append.comp (ha.prod hs)).prod (hh false))).prod (hh true)))

theorem packetNext_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hx : ComputableInPolyTime keys input encBits)
    (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => packetNext sid R A B (k a) (keys a) (hist a)) input (encList encBits) := by
  let p := ComputableInPolyTime.fst input encUnary
  let j := ComputableInPolyTime.snd input encUnary
  let rr := ComputableInPolyTime.range.comp (w.rows.comp hk)
  have h (b : Bool) := mapWithInput rr (f := fun a i => fAddr sid R A B (k a) i (keys a) [b] (hist a))
    (fAddr_lift sid R A B w wa (hk.comp p) j (hx.comp p) (ComputableInPolyTime.const [b]) (hh.comp p))
  exact physicalBatch_lift sid (R.addressWidth.comp hk) ((listAppend encBits).comp ((h false).prod (h true)))

theorem packetFinish_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (O : OddWord F T)
    (w : FieldWidths F D T) (wa : LocalWidths F) (hk : ComputableInPolyTime k input encUnary)
    (ht : ComputableInPolyTime tape input encBits) (hx : ComputableInPolyTime keys input encBits)
    (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => packetFinish sid R A B O (k a) (tape a) (keys a) (hist a)) input encBits := by
  let p := ComputableInPolyTime.fst input encUnary
  have hct := bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.rows.comp hk))
    (f := fun a i => cipherRow sid R A B O (k a) i (tape a) (keys a) (hist a))
    (cipherRow_lift sid R A B O w wa (hk.comp p) (ComputableInPolyTime.snd _ _)
      (ht.comp p) (hx.comp p) (hh.comp p)))
  exact bitsAppend (bitsAppend (bitsAppend (tapeSalt_lift w hk ht) (tapeOffset_lift w false hk ht))
    (tapeOffset_lift w true hk ht)) hct

theorem packetPhase_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (O : OddWord F T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary)
    (ht : ComputableInPolyTime tape input encBits) (hx : ComputableInPolyTime keys input encBits) :
    IsOraclePPTOn input encBits (fun a => packetPhase sid R A B O (k a) (tape a) (keys a)) := by
  let ep := encList encBits
  let p := ComputableInPolyTime.fst input ep
  let t := ComputableInPolyTime.snd input ep
  exact staged_ppt sid 0 R (next := fun a => packetNext sid R A B (k a) (keys a))
    (finish := fun a => packetFinish sid R A B O (k a) (tape a) (keys a))
    hk (packetFirst_lift sid R w wa hk hx)
    (by simpa only [Function.comp_def] using (packetNext_lift sid R A B w wa (hk.comp p) (hx.comp p) t))
    (by simpa only [Function.comp_def] using (packetFinish_lift sid R A B O w wa (hk.comp p) (ht.comp p) (hx.comp p) t))

end EchoOT.BatchOT.Global.M6HonestQPTSender
