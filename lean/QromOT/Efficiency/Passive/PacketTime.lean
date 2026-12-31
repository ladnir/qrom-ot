import Batteries.Tactic.OpenPrivate
import QromOT.Efficiency.Passive.Packet
import QromOT.Efficiency.Execution.PortStages

/-! # Strict complexity of constructing a simulated packet -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.PassiveQPT

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState
open HonestQPTField HonestQPTAddrWord HonestQPTReadWord HonestQPTOrder HonestQPTSparse HonestQPTRecord
open HonestQPTFirst (rowWord setupAddr setupAddr_exact readLocal readLocal_exact)
open HonestQPTTags (shared)
open HonestQPTFrame (tapeRow tapeRow_exact)
open Turing.MultiTapeTM

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}


open QromOT.BatchOT.Passive QromOT.BatchOTq.Passive Compact Receiver.Rows
open HonestQPTSender
open SimQPT (both)
open private twoWords from QromOT.Efficiency.Honest.RowCipher

variable {H : ∀ k, RowHiding (F k)} {tl : ∀ k, BitCode (H k).Tail}


open Cslib.Quantum Cslib.Probability ReceiverHonestProgram
open HonestQPTFirst (LocalWidths setupAddr_lift readLocal_lift)
open HonestQPTFrame (FieldWidths tapeRow_lift)
open ComputableInPolyTime

variable {α : Type} {input : α ↪ Word} {k j : α → ℕ} {tape keys tails : α → Word}
  {hist : α → List Word}

theorem row_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (M : MaskTails H tl) (htl : CertifiedPartyUniform.HasWidth (fun k => both (tl k))) (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (ht : ComputableInPolyTime tape input encBits) (hx : ComputableInPolyTime keys input encBits) (hu : ComputableInPolyTime tails input encBits)
    (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => row sid R A B M (k a) (j a) (tape a) (keys a) (tails a) (hist a)) input encBits := by
  have hf (b : Bool) := readLocal_lift sid R hk hh (fAddr_lift sid R A B w wa hk hj hx (ComputableInPolyTime.const [b]) hh)
  refine M.lift hk ?_ (tapeRow_lift htl hk hj hu)
  exact senderCipher_lift A B hk (readLocal_lift sid R hk hh (setupAddr_lift w wa hk hj))
    (readLocal_lift sid R hk hh (addr_lift .setupShared wa hk (ComputableInPolyTime.const [])))
    (senderKeys_lift A B hk (firstKey_lift w hk hj hx) (hf false) (hf true))
    (A.zero_ppt.comp hk) (A.zero_ppt.comp hk)
    (tapeOffset_lift w false hk ht) (tapeOffset_lift w true hk ht) (tapeEnc_lift w hk hj ht)

theorem tailFinish_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (M : MaskTails H tl) (htl : CertifiedPartyUniform.HasWidth (fun k => both (tl k)))
    (w : FieldWidths F D T) (wa : LocalWidths F) (hk : ComputableInPolyTime k input encUnary)
    (ht : ComputableInPolyTime tape input encBits) (hx : ComputableInPolyTime keys input encBits) (hu : ComputableInPolyTime tails input encBits)
    (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => tailFinish sid R A B M (k a) (tape a) (keys a) (tails a) (hist a)) input encBits := by
  let p := ComputableInPolyTime.fst input encUnary
  have hct := bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.rows.comp hk))
    (f := fun a i => row sid R A B M (k a) i (tape a) (keys a) (tails a) (hist a))
    (row_lift sid R A B M htl w wa (hk.comp p) (ComputableInPolyTime.snd _ _)
      (ht.comp p) (hx.comp p) (hu.comp p) (hh.comp p)))
  exact bitsAppend (bitsAppend (bitsAppend (tapeSalt_lift w hk ht) (tapeOffset_lift w false hk ht))
    (tapeOffset_lift w true hk ht)) hct

variable {Ch : Type}
  (fetch : ℕ → Word → FunctionOracleComp (DeviceOperation ⊕ Ch) Word)

def tailPhase (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (M : MaskTails H tl)
    (k : ℕ) (tape keys tails : Word) : FunctionOracleComp (DeviceOperation ⊕ Ch) Word :=
  CertifiedPortBatch.staged sid R fetch k (packetFirst (F k) sid keys) (packetNext sid R A B k keys) (tailFinish sid R A B M k tape keys tails)

theorem tailPhase_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (M : MaskTails H tl)
    (k : ℕ) (interpret : (q : ReceiverPhysicalTrigger.Action (F k)) →
      FunctionOracleComp (DeviceOperation ⊕ Ch) (ReceiverPhysicalTrigger.ActionSpec (F k) q))
    (he : ∀ x, fetch k (keyWord sid x) =
      List.ofFn <$> interpret (.inl ⟨.main,code (F k).Addr x⟩)) (c : SendCoins (F k)) (v : (F k).Row → ZMod 2 → (H k).Tail) (K : (F k).Flight1) :
    tailPhase fetch sid R A B M k (word (sendCoins (F k) (T k)) c) (word (flight1Code (F k)) K) (word (rows (F k) (both (tl k))) v) =
      word (packetCode (F k)) <$> ProbOracleComp.simulate interpret
        (readValue (R.fallback k) (packetReads K) (packetReads₂ K) (fun t => tailPacket (H k) Finset.univ t c K (fun _ _ => 0) v)) := by
  rw [tailPhase,packetFirst_exact]
  exact CertifiedPortBatch.staged_exact sid R fetch k interpret he _ _ _ _ _ _
    (packetNext_exact sid R A B k K) (tailFinish_exact sid R A B M k c v K)

theorem tailPhase_lift [DecidableEq Ch]
    (hf : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × Word => fetch p.1 p.2)) (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (M : MaskTails H tl) (htl : CertifiedPartyUniform.HasWidth (fun k => both (tl k)))
    (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary)
    (ht : ComputableInPolyTime tape input encBits) (hx : ComputableInPolyTime keys input encBits) (hu : ComputableInPolyTime tails input encBits) :
    IsOraclePPTOn input encBits (fun a => tailPhase fetch sid R A B M (k a) (tape a) (keys a) (tails a)) := by
  let ep := encList encBits
  let p := ComputableInPolyTime.fst input ep
  let t := ComputableInPolyTime.snd input ep
  exact CertifiedPortBatch.staged_ppt sid R fetch hf (next := fun a => packetNext sid R A B (k a) (keys a))
    (finish := fun a => tailFinish sid R A B M (k a) (tape a) (keys a) (tails a))
    hk (packetFirst_lift sid R w wa hk hx)
    (by simpa only [Function.comp_def] using (packetNext_lift sid R A B w wa (hk.comp p) (hx.comp p) t))
    (by simpa only [Function.comp_def] using (tailFinish_lift sid R A B M htl w wa (hk.comp p) (ht.comp p) (hx.comp p) (hu.comp p) t))

end QromOT.BatchOT.Global.PassiveQPT
