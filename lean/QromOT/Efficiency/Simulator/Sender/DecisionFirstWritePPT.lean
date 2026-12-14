import QromOT.Efficiency.Simulator.Sender.DecisionFirstWrite

namespace QromOT.BatchOT.Global.SimQPTExplicit
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact CertifiedNetworkCodecs CertifiedNetworkPorts HonestQPTState HonestQPTField
open HonestQPTFrame (FieldWidths tapeRow_lift slice_lift)
open HonestQPTAddrWord HonestQPTFirst CertifiedRows CertifiedPartyUniform
open SimQPT (both)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)} {Sid : Type} [Session Sid]

theorem firstEntryWord_lift (sid : Sid) (W : WriteFields F D) (w : FieldWidths F D T)
    (R : HonestQPTReadWord.ReadFields F sid)
    {X : Type} {enc : X ↪ Word} {k i : X → ℕ} {nonce keys : X → Word}
    (kind b : Bool) (hk : ComputableInPolyTime k enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary)
    (hn : ComputableInPolyTime nonce enc encBits)
    (hkeys : ComputableInPolyTime keys enc encBits) :
    ComputableInPolyTime (fun x => firstEntryWord sid W (k x) (i x) (nonce x) (keys x) kind b) enc encBits := by
  let ω := w.key.comp hk
  let p := w.pad.comp hk
  let p₂ := unary_mul' (const 2) p
  have wr := unary_add' ω (unary_add' p₂ p₂)
  have nr := slice_lift hn (unary_mul' hi wr) wr
  have tok := bitsTakeWithInput nr ω
  have row := rowWord_lift w hk hi
  let getPad (out a : Bool) := slice_lift
    (slice_lift nr (unary_add' ω ((const (encOut := encBool) out).ite p₂ (const 0))) p₂)
    ((const (encOut := encBool) a).ite p (const 0)) p
  have z := getPad true b
  have hK := slice_lift (tapeRow_lift (c := fun k => both (F k).keyCode)
    (width_pi w.key (const 2)) hk hi hkeys) ((const (encOut := encBool) b).ite ω (const 0)) ω
  have hv := (bitsReplicate false).comp (W.width.comp hk)
  have hb : ComputableInPolyTime (fun _ : X => [b]) enc encBits := const [b]
  have mkEntry (dom : Dom) (val arg : X → Word)
      (hv' : ComputableInPolyTime val enc encBits) (ha : ComputableInPolyTime arg enc encBits) :
      ComputableInPolyTime (fun x => Encoding.delimit
        (place sid .main (GlobalLayout.addressBits (F (k x)) Sid) (addr (F (k x)) dom (arg x)) ++
          val x ++ List.replicate (GlobalLayout.answerBits (F (k x)) - (F (k x)).w) false)) enc encBits :=
    ComputableInPolyTime.delimit.comp (bitsAppend
      (bitsAppend (place_lift sid .main (R.addressWidth.comp hk) (addr_lift dom W.addr hk ha)) hv') hv)
  cases kind
  · exact mkEntry .addrH _ _ (W.h.ppt.comp (hk.prod (W.alg.padAdd.lift hk z (getPad false (!b)))))
      (bitsAppend (bitsAppend (bitsAppend row hb) tok) (getPad false b))
  · exact mkEntry .addrF _ _ (W.f.ppt.comp (hk.prod (W.alg.keySub.lift hk hK tok)))
      (bitsAppend (bitsAppend row hb) z)

theorem firstInstallWord_lift (sid : Sid) (W : WriteFields F D) (w : FieldWidths F D T)
    (R : HonestQPTReadWord.ReadFields F sid)
    {X : Type} {enc : X ↪ Word} {k : X → ℕ} {nonce keys : X → Word}
    (hk : ComputableInPolyTime k enc encUnary)
    (hn : ComputableInPolyTime nonce enc encBits) (hkeys : ComputableInPolyTime keys enc encBits) :
    ComputableInPolyTime (fun x => firstInstallWord sid W (k x) (nonce x) (keys x)) enc encBits := by
  let p := fst enc encUnary
  have step (kind b : Bool) := bitsFlatten
    (mapWithInput (ComputableInPolyTime.range.comp (w.rows.comp hk))
      (f := fun x j => firstEntryWord sid W (k x) j (nonce x) (keys x) kind b)
      (firstEntryWord_lift sid W w R kind b (hk.comp p) (snd enc encUnary) (hn.comp p) (hkeys.comp p)))
  exact bitsAppend (bitsAppend (step false false) (step false true)) (bitsAppend (step true false) (step true true))

end QromOT.BatchOT.Global.SimQPTExplicit
