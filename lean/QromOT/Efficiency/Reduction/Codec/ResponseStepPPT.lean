import QromOT.Efficiency.Reduction.Codec.ResponseStep
import QromOT.Efficiency.Reduction.Codec.ResponseResultPPT

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTField HonestQPTTags
open HonestQPTState (TapeFields rows)
open HonestQPTFrame (FieldWidths recvTape_width packet_width phase_width message_width choices_width slice_lift)
open HonestQPTFirst (LocalWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}

theorem senderResponseStep_lift {X Y : Type} {enc : X ↪ Word} {i : Y ↪ Word}
    (sid : Sid) {eval : X → Word → Word}
    (he : ComputableInPolyTime (Function.uncurry eval) (encProd enc encBits) encBits)
    (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (w : FieldWidths F D T)
    (wa : LocalWidths F) (wc : HasWidth (fun k => senderCoins (F k) (T k) (D k)))
    (aw : ComputableInPolyTime (fun k => GlobalLayout.addressBits (F k) Sid) encUnary encUnary)
    (nw : ComputableInPolyTime (fun k => (F k).w) encUnary encUnary)
    {x : Y → X} {k : Y → ℕ} {st : Y → Word}
    (hx : ComputableInPolyTime x i enc) (hk : ComputableInPolyTime k i encUnary)
    (hs : ComputableInPolyTime st i encBits) :
    ComputableInPolyTime (fun y => senderResponseStep sid eval (x y) A B I (k y) (st y))
      i (encProd encBits encBits) := by
  let rw := (width_option (message_width w)).comp hk
  let inbox := slice_lift hs ((senderInOffset_ppt w wc).comp hk) rw
  let pw := (packet_width w).comp hk
  let p := slice_lift inbox (const 3) pw
  let q := fst i encUnary
  let j := snd i encUnary
  have hformat := allWithInput (ComputableInPolyTime.range.comp (w.rows.comp hk))
    (test := fun a j => B.format.run (k a,packetCt (F (k a)) (senderResponsePacket (T (k a)) (D (k a)) (st a)) j))
    (B.format.ppt.comp ((hk.comp q).prod (packetCt_lift w (hk.comp q) j (p.comp q))))
  let tw := (recvTape_width w).comp hk
  let tape := slice_lift hs (wc.comp hk) tw
  let phase := slice_lift hs ((senderPhaseOffset_ppt w wc).comp hk) ((phase_width w).comp hk)
  let digest := slice_lift phase (const 2) (w.digest.comp hk)
  let addr := aw.comp hk
  let bind := fixedRead_ppt sid .bind he hx addr (w.digest.comp hk) p
  let ρ := fixedRead_ppt sid .challenge he hx addr (w.seed.comp hk) (bitsAppend digest bind)
  let setup := fixedMain_lift sid he .setupShared aw nw wa hx hk (const [])
  let tweak := fixedMain_lift sid he .tweakExp aw nw wa hx hk ρ
  let exp := fixedMain_lift sid he .checkExp aw nw wa hx hk ρ
  have one : HasWidth (fun _ => zmod2Code) := const 1
  let bw := (SimQPT.width_rows one w.rows).comp hk
  let keys := slice_lift tape bw ((SimQPT.width_rows w.keygen w.rows).comp hk)
  let ow := unary_mul' (const 2) (w.offset.comp hk)
  let offsets := slice_lift p (w.salt.comp hk) ow
  let cts := bitsDropWithInput p (unary_add' (w.salt.comp hk) ow)
  let lab := packedLabels_lift A B w hk setup tweak keys cts (bitsTakeWithInput tape bw) offsets
  let salt := packetSalt_lift w hk p
  let tagWidth := (width_pi (width_pi one (const 2)) w.checks).comp hk
  let tags := slice_lift inbox (unary_add' (const 3) pw) tagWidth
  let y := fst i (encProd encBits (encProd encBits encBits))
  let args := snd i (encProd encBits (encProd encBits encBits))
  let l := (fst encBits (encProd encBits encBits)).comp args
  let rest := (snd encBits (encProd encBits encBits)).comp args
  let e := (fst encBits encBits).comp rest
  let z := (snd encBits encBits).comp rest
  let ok := fixedTagsOK_lift sid he A B I w aw nw wa (hx.comp y) (hk.comp y)
    (salt.comp y) z e l (tags.comp y)
  let α := bitsDropWithInput tape (unary_sub' tw (w.outSeed.comp hk))
  let co := unary_add' (unary_add' (wc.comp hk) tw) ((HonestQPTFrame.flight1_width w).comp hk)
  let σ := bitsDropWithInput (slice_lift hs co ((width_option (choices_width w)).comp hk)) (const 1)
  have branch := senderResponseResult_lift w wc (hk.comp y) (hs.comp y) l (α.comp y)
    (correctionWord_lift A B w (hk.comp y) (α.comp y) (σ.comp y) l) ok
  let computed := branch.comp (id'.prod (lab.prod (exp.prod ρ)))
  let abort := senderResponseResult_lift w wc hk hs (const []) (const []) (const []) (const false)
  exact hformat.ite computed abort

end QromOT.BatchOT.Global.CertifiedFixedCodec
