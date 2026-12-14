import QromOT.Efficiency.Reduction.Codec.WarmWidths
import QromOT.Efficiency.Reduction.Codec.WarmStep

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields)
open HonestQPTFrame Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

structure WarmViewPPT {X : Type} (i : X ↪ Word) (D : ∀ k, Fields (F k))
    (k : X → ℕ) (v : X → Word) : Prop where
  keys : ComputableInPolyTime (fun x => warmViewF1 (D (k x)) (v x)) i encBits
  pkt : ComputableInPolyTime (fun x => warmViewPkt (D (k x)) (v x)) i encBits
  dg : ComputableInPolyTime (fun x => warmViewDigest (D (k x)) (v x)) i encBits
  seed : ComputableInPolyTime (fun x => warmViewSeed (D (k x)) (v x)) i encBits
  tags : ComputableInPolyTime (fun x => warmViewTags (D (k x)) (v x)) i encBits
  outSeed : ComputableInPolyTime (fun x => warmViewOutSeed (D (k x)) (v x)) i encBits
  outSalt : ComputableInPolyTime (fun x => warmViewOutSalt (D (k x)) (v x)) i encBits

theorem warmView_lift {X : Type} {i : X ↪ Word} {k : X → ℕ} {v : X → Word}
    (w : FieldWidths F D T) (hk : ComputableInPolyTime k i encUnary)
    (hv : ComputableInPolyTime v i encBits) : WarmViewPPT i D k v := by
  let a := (flight1_width w).comp hk
  let b := (packet_width w).comp hk
  let c := w.digest.comp hk
  let d := w.seed.comp hk
  have bit : HasWidth (fun _ => zmod2Code) := const 1
  let e := (width_pi (width_pi bit (const 2)) w.checks).comp hk
  let f := w.outSeed.comp hk
  let off2 := unary_add' a b
  let off3 := unary_add' off2 c
  let off4 := unary_add' off3 d
  let off5 := unary_add' off4 e
  let off6 := unary_add' off5 f
  exact ⟨slice_lift hv (const 0) a,slice_lift hv a b,slice_lift hv off2 c,
    slice_lift hv off3 d,slice_lift hv off4 e,slice_lift hv off5 f,slice_lift hv off6 (w.outSalt.comp hk)⟩

theorem warmFlightPack_lift {X : Type} {i : X ↪ Word} {k : X → ℕ} {p : X → Word}
    (w : WarmWidths F D) (hk : ComputableInPolyTime k i encUnary)
    (j : Fin 6) (hp : ComputableInPolyTime p i encBits) :
    ComputableInPolyTime (fun x => warmFlightPack (D (k x)) j (p x)) i encBits :=
  bitsCons (const true) (tag_ppt (const (tagWord j)) hp (w.flight.comp hk))

theorem warmRPhasePack_lift {X : Type} {i : X ↪ Word} {k : X → ℕ} {p : X → Word}
    (w : WarmWidths F D) (hk : ComputableInPolyTime k i encUnary)
    (j : Fin 6) (hp : ComputableInPolyTime p i encBits) :
    ComputableInPolyTime (fun x => warmRPhasePack (D (k x)) j (p x)) i encBits :=
  tag_ppt (const (tagWord j)) hp (w.rPhase.comp hk)

theorem warmFlightHas_lift {X : Type} {i : X ↪ Word} {f : X → Word}
    (j : Fin 6) (hf : ComputableInPolyTime f i encBits) :
    ComputableInPolyTime (fun x => warmFlightHas (f x) j) i encBool :=
  decide_eq' (bitsTakeWithInput hf (const 4)) (const (true :: tagWord j))

theorem warmIdle_lift {X : Type} {i : X ↪ Word} {k : X → ℕ} {s : X → WarmWords}
    (w : WarmWidths F D) (hk : ComputableInPolyTime k i encUnary) (hs : WarmWordPPT i s) :
    ComputableInPolyTime (fun x => warmIdle (D (k x)) (s x)) i (encProd encBits encBits) :=
  ((bitsReplicate false).comp ((width_option w.flight).comp hk)).prod hs.pack

theorem warmSetSend_lift {X : Type} {i : X ↪ Word} {s : X → WarmWords} {out : X → Word}
    (hs : WarmWordPPT i s) (p : Passive.SPh) (ho : ComputableInPolyTime out i encBits) :
    ComputableInPolyTime (fun x => warmSetSend (s x) p (out x)) i (encProd encBits encBits) := by
  have h : WarmWordPPT i (fun x => {s x with sPhase := word sPhase p,sOut := out x}) :=
    ⟨hs.view,hs.corr,hs.pad,hs.choice,hs.msgs,hs.rPhase,const _,hs.rOut,ho⟩
  exact ho.prod h.pack

theorem warmSetRecv_lift {X : Type} {i : X ↪ Word} {k : X → ℕ} {s : X → WarmWords} {out : X → Word}
    (w : WarmWidths F D) (hk : ComputableInPolyTime k i encUnary)
    (hs : WarmWordPPT i s) (p : Fin 6) (ho : ComputableInPolyTime out i encBits) :
    ComputableInPolyTime (fun x => warmSetRecv (D (k x)) (s x) p (out x)) i (encProd encBits encBits) := by
  have h : WarmWordPPT i (fun x => {s x with rPhase := warmRPhasePack (D (k x)) p [],rOut := out x}) :=
    ⟨hs.view,hs.corr,hs.pad,hs.choice,hs.msgs,warmRPhasePack_lift w hk p (const []),hs.sPhase,ho,hs.sOut⟩
  exact ho.prod h.pack

end QromOT.BatchOT.Global.CertifiedFixedCodec
