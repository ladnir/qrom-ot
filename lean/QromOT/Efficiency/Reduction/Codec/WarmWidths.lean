import QromOT.Efficiency.Reduction.Codec.WarmWords

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields)
open HonestQPTFrame Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

structure WarmWidths (F : ℕ → Params) (D : ∀ k, Fields (F k)) : Prop where
  view : HasWidth (fun k => SimQPT.view (F k) (D k))
  flight : HasWidth (fun k => SimQPT.flight (F k) (D k))
  rPhase : HasWidth (fun k => rPhase (F k) (D k))

theorem warmWidths (w : FieldWidths F D T) : WarmWidths F D := by
  have ww : HasWidth (fun k => SimQPT.digestCode (F k)) := w.digest
  have bit : HasWidth (fun _ => zmod2Code) := const 1
  let tags := width_pi (width_pi bit (const 2)) w.checks
  let choices := width_pi bit w.n
  let pairs := width_pi (width_pi w.message (const 2)) w.n
  refine ⟨?_,?_,?_⟩
  · exact width_prod (flight1_width w) (width_prod (packet_width w) (width_prod ww
      (width_prod w.seed (width_prod tags (width_prod w.outSeed w.outSalt)))))
  · unfold SimQPT.flight
    apply width_tagged
    intro j
    fin_cases j
    · exact flight1_width w
    · exact ww
    · exact w.seed
    · exact flight4_width w
    · exact width_prod w.outSeed choices
    · exact width_prod w.outSalt pairs
  · unfold rPhase
    apply width_tagged
    intro j
    fin_cases j
    · exact const 0
    · exact const 0
    · exact const 0
    · exact const 0
    · exact width_pi w.message w.n
    · exact const 0

structure WarmWordPPT {X : Type} (i : X ↪ Word) (s : X → WarmWords) : Prop where
  view : ComputableInPolyTime (fun x => (s x).view) i encBits
  corr : ComputableInPolyTime (fun x => (s x).corr) i encBits
  pad : ComputableInPolyTime (fun x => (s x).pad) i encBits
  choice : ComputableInPolyTime (fun x => (s x).choice) i encBits
  msgs : ComputableInPolyTime (fun x => (s x).msgs) i encBits
  rPhase : ComputableInPolyTime (fun x => (s x).rPhase) i encBits
  sPhase : ComputableInPolyTime (fun x => (s x).sPhase) i encBits
  rOut : ComputableInPolyTime (fun x => (s x).rOut) i encBits
  sOut : ComputableInPolyTime (fun x => (s x).sOut) i encBits

theorem WarmWordPPT.pack {X : Type} {i : X ↪ Word} {s : X → WarmWords} (h : WarmWordPPT i s) :
    ComputableInPolyTime (fun x => (s x).pack) i encBits :=
  bitsAppend (bitsAppend (bitsAppend (bitsAppend (bitsAppend (bitsAppend (bitsAppend
    (bitsAppend h.view h.corr) h.pad) h.choice) h.msgs) h.rPhase) h.sPhase) h.rOut) h.sOut

theorem WarmWordPPT.comp {X Y : Type} {i : X ↪ Word} {j : Y ↪ Word} {s : X → WarmWords}
    (h : WarmWordPPT i s) {f : Y → X} (hf : ComputableInPolyTime f j i) :
    WarmWordPPT j (s ∘ f) :=
  ⟨h.view.comp hf,h.corr.comp hf,h.pad.comp hf,h.choice.comp hf,h.msgs.comp hf,
    h.rPhase.comp hf,h.sPhase.comp hf,h.rOut.comp hf,h.sOut.comp hf⟩

theorem warmRead_lift {X : Type} {i : X ↪ Word} {k : X → ℕ} {st : X → Word}
    (w : FieldWidths F D T) (hk : ComputableInPolyTime k i encUnary)
    (hs : ComputableInPolyTime st i encBits) :
    WarmWordPPT i (fun x => WarmWords.read (D (k x)) (st x)) := by
  let widths := warmWidths w
  let c := ((width_option (choices_width w)).comp hk)
  let p := ((width_option (width_pi (width_pi w.message (const 2)) w.n)).comp hk)
  let v := widths.view.comp hk
  let f := (width_option widths.flight).comp hk
  let r := widths.rPhase.comp hk
  let o₁ := unary_add' v c
  let o₂ := unary_add' o₁ p
  let o₃ := unary_add' o₂ c
  let o₄ := unary_add' o₃ p
  let o₅ := unary_add' o₄ r
  let o₆ := unary_add' o₅ (const 2)
  let o₇ := unary_add' o₆ f
  exact ⟨slice_lift hs (const 0) v,slice_lift hs v c,slice_lift hs o₁ p,slice_lift hs o₂ c,
    slice_lift hs o₃ p,slice_lift hs o₄ r,slice_lift hs o₅ (const 2),
    slice_lift hs o₆ f,slice_lift hs o₇ f⟩

end QromOT.BatchOT.Global.CertifiedFixedCodec
