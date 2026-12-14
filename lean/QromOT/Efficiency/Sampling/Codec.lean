import QromOT.Efficiency.Sampling.Controller

/-! # One uniform state codec for both key tests

The challenge and the framed coefficient bank are immutable. The raw suffix
is the classical controller's state. Its additive growth bound is therefore
also a bound on the combined state, regardless of the header length.
-/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Crypto Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open FullParallel Turing.MultiTapeTM ComputableInPolyTime CertifiedPrefix CertifiedHash
open Cslib.Encoding (undelimit dropDelimited undelimit_delimit_append dropDelimited_delimit_append)

variable {F : ℕ → Params} (port : CertifiedSender.KeyReplyPort F)

def joinHeader (k : ℕ) (x : Header (F k)) (m : List Bool) : List Bool :=
  pack (port.reply k .challenge x.2) (pack (encList queryEncoding x.1) m)

@[simp] theorem parse_join (k : ℕ) (x : Header (F k)) (m : List Bool) :
    parseHeader port k (joinHeader port k x m) = x :=
  parseHeader_eq _ _ _ _

@[simp] theorem payload_join (k : ℕ) (x : Header (F k)) (m : List Bool) :
    payload (joinHeader port k x m) = m := payload_pack _ _ _

theorem joinHeader_length (k : ℕ) (x : Header (F k)) (m : List Bool) :
    (joinHeader port k x m).length = 2 * (port.reply k .challenge x.2).length + 1 +
      (2 * (encList queryEncoding x.1).length + 1 + m.length) := by
  simp only [joinHeader,pack,length_encProd,encBits_apply]

def stateHeader {k : ℕ} {B : Header (F k) → Type}
    (codec : ∀ x, WordCodec (B x)) : WordCodec (Σ x, B x) :=
  let w := fun s : Σ x, B x => joinHeader port k s.1 ((codec s.1).enc s.2)
  let read := fun a : List Bool => (⟨parseHeader port k a,
    (codec (parseHeader port k a)).decode (payload a)⟩ : Σ x, B x)
  have h : Function.LeftInverse read w := by
    rintro ⟨x,m⟩
    simp only [read,w,payload_join]
    refine (congrArg (fun y => (⟨y,(codec y).decode ((codec x).enc m)⟩ : Σ x, B x))
      (parse_join port k x ((codec x).enc m))).trans ?_
    rw [(codec x).decode_enc]
  ⟨⟨w,h.injective⟩,read,h⟩

private theorem only_channel (k : ℕ) :
    port.channel k .challenge = port.channel 0 .challenge := by
  let c := port.channel 0 .challenge
  have h := (port.request_decodeQuery k c []).1
  cases he : port.decodeQuery k c []
  rw [he] at h
  exact h

theorem joinParsed_ppt {X : Type} {e : X ↪ List Bool} {k : X → ℕ} {a m : X → List Bool}
    (hn : port.UniformNormalization) (hk : ComputableInPolyTime k e encUnary)
    (ha : ComputableInPolyTime a e encBits) (hm : ComputableInPolyTime m e encBits) :
    ComputableInPolyTime (fun x => joinHeader port (k x) (parseHeader port (k x) (a x)) (m x))
      e encBits := by
  have h := hn.reply.comp (hk.prod ((ComputableInPolyTime.const
    (encOut := encFinite port.Channel) (port.channel 0 .challenge)).prod
    (ComputableInPolyTime.undelimit.comp ha)))
  refine (h.prod ((bankInput_ppt.comp ha).prod hm)).of_enc_eq ?_
  intro x
  simp only [joinHeader,parseHeader,pack,port.reply_decodeReply,only_channel port (k x),
    Function.comp_apply,encProd_apply,encBits_apply]

theorem stateHeader_ppt (B : ∀ k, Header (F k) → Type)
    (codec : ∀ k x, WordCodec (B k x)) (hn : port.UniformNormalization)
    (hc : ComputableInPolyTime (fun x : ℕ × List Bool =>
      let c := codec x.1 (parseHeader port x.1 x.2)
      c.enc (c.decode (payload x.2))) (encProd encUnary encBits) encBits) :
    ComputableInPolyTime (fun x : PPTParam 0 × List Bool =>
      let c := stateHeader port (codec x.1.secParam)
      c.enc (c.decode x.2)) (encProd (encPPTParam 0) encBits) encBits := by
  have hk : ComputableInPolyTime (fun x : PPTParam 0 × List Bool => x.1.secParam)
      (encProd (encPPTParam 0) encBits) encUnary := by fun_prop
  exact joinParsed_ppt port hn hk (snd _ _) (hc.comp (hk.prod (snd _ _)))

end QromOT.BatchOT.Global.CertifiedFixed
