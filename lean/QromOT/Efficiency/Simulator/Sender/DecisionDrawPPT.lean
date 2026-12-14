import QromOT.Efficiency.Simulator.Sender.DecisionCorePPT

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq BasisGates CertifiedNetworkCodecs CertifiedNetworkPorts HonestQPTState SimQPT
open HonestQPTField (Algebra Crypto Word)
open HonestQPTTags (CheckIndex)
open HonestQPTReadWord HonestQPTAddrWord
open HonestQPTFirst (LocalWidths)
open HonestQPTFrame (FieldWidths FieldValidity packet_width)
open CertifiedPartyUniform Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  {T : ∀ k, TapeFields (F k)}

theorem senderDrawWord_lift [∀ k, Nonempty (F k).OutSeed]
    (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (w : FieldWidths F D T) (v : FieldValidity F D T) (wa : LocalWidths F)
    (default : ∀ k, (F k).Seed)
    (hdefault : ComputableInPolyTime (fun k => word (F k).seedCode (default k)) encUnary encBits)
    (out : IsPPTOn encUnary encBits (fun k => word (D k).outSeed <$> ProbComp.uniform (F k).OutSeed))
    (bits : IsPPTOn encUnary encBits
      (fun k => word (rows (F k) zmod2Code) <$> ProbComp.uniform ((F k).Row → ZMod 2)))
    (corr : IsPPTOn encUnary encBits (fun k => word (choice (F k)) <$> ProbComp.uniform (F k).Choice))
    {X : Type} {enc : X ↪ Word} {k cap : X → ℕ} {digest keys flight : X → Word}
    (hk : ComputableInPolyTime k enc encUnary)
    (hd : ComputableInPolyTime digest enc encBits) (hK : ComputableInPolyTime keys enc encBits)
    (hf : ComputableInPolyTime flight enc encBits) :
    IsOraclePPTOn enc encBits (fun x => senderDrawWord D sid external R A B I default
      (k x) (cap x) (digest x) (keys x) (flight x)) := by
  let C := DeviceOperation ⊕ (imported D sid external).Channel
  let E := encProd enc encBits
  let E₂ := encProd E encBits
  let E₃ := encProd E₂ encBits
  let E₄ := encProd E₃ encBits
  let p₁ := fst enc encBits
  let p₂ := p₁.comp (fst E encBits)
  let p₃ := p₂.comp (fst E₂ encBits)
  let p₄ := p₃.comp (fst E₃ encBits)
  have ab := (out.preprocess hk).isOraclePPTOn (Operation := C)
  have raw := (bits.preprocess (hk.comp p₁)).isOraclePPTOn (Operation := C)
  have packet := bitsTakeWithInput hf ((packet_width w).comp hk)
  have tags := bitsDropWithInput hf ((packet_width w).comp hk)
  have aw := R.addressWidth.comp hk
  have bw := R.answerWidth.comp hk
  have hbind := receiver_read_word_ppt D sid external (aw.comp p₂) (bw.comp p₂) (w.digest.comp (hk.comp p₂))
    (place_lift sid .bind (aw.comp p₂) (packet.comp p₂))
  have hseed := receiver_read_word_ppt D sid external (aw.comp p₃) (bw.comp p₃) (w.seed.comp (hk.comp p₃))
    (place_lift sid .challenge (aw.comp p₃) (bitsAppend (hd.comp p₃) (snd E₂ encBits)))
  let q := fst E₃ encBits
  let normalizeSeed (t : ((X × Word) × Word) × Word) (raw : Word) :=
    word (F (k t.1.1.1)).seedCode (readWord (F (k t.1.1.1)).seedCode (default (k t.1.1.1)) raw)
  have hseed' := hseed.map_with (f := normalizeSeed)
    ((normalize_ppt (fun k => (F k).seedCode) default v.seed hdefault).comp
      ((hk.comp (p₃.comp q)).prod (snd E₃ encBits)))
  let g := fst E₂ encBits
  let j := fst E₃ encBits
  have body := senderDrawDecisionWord_lift D sid external R A B I w wa corr (hk.comp p₄)
    (hK.comp p₄) ((snd E encBits).comp (g.comp j)) (snd E₃ encBits) (packet.comp p₄) (tags.comp p₄)
    ((snd enc encBits).comp ((fst E encBits).comp (g.comp j)))
  exact ab.bind_with (raw.bind_with (hbind.bind_with (hseed'.bind_with body)))

end QromOT.BatchOT.Global.SimQPTExplicit
