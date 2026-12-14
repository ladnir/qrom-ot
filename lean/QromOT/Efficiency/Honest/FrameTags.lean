import QromOT.Efficiency.Honest.Frame

/-! Read and write the concrete tagged fields of the honest OT frame. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTFrame

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState

/-- Construct a tagged word with canonical right padding. -/
def tag (header body : Word) (width : ℕ) : Word :=
  header ++ body ++ List.replicate (width - header.length - body.length) false

theorem tag_length (h b : Word) (w : ℕ) (hs : h.length + b.length ≤ w) :
    (tag h b w).length = w := by
  simp only [tag,List.length_append,List.length_replicate]
  omega

theorem tag_ppt {α : Type} {input : α ↪ Word} {header body : α → Word} {w : α → ℕ}
    (hh : ComputableInPolyTime header input encBits) (hb : ComputableInPolyTime body input encBits)
    (hw : ComputableInPolyTime w input encUnary) :
    ComputableInPolyTime (fun x => tag (header x) (body x) (w x)) input encBits :=
  bitsAppend (bitsAppend hh hb) ((bitsReplicate false).comp
    (unary_sub' (unary_sub' hw (length_bits.comp hh)) (length_bits.comp hb)))

private theorem width_option {X : Type} (c : BitCode X) :
    (option c).width = c.width + 1 := by
  rw [option_width]
  omega

private def optFields (X : Type) : Fin 2 → Type := ![Unit,X]

private def optCodec {X : Type} (c : BitCode X) : (i : Fin 2) → BitCode (optFields X i) :=
  Fin.cases BitCode.unit (Fin.cases c (fun i => nomatch i))

theorem word_none {X : Type} (c : BitCode X) :
    word (option c) none = tag [false] [] (option c).width := by
  change List.ofFn ((option c).enc none) = _
  unfold option
  rw [BitCode.transfer_enc]
  change List.ofFn ((BitCode.tagged (optCodec c)).enc ⟨0,()⟩) = _
  rw [BitCode.taggedBy_enc,List.ofFn_fin_append,CertifiedPartyUniform.ofFn_padBits]
  · have h : BitCode.tagWidth 2 = 1 := by decide
    simp [tag, BitCode.natBits, BitCode.tagged, BitCode.taggedBy,optCodec,h]
    rfl
  · exact BitCode.le_supWidth _ _ _

theorem word_some {X : Type} (c : BitCode X) (x : X) :
    word (option c) (some x) = tag [true] (word c x) (option c).width := by
  change List.ofFn ((option c).enc (some x)) = _
  unfold option
  rw [BitCode.transfer_enc]
  change List.ofFn ((BitCode.tagged (optCodec c)).enc ⟨1,x⟩) = _
  rw [BitCode.taggedBy_enc,List.ofFn_fin_append,CertifiedPartyUniform.ofFn_padBits]
  · have h : BitCode.tagWidth 2 = 1 := by decide
    simp [tag, word, BitCode.natBits, BitCode.tagged, BitCode.taggedBy,optCodec,h]
    rfl
  · exact BitCode.le_supWidth _ _ _

theorem somePayload {X : Type} (c : BitCode X) (x : X) :
    (word (option c) (some x)).drop 1 = word c x := by
  simp [word_some, tag, width_option, CertifiedPartyUniform.length_word]

theorem isSomeWord {X : Type} (c : BitCode X) (x : Option X) :
    (word (option c) x).headD false = x.isSome := by
  cases x <;> simp [word_none,word_some,tag]

end QromOT.BatchOT.Global.HonestQPTFrame
