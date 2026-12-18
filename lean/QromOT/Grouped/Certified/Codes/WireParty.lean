import QromOT.Grouped.Certified.Codes.WireFields

/-! # W2b: the four-way party port presentation

The party port types `BatchInput (batch k)` and `OTOutput (batch k).Output` are the
generic batch-OT types at the four-way parameters, so the binary party codecs
(`CertifiedNetworkCodecs.partyRequest`, `partyReply`) and their uniform normalization
(`CertifiedPartyUniform.uniformNormalization`) apply verbatim with `fields`.
The party port lends nothing (`LP` is empty).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.Wire
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Turing.MultiTapeTM
open QromOT.BatchOTq FS.Growing
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform

/-- The party word port at parameter `k`: request `(i, x)` and reply `Option (OTOutput _)`. -/
abbrev partyWord (k : ℕ) :
    WordPort (Fin 2 × BatchInput (batch k)) (Option (OTOutput (batch k).Output)) :=
  CertifiedNetworkPorts.partyPort batch fields k

/-- The four-way party presentation (for `FourWay.partyPort`). -/
def party : Certified.PartyPort :=
  ⟨partyWords batch fields, fun _ _ => 0, fun _ _ => Equiv.equivOfIsEmpty _ _⟩

theorem party_words : party.words = partyWords batch fields := rfl

theorem party_card_eq (k : ℕ) (q : Fin 2 × BatchInput (batch k)) : party.card k q = 0 := rfl

theorem party_norm : party.words.UniformNormalization :=
  uniformNormalization batch fields n_count width_plain valid_plain

theorem party_card : HasLendCard 2 party.words party.card := ComputableInPolyTime.const 0

theorem width_partyRequest : HasWidth (fun k => partyRequest (batch k) (fields k)) :=
  width_prod (ComputableInPolyTime.const 1) (width_batchInput batch fields n_count width_plain)

theorem valid_partyRequest' : HasValidation (fun k => partyRequest (batch k) (fields k)) :=
  valid_partyRequest batch fields n_count width_plain valid_plain

theorem valid_partyReply' : HasValidation (fun k => partyReply (batch k) (fields k)) :=
  valid_partyReply batch fields n_count width_plain valid_plain

/-- Exact party reply width. -/
theorem partyReply_width' (k : ℕ) : (partyReply (batch k) (fields k)).width = 2 + n k * n k := by
  rw [partyReply_width]
  change 2 + n k * (bitsCode (n k)).width = _
  rw [bits_width]

theorem width_partyReply : HasWidth (fun k => partyReply (batch k) (fields k)) :=
  (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.unary_mul' n_ppt n_ppt)).of_enc_eq
    (fun k => congrArg encUnary (partyReply_width' k))

/-- Every party reply word has the fixed width `2 + n k * n k`. -/
theorem party_reply_length (k : ℕ) (q : Fin 2 × BatchInput (batch k))
    (r : Option (OTOutput (batch k).Output)) :
    (party.words.reply k q r).length = 2 + n k * n k := by
  change (List.ofFn ((partyReply (batch k) (fields k)).enc r)).length = _
  rw [List.length_ofFn, partyReply_width']

end QromOT.BatchOT.Grouped.Lattice.FourWay.Wire
