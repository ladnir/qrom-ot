import EchoOT.BatchOT.Global.M6SimQPTAddresses

/-! # Canonical word order and address-list lengths in receiver activations -/

noncomputable section
namespace EchoOT.BatchOT.Global.M6SimQPT

open EchoOT.BatchOTq Compact M6HonestQPTOrder
open Turing.MultiTapeTM

variable {P : Params}

theorem keysFirst_order (K : P.Flight1) (ρ : P.Seed) :
    canonicalWords ((keysFirst K ρ).map addrWord) =
      (readOrder (packetReads K ∪ tagReads ρ)).map addrWord := by
  rw [word_order, keysFirst_eq]

theorem keysSecond_order (idx : P.Check ≃ Fin (Fintype.card P.Check))
    (r : P.Row → P.L) (η : P.Salt) (K : P.Flight1) (ρ : P.Seed) (T : P.Table) :
    canonicalWords ((keysSecond idx r η K ρ T).map addrWord) =
      (readOrder (packetReads₂ K T ∪ receiverTagCells r η ρ T)).map addrWord := by
  rw [word_order, keysSecond_eq]

theorem correctionReads_order (r : P.Row → P.L) (ζ : P.OutSalt) (f5 : P.Flight5) :
    canonicalWords ((correctionReads r ζ f5).map addrWord) =
      (readOrder (receiverOutCells r ζ f5)).map addrWord := by
  rw [word_order, correctionReads_eq]

theorem receiver_addr_list_ppt {α : Type} {i : α ↪ List Bool}
    {P : α → Params} {S : (a : α) → Finset (P a).Addr}
    (enumerate : (a : α) → List (P a).Addr)
    (he : ∀ a, (enumerate a).toFinset = S a)
    (hc : ComputableInPolyTime (fun a => (enumerate a).map addrWord) i (encList encBits)) :
    ComputableInPolyTime (fun a => (readOrder (S a)).map addrWord) i (encList encBits) := by
  refine (canonicalWords_ppt.comp hc).of_enc_eq fun a => ?_
  exact congrArg (encList encBits) (by rw [Function.comp_apply, word_order, he])

end EchoOT.BatchOT.Global.M6SimQPT
