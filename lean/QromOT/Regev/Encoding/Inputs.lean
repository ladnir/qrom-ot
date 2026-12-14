import QromOT.Regev.Encoding.Algebra
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-! Uniform widths and image membership for the native hash input codecs. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.RegevField

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open FS.Growing QromOT.BatchOTq CertifiedPartyUniform
open HonestQPTFrame
open HonestQPTAddrWord (indexWidth)
open CertifiedNetworkPorts (word)

variable (R : Row)

theorem inputWidth (d : Dom) : HasWidth (fun k => inCode (params R k) d) := by
  let w := fieldWidths R
  have wr : HasWidth (fun k => rowCode (params R k)) := indexWidth w.rows
  have wj : HasWidth (fun k => outIxCode (params R k)) := indexWidth w.n
  have wc : HasWidth (fun k => (params R k).checkCode) := indexWidth checks_ppt
  have wb : HasWidth (fun _ => zmod2Code) := const 1
  cases d
  · exact wr
  · exact const 0
  · exact width_prod wr (width_prod wb (width_prod w.key w.pad))
  · exact width_prod wr (width_prod wb w.pad)
  · exact w.seed
  · exact w.seed
  · exact width_prod w.salt (width_prod w.seed (width_prod wc (width_prod wb w.label)))
  · exact width_prod w.outSalt (width_prod wj (width_prod wb w.label))

theorem ofBits_eq_bitsVal {w : ℕ} (u : Fin w → Bool) :
    ofBits (List.ofFn u) = BitCode.bitsVal u := by
  rw [ofBits_ofFn, BitCode.bitsVal, BitString.toNat_equivBitVec_eq_equivFin]

theorem finValidity {n w : ℕ → ℕ} (fit : ∀ k, n k ≤ 2 ^ w k)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary) :
    HasValidation (fun k => BitCode.fin (n k) (w k) (fit k)) := by
  have hk := ComputableInPolyTime.fst encUnary encBits
  have hb := ComputableInPolyTime.snd encUnary encBits
  unfold HasValidation
  apply ((decide_eq' (length_bits_comp hb) (hw.comp hk)).bool_and'
    (binary_lt' (bitsToNat.comp hb) (unary_to_binary.comp (hn.comp hk)))).of_enc_eq
  rintro ⟨k, v⟩
  congr 1
  change CertifiedSetupWords.inCode (word (BitCode.fin (n k) (w k) (fit k))) v =
    (decide (v.length = w k) && decide (ofBits v < n k))
  by_cases h : v.length = w k
  · rw [code_valid_at_width _ _ h, decide_eq_true h, Bool.true_and]
    have hv : List.ofFn (CertifiedSetupWords.getWord (w k) v) = v := ofFn_getWord h
    have hval := (congrArg ofBits hv).symm.trans (ofBits_eq_bitsVal _)
    rw [hval]
    change (if p : BitCode.bitsVal (CertifiedSetupWords.getWord (w k) v) < n k then
      some (⟨_, p⟩ : Fin (n k)) else none).isSome =
      decide (BitCode.bitsVal (CertifiedSetupWords.getWord (w k) v) < n k)
    split <;> simp_all
  · rw [decide_eq_false h, Bool.false_and]
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨x, hx⟩ := (inCode_iff _ _).mp he
    exact h ((congrArg List.length hx).symm.trans (length_word _ _))

theorem inputValidity (d : Dom) : HasValidation (fun k => inCode (params R k) d) := by
  let w := fieldWidths R
  let v := fieldValidity R
  have wr : HasWidth (fun k => rowCode (params R k)) := indexWidth w.rows
  have wb : HasWidth (fun _ => zmod2Code) := const 1
  have vrow : HasValidation (fun k => rowCode (params R k)) :=
    valid_transfer _ _ (finValidity _ w.rows (indexWidth w.rows))
  have vout : HasValidation (fun k => outIxCode (params R k)) :=
    finValidity _ w.n (indexWidth w.n)
  have vcheck : HasValidation (fun k => (params R k).checkCode) :=
    finValidity (fun k => Nat.le_pow_clog Nat.one_lt_two (checks k)) checks_ppt (indexWidth checks_ppt)
  have vbit : HasValidation (fun _ => zmod2Code) := valid_const _
  cases d
  · exact vrow
  · exact valid_const _
  · exact valid_prod vrow (valid_prod vbit (valid_prod v.key v.pad w.key) wb) wr
  · exact valid_prod vrow (valid_prod vbit v.pad wb) wr
  · exact v.seed
  · exact v.seed
  · exact valid_prod v.salt
      (valid_prod v.seed (valid_prod vcheck (valid_prod vbit v.label wb) (indexWidth checks_ppt)) w.seed)
      w.salt
  · exact valid_prod v.outSalt (valid_prod vout (valid_prod vbit v.label wb) (indexWidth w.n)) w.outSalt

theorem packetWidth : HasWidth (fun k => packetCode (params R k)) :=
  packet_width (fieldWidths R)

theorem packetValidity : HasValidation (fun k => packetCode (params R k)) :=
  valid_packet (fieldWidths R) (fieldValidity R)

theorem flight1Width : HasWidth (fun k => flight1Code (params R k)) :=
  flight1_width (fieldWidths R)

theorem flight1Validity : HasValidation (fun k => flight1Code (params R k)) :=
  valid_flight1 (fieldWidths R) (fieldValidity R)

theorem digestsWidth : HasWidth (fun k => digestsCode (digest k)) :=
  width_prod digest_ppt digest_ppt

theorem digestsValidity : HasValidation (fun k => digestsCode (digest k)) := by
  have v : HasValidation (fun k => (BitCode.bits (digest k)).transfer (bitVecEquiv (digest k))) :=
    valid_transfer _ _ (SimQPT.valid_bits digest_ppt)
  exact valid_prod v v digest_ppt

end QromOT.BatchOT.Global.RegevField
