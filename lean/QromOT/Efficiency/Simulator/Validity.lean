import QromOT.Efficiency.Simulator.Widths

/-! # Uniform validation of the private controller's encoded states -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs
open HonestQPTState (TapeFields rows sendCoins)
open CertifiedPartyUniform Turing.MultiTapeTM
open CertifiedSetupWords (getWord)

variable (F : ℕ → Params) (T : ∀ k, TapeFields (F k)) (D : ∀ k, Fields (F k))
  (H : ∀ k, RowHiding (F k)) (tail : ∀ k, BitCode (H k).Tail)

/-- Membership tests for scalar field encodings. Tuple layouts, tags, padding
and validity checks for the controller state are derived below. -/
structure FieldImages : Prop where
  label : HasValidation (fun k => (F k).labCode)
  key : HasValidation (fun k => (F k).keyCode)
  pad : HasValidation (fun k => (F k).padCode)
  seed : HasValidation (fun k => (F k).seedCode)
  salt : HasValidation (fun k => (F k).saltCode)
  offset : HasValidation (fun k => (F k).offsetCode)
  outSalt : HasValidation (fun k => (F k).outSaltCode)
  rowCt : HasValidation (fun k => (F k).rowCtCode)
  odd : HasValidation (fun k => (T k).odd)
  enc : HasValidation (fun k => (T k).encryption)
  keygen : HasValidation (fun k => (T k).keygen)
  message : HasValidation (fun k => (D k).message)
  outSeed : HasValidation (fun k => (D k).outSeed)
  tail : HasValidation tail

variable {F T D H tail}

theorem valid_bits {len : ℕ → ℕ} (width : ComputableInPolyTime len encUnary encUnary) :
    HasValidation (fun k => BitCode.bits (len k)) := by
  have hk : ComputableInPolyTime (Prod.fst : SizedWord → ℕ) encSizedWord encUnary :=
    ComputableInPolyTime.fst _ _
  have hs : ComputableInPolyTime (Prod.snd : SizedWord → List Bool) encSizedWord encBits :=
    ComputableInPolyTime.snd _ _
  apply (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_bits_comp hs) (width.comp hk)).of_enc_eq
  intro x
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, inCode_iff]
  constructor
  · rintro ⟨a, ha⟩
    rw [← ha]
    exact List.length_ofFn
  · intro h
    exact ⟨getWord _ x.2, ofFn_getWord h⟩

theorem valid_both {X : ℕ → Type} {c : ∀ k, BitCode (X k)}
    (v : HasValidation c) (w : HasWidth c) : HasValidation (fun k => both (c k)) :=
  valid_transfer _ _ (valid_pi v w (ComputableInPolyTime.const 2))

theorem valid_rows {X : ℕ → Type} {c : ∀ k, BitCode (X k)}
    (v : HasValidation c) (w : HasWidth c)
    (n : ComputableInPolyTime (fun k => Fintype.card (F k).Row) encUnary encUnary) :
    HasValidation (fun k => rows (F k) (c k)) :=
  valid_transfer _ _ (valid_pi v w n)

theorem valid_checks {X : ℕ → Type} {c : ∀ k, BitCode (X k)}
    (v : HasValidation c) (w : HasWidth c)
    (n : ComputableInPolyTime (fun k => Fintype.card (F k).Check) encUnary encUnary) :
    HasValidation (fun k => checks (F k) (D k) (c k)) :=
  valid_transfer _ _ (valid_pi v w n)

variable (w : WidthFields F T D H tail) (v : FieldImages F T D H tail)
include w v

theorem valid_nonce : HasValidation (fun k => nonce (F k)) := by
  let vv := valid_both v.pad w.pad
  let vw := width_both w.pad
  exact valid_rows (valid_prod v.key (valid_prod vv vv vw) w.key)
    (width_prod w.key (width_prod vw vw)) w.rows

omit v in
theorem valid_tags : HasValidation (fun k => checks (F k) (D k) (both zmod2Code)) :=
  valid_checks (valid_both (valid_const zmod2Code) (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.const 2) w.checks

theorem valid_pkt : HasValidation (fun k => packetCode (F k)) :=
  valid_prod v.salt (valid_prod v.offset
    (valid_prod v.offset (valid_rows v.rowCt w.rowCt w.rows) w.offset) w.offset) w.salt

theorem valid_f1 : HasValidation (fun k => flight1Code (F k)) :=
  valid_rows (valid_prod v.key (valid_both v.pad w.pad) w.key)
    (width_prod w.key (width_both w.pad)) w.rows

theorem valid_f4 : HasValidation (fun k => flight4 (F k) (D k)) :=
  valid_prod (valid_pkt w v) (valid_tags w) (width_pkt w)

omit v in
theorem valid_choice : HasValidation (fun k => choice (F k)) :=
  valid_pi (valid_const zmod2Code) (ComputableInPolyTime.const 1) w.outputs

theorem valid_f5 : HasValidation (fun k => flight5 (F k) (D k)) :=
  valid_prod v.outSeed (valid_choice w) w.outSeed

theorem valid_pairs : HasValidation (fun k => pairs (F k) (D k)) :=
  valid_pi (valid_pi v.message w.message (ComputableInPolyTime.const 2))
    (width_pi w.message (ComputableInPolyTime.const 2)) w.outputs

theorem valid_f6 : HasValidation (fun k => flight6 (F k) (D k)) :=
  valid_prod v.outSalt (valid_pairs w v) w.outSalt

theorem valid_message : HasValidation (fun k => message (F k) (D k)) := by
  unfold message
  apply valid_transfer
  apply valid_tagged <;> intro i <;> fin_cases i
  · exact valid_f1 w v
  · exact valid_f4 w v
  · exact valid_f5 w v
  · exact valid_f6 w v
  · exact width_f1 w
  · exact width_f4 w
  · exact width_f5 w
  · exact width_f6 w

theorem valid_mail : HasValidation (fun k => mail (F k) (D k)) :=
  valid_prod (valid_option (valid_message w v) (width_message w))
    (valid_option (valid_message w v) (width_message w)) (width_option (width_message w))

omit v in
theorem valid_digest : HasValidation (fun k => digestCode (F k)) :=
  valid_transfer _ _ (valid_bits w.digest)

theorem valid_senderStage : HasValidation (fun k => senderStage (F k)) := by
  unfold senderStage
  apply valid_transfer
  apply valid_tagged <;> intro i <;> fin_cases i
  · exact valid_const BitCode.unit
  · exact valid_digest w
  · exact valid_transfer _ _ (valid_prod (valid_choice w)
      (valid_prod v.label (valid_pi v.label w.label w.outputs) w.label)
      (width_pi (ComputableInPolyTime.const 1) w.outputs))
  · exact valid_const BitCode.unit
  · exact ComputableInPolyTime.const 0
  · exact w.digest
  · exact width_prod (width_pi (ComputableInPolyTime.const 1) w.outputs)
      (width_prod w.label (width_pi w.label w.outputs))
  · exact ComputableInPolyTime.const 0

theorem valid_senderMemory : HasValidation (fun k => senderMemory (F k) (T k) (D k)) :=
  valid_transfer _ _ (valid_prod (valid_nonce w v)
    (valid_prod (valid_transfer _ _ (valid_rows (valid_both v.keygen w.keygen)
        (width_both w.keygen) w.rows))
      (valid_prod (valid_senderStage w v) (valid_mail w v) (width_senderStage w))
      (width_rows (width_both w.keygen) w.rows)) (width_nonce w))

theorem valid_flight : HasValidation (fun k => flight (F k) (D k)) := by
  unfold flight
  apply valid_transfer
  apply valid_tagged <;> intro i <;> fin_cases i
  · exact valid_f1 w v
  · exact valid_digest w
  · exact v.seed
  · exact valid_f4 w v
  · exact valid_f5 w v
  · exact valid_f6 w v
  · exact width_f1 w
  · exact w.digest
  · exact w.seed
  · exact width_f4 w
  · exact width_f5 w
  · exact width_f6 w

theorem valid_receiverStage : HasValidation (fun k => receiverStage (F k) (D k)) := by
  unfold receiverStage
  apply valid_transfer
  apply valid_tagged <;> intro i <;> fin_cases i
  · exact valid_const BitCode.unit
  · exact valid_f1 w v
  · exact valid_const BitCode.unit
  · exact valid_f5 w v
  · exact ComputableInPolyTime.const 0
  · exact width_f1 w
  · exact ComputableInPolyTime.const 0
  · exact width_f5 w

theorem valid_receiverMemory : HasValidation (fun k => receiverMemory (F k) (T k) (D k)) := by
  let cols := valid_rows v.label w.label w.rows
  let coins := valid_prod v.offset (valid_prod v.offset (valid_rows v.enc w.enc w.rows) w.offset) w.offset
  let coinW := width_prod w.offset (width_prod w.offset (width_rows w.enc w.rows))
  let reply := valid_option (valid_flight w v) (width_flight w)
  let replyW := width_option (width_flight w)
  let outputs := valid_pi v.message w.message w.outputs
  let stage := valid_receiverStage w v
  let v₉ := valid_prod reply (valid_option (valid_pkt w v) (width_pkt w)) replyW
  let v₈ := valid_prod reply v₉ replyW
  let v₇ := valid_prod stage v₈ (width_receiverStage w)
  let v₆ := valid_prod outputs v₇ (width_pi w.message w.outputs)
  let v₅ := valid_prod (valid_digest w) v₆ w.digest
  let v₄ := valid_prod v.outSalt v₅ w.outSalt
  let v₃ := valid_prod coins v₄ coinW
  let v₂ := valid_prod v.salt v₃ w.salt
  exact valid_transfer _ _ (valid_prod
    (valid_transfer _ _ (valid_prod cols v₂ (width_rows w.label w.rows)))
    (valid_option (valid_message w v) (width_message w))
    (width_prod (width_rows w.label w.rows) (width_prod w.salt (width_prod coinW
      (width_prod w.outSalt (width_prod w.digest (width_prod (width_pi w.message w.outputs)
      (width_prod (width_receiverStage w) (width_prod replyW
      (width_prod replyW (width_option (width_pkt w))))))))))))

theorem valid_passiveStage : HasValidation (fun k => passiveStage (F k) (D k)) := by
  unfold passiveStage
  apply valid_transfer
  apply valid_tagged <;> intro i <;> fin_cases i
  · exact valid_const BitCode.unit
  · exact valid_const BitCode.unit
  · exact valid_const BitCode.unit
  · exact valid_choice w
  · exact valid_prod (valid_choice w) (valid_pairs w v) (width_pi (ComputableInPolyTime.const 1) w.outputs)
  · exact valid_prod (valid_choice w) (valid_pairs w v) (width_pi (ComputableInPolyTime.const 1) w.outputs)
  · exact ComputableInPolyTime.const 0
  · exact ComputableInPolyTime.const 0
  · exact ComputableInPolyTime.const 0
  · exact width_pi (ComputableInPolyTime.const 1) w.outputs
  · exact width_prod (width_pi (ComputableInPolyTime.const 1) w.outputs) (width_pairs w)
  · exact width_prod (width_pi (ComputableInPolyTime.const 1) w.outputs) (width_pairs w)

theorem valid_passiveFresh : HasValidation (fun k => fresh (F k) (T k) (D k) (tail k)) := by
  let vc := valid_prod (valid_rows v.label w.label w.rows) (valid_prod v.odd
    (valid_prod v.salt (valid_prod v.offset (valid_prod v.offset
      (valid_prod (valid_rows v.enc w.enc w.rows) v.outSalt (width_rows w.enc w.rows))
      w.offset) w.offset) w.salt) w.odd) (width_rows w.label w.rows)
  let wc := width_prod (width_rows w.label w.rows) (width_prod w.odd (width_prod w.salt
    (width_prod w.offset (width_prod w.offset (width_prod (width_rows w.enc w.rows) w.outSalt)))))
  let vs := valid_prod (valid_rows (valid_both v.tail w.tail) (width_both w.tail) w.rows)
    (valid_tags w) (width_rows (width_both w.tail) w.rows)
  exact valid_transfer _ _ (valid_prod (valid_nonce w v) (valid_prod v.seed (valid_prod v.outSeed
    (valid_prod (valid_transfer _ _ vc) vs wc) w.outSeed) w.seed) (width_nonce w))

theorem valid_passiveActive : HasValidation (fun k => active (F k) (D k)) := by
  let v' := valid_prod (valid_f1 w v) (valid_prod (valid_pkt w v) (valid_prod (valid_digest w)
    (valid_prod v.seed (valid_prod (valid_tags w) (valid_prod v.outSeed v.outSalt w.outSeed) (width_tags w))
      w.seed) w.digest) (width_pkt w)) (width_f1 w)
  have wd : HasWidth (fun k => digestCode (F k)) := w.digest
  let w' := width_prod (width_f1 w) (width_prod (width_pkt w) (width_prod wd
    (width_prod w.seed (width_prod (width_tags w) (width_prod w.outSeed w.outSalt)))))
  exact valid_transfer _ _ (valid_prod (valid_transfer _ _ v') (valid_passiveStage w v) w')

theorem valid_honestMemory : HasValidation (fun k => honestMemory (F k) (T k) (D k) (tail k)) := by
  unfold honestMemory
  apply valid_transfer
  apply valid_tagged <;> intro i <;> fin_cases i
  · exact valid_passiveFresh w v
  · exact valid_passiveActive w v
  · exact width_passiveFresh w
  · exact width_passiveActive w

theorem valid_codeAt (C : Finset (Fin 2)) :
    HasValidation (fun k => codeAt (F k) (T k) (D k) (tail k) C) := by
  unfold codeAt
  by_cases h₀ : C = ∅
  · simp only [h₀,dite_true]
    exact valid_transfer _ _ (valid_honestMemory w v)
  by_cases hs : C = {0}
  · simp only [hs,dite_true]
    exact valid_transfer _ _ (valid_senderMemory w v)
  by_cases hr : C = {1}
  · simp only [hr,dite_true]
    exact valid_transfer _ _ (valid_receiverMemory w v)
  · simp only [h₀,hs,hr,dite_false]
    exact valid_transfer _ _ (valid_mail w v)

end QromOT.BatchOT.Global.SimQPT
