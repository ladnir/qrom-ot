import QromOT.Efficiency.Simulator.HonestState
import QromOT.Efficiency.Execution.PartyUniform

/-! # Uniform evaluation of the private controller's encoded state widths -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs
open HonestQPTState (TapeFields rows sendCoins)
open CertifiedPartyUniform Turing.MultiTapeTM

variable (F : ℕ → Params) (T : ∀ k, TapeFields (F k)) (D : ∀ k, Fields (F k))
  (H : ∀ k, RowHiding (F k)) (tail : ∀ k, BitCode (H k).Tail)

/-- Only dimensions and widths of the protocol's primitive encodings are
required to compute the widths of all four simulator states. -/
structure WidthFields : Prop where
  rows : ComputableInPolyTime (fun k => Fintype.card (F k).Row) encUnary encUnary
  checks : ComputableInPolyTime (fun k => Fintype.card (F k).Check) encUnary encUnary
  outputs : ComputableInPolyTime (fun k => (F k).n) encUnary encUnary
  digest : ComputableInPolyTime (fun k => (F k).wb) encUnary encUnary
  label : HasWidth (fun k => (F k).labCode)
  key : HasWidth (fun k => (F k).keyCode)
  pad : HasWidth (fun k => (F k).padCode)
  seed : HasWidth (fun k => (F k).seedCode)
  salt : HasWidth (fun k => (F k).saltCode)
  offset : HasWidth (fun k => (F k).offsetCode)
  outSalt : HasWidth (fun k => (F k).outSaltCode)
  rowCt : HasWidth (fun k => (F k).rowCtCode)
  odd : HasWidth (fun k => (T k).odd)
  enc : HasWidth (fun k => (T k).encryption)
  keygen : HasWidth (fun k => (T k).keygen)
  message : HasWidth (fun k => (D k).message)
  outSeed : HasWidth (fun k => (D k).outSeed)
  tail : HasWidth tail

variable {F T D H tail}

theorem width_transfer {X Y : ℕ → Type} {c : ∀ k, BitCode (X k)} {e : ∀ k, Y k ≃ X k}
    (hc : HasWidth c) : HasWidth (fun k => (c k).transfer (e k)) := hc

theorem width_both {X : ℕ → Type} {c : ∀ k, BitCode (X k)} (hc : HasWidth c) :
    HasWidth (fun k => both (c k)) :=
  width_pi hc (ComputableInPolyTime.const 2)

theorem width_rows {X : ℕ → Type} {c : ∀ k, BitCode (X k)} (hc : HasWidth c)
    (w : ComputableInPolyTime (fun k => Fintype.card (F k).Row) encUnary encUnary) :
    HasWidth (fun k => rows (F k) (c k)) := width_pi hc w

theorem width_checks {X : ℕ → Type} {c : ∀ k, BitCode (X k)} (hc : HasWidth c)
    (w : ComputableInPolyTime (fun k => Fintype.card (F k).Check) encUnary encUnary) :
    HasWidth (fun k => checks (F k) (D k) (c k)) := width_pi hc w

variable (w : WidthFields F T D H tail)
include w

theorem width_nonce : HasWidth (fun k => nonce (F k)) :=
  width_rows (width_prod w.key (width_prod (width_both w.pad) (width_both w.pad))) w.rows

theorem width_tags : HasWidth (fun k => checks (F k) (D k) (both zmod2Code)) :=
  width_checks (ComputableInPolyTime.const 2) w.checks

theorem width_pkt : HasWidth (fun k => packetCode (F k)) :=
  width_prod w.salt (width_prod w.offset (width_prod w.offset (width_rows w.rowCt w.rows)))

theorem width_f1 : HasWidth (fun k => flight1Code (F k)) :=
  width_rows (width_prod w.key (width_both w.pad)) w.rows

theorem width_f4 : HasWidth (fun k => flight4 (F k) (D k)) :=
  width_prod (width_pkt w) (width_tags w)

theorem width_f5 : HasWidth (fun k => flight5 (F k) (D k)) :=
  width_prod w.outSeed (width_pi (ComputableInPolyTime.const 1) w.outputs)

theorem width_pairs : HasWidth (fun k => pairs (F k) (D k)) :=
  width_pi (width_pi w.message (ComputableInPolyTime.const 2)) w.outputs

theorem width_f6 : HasWidth (fun k => flight6 (F k) (D k)) :=
  width_prod w.outSalt (width_pairs w)

theorem width_message : HasWidth (fun k => message (F k) (D k)) := by
  unfold message
  apply width_tagged
  intro i
  fin_cases i
  · exact width_f1 w
  · exact width_f4 w
  · exact width_f5 w
  · exact width_f6 w

theorem width_mail : HasWidth (fun k => mail (F k) (D k)) :=
  width_prod (width_option (width_message w)) (width_option (width_message w))

theorem width_senderStage : HasWidth (fun k => senderStage (F k)) := by
  unfold senderStage
  apply width_tagged
  intro i
  fin_cases i
  · exact ComputableInPolyTime.const 0
  · exact w.digest
  · exact width_prod (width_pi (ComputableInPolyTime.const 1) w.outputs)
      (width_prod w.label (width_pi w.label w.outputs))
  · exact ComputableInPolyTime.const 0

theorem width_senderMemory : HasWidth (fun k => senderMemory (F k) (T k) (D k)) :=
  width_prod (width_nonce w) (width_prod (width_rows (width_both w.keygen) w.rows)
    (width_prod (width_senderStage w) (width_mail w)))

theorem width_flight : HasWidth (fun k => flight (F k) (D k)) := by
  unfold flight
  apply width_tagged
  intro i
  fin_cases i
  · exact width_f1 w
  · exact w.digest
  · exact w.seed
  · exact width_f4 w
  · exact width_f5 w
  · exact width_f6 w

theorem width_receiverStage : HasWidth (fun k => receiverStage (F k) (D k)) := by
  unfold receiverStage
  apply width_tagged
  intro i
  fin_cases i
  · exact ComputableInPolyTime.const 0
  · exact width_f1 w
  · exact ComputableInPolyTime.const 0
  · exact width_f5 w

theorem width_receiverMemory : HasWidth (fun k => receiverMemory (F k) (T k) (D k)) := by
  let cols := width_rows w.label w.rows
  let coins := width_prod w.offset (width_prod w.offset (width_rows w.enc w.rows))
  let reply := width_option (width_flight w)
  let outputs := width_pi w.message w.outputs
  exact width_prod (width_prod cols (width_prod w.salt (width_prod coins (width_prod w.outSalt
    (width_prod w.digest (width_prod outputs (width_prod (width_receiverStage w)
      (width_prod reply (width_prod reply (width_option (width_pkt w)))))))))))
    (width_option (width_message w))

theorem width_passiveStage : HasWidth (fun k => passiveStage (F k) (D k)) := by
  unfold passiveStage
  apply width_tagged
  intro i
  have c : HasWidth (fun k => choice (F k)) :=
    width_pi (ComputableInPolyTime.const 1) w.outputs
  fin_cases i
  · exact ComputableInPolyTime.const 0
  · exact ComputableInPolyTime.const 0
  · exact ComputableInPolyTime.const 0
  · exact c
  · exact width_prod c (width_pairs w)
  · exact width_prod c (width_pairs w)

theorem width_passiveFresh : HasWidth (fun k => fresh (F k) (T k) (D k) (tail k)) := by
  let sender := width_prod (width_rows w.label w.rows) (width_prod w.odd
    (width_prod w.salt (width_prod w.offset (width_prod w.offset
      (width_prod (width_rows w.enc w.rows) w.outSalt)))))
  exact width_prod (width_nonce w) (width_prod w.seed (width_prod w.outSeed
    (width_prod sender (width_prod (width_rows (width_both w.tail) w.rows) (width_tags w)))))

theorem width_passiveActive : HasWidth (fun k => active (F k) (D k)) :=
  width_prod (width_prod (width_f1 w) (width_prod (width_pkt w) (width_prod w.digest
    (width_prod w.seed (width_prod (width_tags w) (width_prod w.outSeed w.outSalt))))))
    (width_passiveStage w)

theorem width_honestMemory : HasWidth (fun k => honestMemory (F k) (T k) (D k) (tail k)) := by
  unfold honestMemory
  apply width_tagged
  intro i
  fin_cases i
  · exact width_passiveFresh w
  · exact width_passiveActive w

theorem width_codeAt (C : Finset (Fin 2)) : HasWidth
    (fun k => codeAt (F k) (T k) (D k) (tail k) C) := by
  unfold codeAt HasWidth
  by_cases h₀ : C = ∅
  · simp only [h₀, dite_true, BitCode.transfer_width]
    exact width_honestMemory w
  by_cases hs : C = {0}
  · simp only [hs, dite_true]
    exact width_senderMemory w
  by_cases hr : C = {1}
  · simp only [hr, dite_true]
    exact width_receiverMemory w
  · simp only [h₀, hs, hr, dite_false, BitCode.transfer_width]
    exact width_mail w

end QromOT.BatchOT.Global.SimQPT
