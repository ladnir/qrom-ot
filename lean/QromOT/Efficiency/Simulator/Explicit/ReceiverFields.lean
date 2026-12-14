import QromOT.Efficiency.Simulator.Explicit.ReceiverSlots
import QromOT.Efficiency.Honest.Frame

/-! # Fixed native receiver coin, digest, and output slots -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact CertifiedNetworkCodecs CertifiedNetworkPorts SimQPT CertifiedPartyUniform
open HonestQPTState (TapeFields rows)
open HonestQPTFrame (slice slice_lift slice_append)
open Turing.MultiTapeTM ComputableInPolyTime

private theorem slice_chunks (chunks : List (List Bool)) (j : Fin chunks.length)
    (tail : List Bool) :
    slice (chunks.flatten ++ tail) ((chunks.take j.val).map List.length).sum chunks[j].length = chunks[j] := by
  induction chunks with
  | nil => exact Fin.elim0 j
  | cons u us ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · change slice (u ++ us.flatten ++ tail) 0 u.length = u
      simpa only [List.nil_append,List.length_nil,List.append_assoc] using slice_append [] u (us.flatten ++ tail)
    · change slice (u ++ us.flatten ++ tail) ((List.map List.length ((u :: us).take (j.val + 1))).sum)
        us[j].length = us[j]
      simp only [List.take_succ_cons,List.map_cons,List.sum_cons,List.append_assoc,slice]
      rw [← List.drop_drop,List.drop_left]
      exact ih j
variable {P : Params} (T : TapeFields P) (D : Fields P)

def receiverFieldWidths : List ℕ :=
  [(rows P P.labCode).width,P.saltCode.width,P.offsetCode.width,P.offsetCode.width,
    (rows P T.encryption).width,P.outSaltCode.width,(digestCode P).width,(output P D).width]

def receiverFieldWords (s : ReceiverCore.Memory P) : List (List Bool) :=
  [word (rows P P.labCode) s.r,word P.saltCode s.η,word P.offsetCode s.ξ.1,word P.offsetCode s.ξ.2.1,
    word (rows P T.encryption) s.ξ.2.2,word P.outSaltCode s.ζ,
    word (digestCode P) s.h,word (output P D) s.oM]

def receiverFieldSlice (j : Fin 8) (w : List Bool) : List Bool :=
  slice w ((receiverFieldWidths T D).take j.val).sum ((receiverFieldWidths T D)[j.val]?.getD 0)

theorem receiverFieldSlice_exact (s : ReceiverRuntime.Memory P) (j : Fin 8) :
    receiverFieldSlice T D j (word (receiverMemory P T D) s) = (receiverFieldWords T D s.core)[j.val]'(by exact j.isLt) := by
  let fields := receiverFieldWords T D s.core
  have hw : fields.map List.length = receiverFieldWidths T D := by
    simp only [fields,receiverFieldWords,receiverFieldWidths,List.map_cons,List.map_nil,length_word]
  have st : receiverStableWord D T s.core = fields.flatten := by
    simp only [receiverStableWord,fields,receiverFieldWords,receiverCoins,word_prod,List.flatten_cons,
      List.flatten_nil,List.append_assoc,List.append_nil]
  obtain ⟨core,box⟩ := s
  rw [receiver_memory_word D T,word_prod,receiver_core_layout,st,List.append_assoc]
  have hf := slice_chunks fields j (receiverControlWord D core ++ word (realReply P D) box)
  rw [receiverFieldSlice,← hw,← List.map_take]
  have hj : j.val < fields.length := j.isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some]
  exact hf

variable {F : ℕ → Params} {T' : ∀ k, TapeFields (F k)} {D' : ∀ k, Fields (F k)}
  {H : ∀ k, Receiver.Rows.RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}

theorem receiverFieldSlice_ppt (w : WidthFields F T' D' H tail) (j : Fin 8) :
    ComputableInPolyTime (fun x : ℕ × List Bool => receiverFieldSlice (T' x.1) (D' x.1) j x.2)
      (encProd encUnary encBits) encBits := by
  let a := width_rows w.label w.rows
  let b := w.salt
  let d := w.offset
  let e := width_rows w.enc w.rows
  let z := w.outSalt
  let h := w.digest
  let out := width_pi w.message w.outputs
  let p := fst encUnary encBits
  let t := snd encUnary encBits
  have h0 := const (encIn := encUnary) (encOut := encUnary) 0
  have h1 := unary_add' h0 a
  have h2 := unary_add' h1 b
  have h3 := unary_add' h2 d
  have h4 := unary_add' h3 d
  have h5 := unary_add' h4 e
  have h6 := unary_add' h5 z
  have h7 := unary_add' h6 h
  fin_cases j
  · exact (slice_lift t (h0.comp p) (a.comp p)).of_enc_eq (fun _ => rfl)
  · exact (slice_lift t (h1.comp p) (b.comp p)).of_enc_eq (fun x => by simp [receiverFieldSlice,receiverFieldWidths])
  · exact (slice_lift t (h2.comp p) (d.comp p)).of_enc_eq (fun x => by simp [receiverFieldSlice,receiverFieldWidths])
  · exact (slice_lift t (h3.comp p) (d.comp p)).of_enc_eq (fun x => by simp [receiverFieldSlice,receiverFieldWidths,Nat.add_assoc])
  · exact (slice_lift t (h4.comp p) (e.comp p)).of_enc_eq (fun x => by simp [receiverFieldSlice,receiverFieldWidths,Nat.add_assoc])
  · exact (slice_lift t (h5.comp p) (z.comp p)).of_enc_eq (fun x => by simp [receiverFieldSlice,receiverFieldWidths,Nat.add_assoc])
  · exact (slice_lift t (h6.comp p) (h.comp p)).of_enc_eq (fun x => by simp [receiverFieldSlice,receiverFieldWidths,Nat.add_assoc])
  · exact (slice_lift t (h7.comp p) (out.comp p)).of_enc_eq (fun x => by simp [receiverFieldSlice,receiverFieldWidths,Nat.add_assoc])

end QromOT.BatchOT.Global.SimQPTExplicit
