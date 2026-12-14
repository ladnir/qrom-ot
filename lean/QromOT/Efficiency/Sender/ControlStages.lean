import QromOT.Efficiency.Sender.ControlState

/-! # The stage and correction encodings -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace QromOT.BatchOT.Global.CertifiedSenderControl

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkPorts CertifiedNetworkCodecs
open HonestQPTFrame HonestQPTState CertifiedPartyUniform SimQPT SimQPTExplicit
open Turing.MultiTapeTM ComputableInPolyTime
open CertifiedFixedCodec.PassiveSchedule (noMessage noMessage_exact)
open CertifiedFixedCodec (word_transfer)

variable {P : Params} {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, RowHiding (F k)} {tl : ∀ k, BitCode (H k).Tail}
  {X : Type} {e : X ↪ Word} {k : X → ℕ} {s : X → Word}

theorem start_word :
    word (senderStage P) (.start) = tag [false,false] [] (senderStage P).width := by
  let sf : Fin 4 → Type := ![Unit,BitVec P.wb,Sender.SimFin P,Unit]
  let sc : (j : Fin 4) → BitCode (sf j) := Fin.cases BitCode.unit
    (Fin.cases (digestCode P) (Fin.cases (simFin P) (Fin.cases BitCode.unit (fun j => nomatch j))))
  change word (BitCode.tagged sc) ⟨(0 : Fin 4),()⟩ = _
  rw [word_tagged (A := fun _ => sc) 0 0 ()]
  have hh : tagWord (0 : Fin 4) = [false,false] := by decide
  have hw : (senderStage P).width = 2 + BitCode.supWidth (Equiv.refl _) sc := rfl
  rw [hh,hw]
  simp only [tag,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel_left]
  rfl

theorem waiting_word (f : Sender.SimFin P) :
    word (senderStage P) (.waiting f) = tag [false,true] (word (simFin P) f) (senderStage P).width := by
  let sf : Fin 4 → Type := ![Unit,BitVec P.wb,Sender.SimFin P,Unit]
  let sc : (j : Fin 4) → BitCode (sf j) := Fin.cases BitCode.unit
    (Fin.cases (digestCode P) (Fin.cases (simFin P) (Fin.cases BitCode.unit (fun j => nomatch j))))
  change word (BitCode.tagged sc) ⟨(2 : Fin 4),f⟩ = _
  rw [word_tagged (A := fun _ => sc) 0 2 f]
  have hh : tagWord (2 : Fin 4) = [false,true] := by decide
  have hw : (senderStage P).width = 2 + BitCode.supWidth (Equiv.refl _) sc := rfl
  rw [hh,hw]
  simp only [tag,CertifiedPartyUniform.length_word,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel_left]
  rfl

theorem done_word :
    word (senderStage P) (.done) = tag [true,true] [] (senderStage P).width := by
  let sf : Fin 4 → Type := ![Unit,BitVec P.wb,Sender.SimFin P,Unit]
  let sc : (j : Fin 4) → BitCode (sf j) := Fin.cases BitCode.unit
    (Fin.cases (digestCode P) (Fin.cases (simFin P) (Fin.cases BitCode.unit (fun j => nomatch j))))
  change word (BitCode.tagged sc) ⟨(3 : Fin 4),()⟩ = _
  rw [word_tagged (A := fun _ => sc) 0 3 ()]
  have hh : tagWord (3 : Fin 4) = [true,true] := by decide
  have hw : (senderStage P).width = 2 + BitCode.supWidth (Equiv.refl _) sc := rfl
  rw [hh,hw]
  simp only [tag,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel_left]
  rfl

theorem done_exact (T : TapeFields P) (D : Fields P) (m : SenderRuntime.Memory P) :
    done T D (state T D m) = result T D (none,{m with phase := .done}) := by
  obtain ⟨n,k,_,a,b⟩ := getState T D m
  rw [done,set,a,b,n,k,noMessage_exact,← done_word,result,word_prod]
  simp only [senderMemory,word_transfer,Equiv.coe_fn_mk,word_prod]

def finish (T : TapeFields P) (D : Fields P) (st r : Word) :=
  let seed := (r.drop 1).take D.outSeed.width
  let fin := ((r.drop 1).drop D.outSeed.width).take (simFin P).width
  let u := fin.take (choice P).width
  let msg := encodeMessage P D [false,true] (seed ++ u)
  msg ++ set T st (tag [false,true] fin (senderStage P).width) (inbox T D st) msg

abbrev returned (P : Params) (D : Fields P) := option (D.outSeed.prod (simFin P))

theorem finish_exact (T : TapeFields P) (D : Fields P) (m : SenderRuntime.Memory P)
    (a : P.OutSeed) (f : Sender.SimFin P) :
    finish T D (state T D m) (word (returned P D) (some (a,f))) =
      let msg := some (FS.Message.correction (a,f.u))
      result T D (msg,{m with phase := .waiting f,fromReceiver := msg}) := by
  obtain ⟨n,k,_,b,_⟩ := getState T D m
  have he : word (returned P D) (some (a,f)) =
      [true] ++ (word D.outSeed a ++ word (simFin P) f) := by
    rw [returned,word_some,tag,option_width,length_word,word_prod]
    simp
  have hh : (word (simFin P) f).take (simFin P).width = word (simFin P) f := by
    simpa only [length_word] using List.take_length (l := word (simFin P) f)
  have hu : (word (simFin P) f).take (choice P).width = word (choice P) f.u := by
    simp only [simFin,word_transfer,Equiv.coe_fn_mk,word_prod,front]
  have hm := encodeMessage_correction D (a,f.u)
  rw [flight5,word_prod] at hm
  simp only [finish,he,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero,front,rest,
    hh,hu,hm,set,b,n,k,← waiting_word,result,word_prod]
  simp only [senderMemory,word_transfer,Equiv.coe_fn_mk,word_prod]

end QromOT.BatchOT.Global.CertifiedSenderControl
