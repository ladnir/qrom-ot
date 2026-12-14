import EchoOT.BatchOT.Global.M6SimQPTReceiverPlanTag
import EchoOT.BatchOT.Global.M6SimQPTReceiverResultLayout
import EchoOT.BatchOT.Global.M6HonestQPTSendKind

/-! # Packed receiver phase, mailbox and schedule dispatch tags -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq M6SimQPT M6NetworkCodecs M6NetworkPorts M6PartyUniform
open M6HonestQPTFrame (inboxHas inboxHas_exact inboxHas_lift)
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

def phaseWordTag (w : List Bool) : Fin 3 :=
  let t := w.take 2
  if t = [false,false] then 1 else if t = [false,true] then 2 else 0

theorem receiver_stage_prefix (D : Fields P) (s : Receiver.Sim.SPhase P) :
    (word (receiverStage P D) s).take 2 = match s with
      | .wait1 => [false,false]
      | .wait3 _ => [true,false]
      | .wait5 => [false,true]
      | .done _ => [true,true] := by
  let Y : Fin 4 → Type := ![Unit,P.Flight1,Unit,P.Flight5]
  let B : (j : Fin 4) → BitCode (Y j) :=
    Fin.cases BitCode.unit (Fin.cases (flight1Code P)
      (Fin.cases BitCode.unit (Fin.cases (flight5 P D) (fun j => nomatch j))))
  have h (j : Fin 4) (x : Y j) : (word (BitCode.tagged B) ⟨j,x⟩).take 2 = tagWord j := by
    rw [word_tagged_single,List.append_assoc]
    have he : (tagWord j).length = 2 := List.length_ofFn
    rw [← he,List.take_left]
  cases s with
  | wait1 => exact (h 0 ()).trans (show tagWord (0 : Fin 4) = [false,false] by decide)
  | wait3 K => exact (h 1 K).trans (show tagWord (1 : Fin 4) = [true,false] by decide)
  | wait5 => exact (h 2 ()).trans (show tagWord (2 : Fin 4) = [false,true] by decide)
  | done x => exact (h 3 x).trans (show tagWord (3 : Fin 4) = [true,true] by decide)

theorem phaseWordTag_exact (D : Fields P) (s : Receiver.Sim.SPhase P) :
    phaseWordTag (word (receiverStage P D) s) = phaseTag s := by
  unfold phaseWordTag
  rw [receiver_stage_prefix]
  cases s <;> rfl

theorem phaseWordTag_ppt : ComputableInPolyTime phaseWordTag encBits (encFinite (Fin 3)) := by
  have h : ComputableInPolyTime (fun w : List Bool => w.take 2) encBits encBits :=
    bitsTakeWithInput (id' (encIn := encBits)) (const 2)
  have he := (decide_eq' h (const [false,false])).ite (const (encOut := encFinite (Fin 3)) 1)
    ((decide_eq' h (const [false,true])).ite (const 2) (const 0))
  exact he.of_enc_eq fun x => by simp only [phaseWordTag,decide_eq_true_eq]

def inboxWordTag (w : List Bool) : Fin 3 :=
  if inboxHas w [false,false] then 1 else if inboxHas w [false,true] then 2 else 0

theorem inboxWordTag_exact (D : Fields P) (m : Option (FS.Message P)) :
    inboxWordTag (word (realReply P D) m) = m.elim 0 messageTag := by
  unfold inboxWordTag
  rw [inboxHas_exact,inboxHas_exact]
  cases m with
  | none => rfl
  | some m => cases m <;> rfl

theorem inboxWordTag_ppt : ComputableInPolyTime inboxWordTag encBits (encFinite (Fin 3)) :=
  (inboxHas_lift (id' (encIn := encBits)) [false,false]).ite (const 1)
    ((inboxHas_lift (id' (encIn := encBits)) [false,true]).ite (const 2) (const 0))

def requestWordTag (w : List Bool) : Fin 3 × Fin 3 :=
  let cmd := w.take 2
  let party := (w.drop 2).headD false
  if cmd = [false,false] && !party then (1,0)
  else if cmd = [true,false] then (if party then 2 else 0,inboxWordTag (true :: w.drop 3))
  else (0,0)

theorem requestWordTag_ppt : ComputableInPolyTime requestWordTag encBits
    (encFinite (Fin 3 × Fin 3)) := by
  have h : ComputableInPolyTime (fun w : List Bool => w.take 2) encBits encBits :=
    bitsTakeWithInput (id' (encIn := encBits)) (const 2)
  have p : ComputableInPolyTime (fun w : List Bool => (w.drop 2).headD false) encBits encBool :=
    (headD false).comp ((dropUnary (encA := encBool)).comp ((id' (encIn := encBits)).prod (const 2)))
  have m : ComputableInPolyTime (fun w : List Bool => true :: w.drop 3) encBits encBits :=
    bitsCons (const true) ((dropUnary (encA := encBool)).comp ((id' (encIn := encBits)).prod (const 3)))
  have hf := ComputableInPolyTime.of_finite (fun r : Bool × Fin 3 => ((if r.1 then 2 else 0 : Fin 3),r.2))
    (encIn := encProd encBool (encFinite (Fin 3))) (encOut := encFinite (Fin 3 × Fin 3))
  have he := ((decide_eq' h (const [false,false])).bool_and' (bool_not.comp p)).ite (const (1,0))
    ((decide_eq' h (const [true,false])).ite (hf.comp (p.prod (inboxWordTag_ppt.comp m))) (const (0,0)))
  exact he.of_enc_eq fun x => by simp only [requestWordTag,decide_eq_true_eq,Function.comp_def]
theorem requestWordTag_exact (D : Fields P) (q : ReceiverRuntime.Schedule P) :
    requestWordTag (word (schedule P D) q) = requestTag q := by
  let Y : Fin 3 → Type := ![Fin 2,Fin 2 × FS.Message P,Fin 2]
  let B : (j : Fin 3) → BitCode (Y j) := Fin.cases partyIndex
    (Fin.cases (partyIndex.prod (message P D)) (Fin.cases partyIndex (fun j => nomatch j)))
  have hm (m : FS.Message P) (t : List Bool) :
      inboxWordTag (true :: (word (message P D) m ++ t)) = messageTag m := by
    have he := M6HonestQPTFrame.messageTag_exact D m
    have h : 2 ≤ (word (message P D) m).length := by
      have hlen := congrArg List.length he
      rw [List.length_take] at hlen
      cases m <;> simp [M6HonestQPTFrame.messageTag] at hlen <;> exact hlen
    have htake : ((word (message P D) m) ++ t).take 2 = (word (message P D) m).take 2 :=
      List.take_append_of_le_length h
    simp only [inboxWordTag,inboxHas,List.headD_cons,Bool.true_and,List.drop_succ_cons,List.drop_zero,htake,he]
    cases m <;> rfl
  cases q with
  | deliver j =>
    change requestWordTag (word (BitCode.tagged B) ⟨0,j⟩) = _
    rw [word_tagged_single, show tagWord (0 : Fin 3) = [false,false] by decide]
    change requestWordTag ([false,false] ++ word partyIndex j ++ _) = _
    fin_cases j
    · erw [show word partyIndex 0 = [false] by decide]
      rfl
    · erw [show word partyIndex 1 = [true] by decide]
      rfl
  | inject j m =>
    change requestWordTag (word (BitCode.tagged B) ⟨1,(j,m)⟩) = _
    rw [word_tagged_single,show word (B 1) (j,m) = word partyIndex j ++ word (message P D) m from
      word_prod _ _ _]
    simp only [List.append_assoc]
    fin_cases j
    · erw [show tagWord (1 : Fin 3) = [true,false] by decide,
        show word partyIndex 0 = [false] by decide]
      exact congrArg (fun c => ((0 : Fin 3),c)) (hm m _)
    · exact congrArg (fun c => ((2 : Fin 3),c)) (hm m _)
  | read j =>
    change requestWordTag (word (BitCode.tagged B) ⟨2,j⟩) = _
    rw [word_tagged_single]
    fin_cases j <;> rfl
end EchoOT.BatchOT.Global.M6SimQPTExplicit
