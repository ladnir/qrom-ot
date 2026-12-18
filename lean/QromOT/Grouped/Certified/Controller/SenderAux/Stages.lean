import QromOT.Grouped.Certified.Controller.SenderAux.Words
import QromOT.Grouped.Certified.Controller.ReceiverAux.Stages

/-! # X3h2: the leaves of the corrupt-sender simulation, compiled

On the handler calls (`CtrlCall`), at the branch parameter `par x` (corruption set `{0}`), for a
memory `r x` with a polynomial-time word, for a coherent fetcher `F` with the canonical gather
orders (`hO : F.Orders`) and for the D0 programs `P : SenderPrograms`, the three ideal-calling
leaves of `Sim.sender` are `WordStage`s with output `word ((Wire.realReply k).prod (simMemoryCode k))`:

* `startStage`: `startLeaf (r x)` (X1s1's `Compiled.publicKeys`, the programming batch with
  request word `P.writesReq`, the first digest by `Compiled.fetch`);
* `checkStage`: `checkLeaf (r x) d R` (status; `P.inspect`; abort signal or correction message);
* `payStage`: `payLeaf (r x) x δ Y` (X1s1's `Compiled.unmask`, then `send`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.CtrlSender
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing Certified
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (flight5 flight6 output choice pairs option)
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod length_word)
open QromOT.BatchOT.Global.SimQPT (WordStage)
open SimState (simMemoryCode simStage simFromSender simK simZ simKeys simRecv deliverCode
  deliverLabels)
open NetworkAux (responseOf payOf decAt)
open CtrlReceiver (lift₁ comp₁ comp₂ ctrl_lim statusReq deliverReq noneW noneW_word noneW_lift
  rdS rdS_lift st_slice fs_slice)

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

/-! ## The branch parameter -/

/-- The parameter of a handler call in the branch: corruption set `{0}`. -/
abbrev par (x : CtrlCall) : PPTParam 2 := { x.1 with corrupted := {0} }

theorem par_ppt : ComputableInPolyTime par ctrlCallEnc (encPPTParam 2) := by
  unfold par ctrlCallEnc encHandlerCall
  fun_prop

/-- The fetcher at the branch parameter. -/
abbrev fet (F : SimFetcher Sid) : Fetcher (SimOp Sid) ctrlCallEnc (fun x => (par x).secParam) :=
  F.comap ctrlCallEnc par par_ppt

/-! ## Exactness at a fixed parameter -/

section Fixed
variable (F : SimFetcher Sid) (p : PPTParam 2)

theorem start_hex (m : Sim.Memory (shape p.secParam)) (K : (shape p.secParam).Keys) :
    (idealWord (Sid := Sid) (routedIdeal.request p.secParam
        (.inr (.inr (Encoding.writes m.tape.k m.tape.z K)))) p.replyBound id >>= fun _ =>
      word ((Wire.realReply p.secParam).prod (simMemoryCode p.secParam)) <$>
        F.interp p ((fun d => ((some (Message.keys m.tape.k),
          { m with stage := .check d, fromReceiver := some (Message.keys m.tape.k) }) :
            Option (shape p.secParam).Message × Sim.Memory (shape p.secParam))) <$>
          Reads.fetch (shape p.secParam) .first m.tape.k)) =
    word ((Wire.realReply p.secParam).prod (simMemoryCode p.secParam)) <$>
      simInterp sid F p (startCont m K) := by
  rw [startCont, simInterp_bind, simInterp_submit, simInterp_bind, simInterp_read, interp_map]
  simp only [simInterp_pure, idealWord, Functor.map_map, bind_map_left, map_bind, bind_pure_comp]

theorem insp_none (m : Sim.Memory (shape p.secParam)) :
    (idealWord (Sid := Sid) abortReq p.replyBound id >>= fun _ =>
      (pure (CtrlSender.doneNoneW p.secParam (word (simMemoryCode p.secParam) m)) :
        FunctionOracleComp (SimOp Sid) (List Bool))) =
    word ((Wire.realReply p.secParam).prod (simMemoryCode p.secParam)) <$>
      simInterp sid F p (inspCont m none) := by
  rw [inspCont, simInterp_bind, simInterp_signal, doneNoneW_word]
  simp only [simInterp_pure, idealWord, map_bind, bind_map_left, map_pure]
  rfl

theorem pay_hex (m : Sim.Memory (shape p.secParam)) (offer : (batch p.secParam).Pairs) :
    (idealWord (Sid := Sid) (sendW p.secParam
        (word (pairs (batch p.secParam) (Wire.fields p.secParam)) offer)) p.replyBound id >>= fun _ =>
      idealWord (Sid := Sid) deliverReq p.replyBound id >>= fun _ =>
        (pure (CtrlSender.doneNoneW p.secParam (word (simMemoryCode p.secParam) m)) :
          FunctionOracleComp (SimOp Sid) (List Bool))) =
    word ((Wire.realReply p.secParam).prod (simMemoryCode p.secParam)) <$>
      simInterp sid F p (payCont m offer) := by
  rw [payCont, simInterp_bind, simInterp_send, sendW_exact, doneNoneW_word]
  simp only [simInterp_pure, idealWord, map_bind, bind_map_left, map_pure, bind_assoc]
  rfl

end Fixed

/-! ## The arguments of the leaves -/

section Args
variable (r : (x : CtrlCall) → Sim.Memory (shape x.1.secParam))
  (hr : ComputableInPolyTime (fun x => word (simMemoryCode x.1.secParam) (r x)) ctrlCallEnc encBits)
include hr

theorem dig_ppt : ComputableInPolyTime (fun x : CtrlCall =>
    word (bvCode (batch x.1.secParam).wb) (digOf _ (r x).stage)) ctrlCallEnc encBits :=
  (digW_lift ctrl_k hr).of_enc_eq fun x => congrArg encBits (dig_slice (r x)).symm

theorem resp_ppt : ComputableInPolyTime (fun x : CtrlCall =>
    word (Wire.response x.1.secParam) (responseOf _ (r x).fromSender)) ctrlCallEnc encBits :=
  (NetworkAux.decAt_lift (fun x : CtrlCall => Wire.response x.1.secParam)
    (fun x => Wire.full_response x.1.secParam) (Wire.width_response.comp ctrl_k) (const 3)
    (rdS_lift ctrl_k hr simFromSender)).of_enc_eq fun x =>
      congrArg encBits (by rw [fs_slice]; rfl)

theorem payOf_ppt : ComputableInPolyTime (fun x : CtrlCall =>
    word (flight6 (batch x.1.secParam) (Wire.fields x.1.secParam)) (payOf _ (r x).fromSender))
    ctrlCallEnc encBits :=
  (NetworkAux.decAt_lift (fun x : CtrlCall => flight6 (batch x.1.secParam) (Wire.fields x.1.secParam))
    (fun x => Wire.full_flight6 x.1.secParam) (Wire.width_flight6.comp ctrl_k) (const 3)
    (rdS_lift ctrl_k hr simFromSender)).of_enc_eq fun x =>
      congrArg encBits (by rw [fs_slice]; rfl)

theorem lab_ppt : ComputableInPolyTime (fun x : CtrlCall =>
    word (deliverLabels x.1.secParam) (labOf _ (r x).stage)) ctrlCallEnc encBits :=
  (NetworkAux.decAt_lift (fun x : CtrlCall => deliverLabels x.1.secParam)
    (fun x => SimState.full_deliverLabels x.1.secParam)
    (SimState.width_deliverLabels.comp ctrl_k) (const 2)
    (rdS_lift ctrl_k hr simStage)).of_enc_eq fun x =>
      congrArg encBits (by rw [st_slice]; rfl)

theorem del_ppt : ComputableInPolyTime (fun x : CtrlCall =>
    word (bitsCode (label x.1.secParam)) (delOf _ (r x).stage)) ctrlCallEnc encBits :=
  (NetworkAux.decAt_lift (fun x : CtrlCall => bitsCode (label x.1.secParam))
    (fun x => Wire.full_bits _) ((Wire.width_bits label_ppt).comp ctrl_k)
    (unary_add' (const 2) (SimState.width_deliverLabels.comp ctrl_k))
    (rdS_lift ctrl_k hr simStage)).of_enc_eq fun x =>
      congrArg encBits (by rw [st_slice]; rfl)

theorem u_ppt : ComputableInPolyTime (fun x : CtrlCall =>
    word (flight5 (batch x.1.secParam) (Wire.fields x.1.secParam)) (r x).tape.u) ctrlCallEnc encBits :=
  (uW_lift ctrl_k hr).of_enc_eq fun x => congrArg encBits (uW_word (r x)).symm

end Args

/-! ## The stages -/

section Stages
variable (F : SimFetcher Sid) (hO : F.Orders) (P : SenderPrograms)
  (r : (x : CtrlCall) → Sim.Memory (shape x.1.secParam))
  (hr : ComputableInPolyTime (fun x => word (simMemoryCode x.1.secParam) (r x)) ctrlCallEnc encBits)

/-- **The start leaf**, compiled. -/
def startStage : WordStage (Op := SimOp Sid) ctrlCallEnc
    (fun x : CtrlCall => (Wire.realReply x.1.secParam).prod (simMemoryCode x.1.secParam))
    (fun x => simInterp sid F (par x) (startLeaf (r x))) :=
  have hK := StartAux.slot_ppt simKeys ctrl_k hr
  have hk₁ := lift₁ (j := encBits) ctrl_k
  have hm₁ := lift₁ (j := encBits) hr
  have hf₁ := lift₁ (j := encBits) (StartAux.slot_ppt simK ctrl_k hr)
  have hpost := keysPostW_lift (lift₁ (j := encBits) hk₁) (lift₁ (j := encBits) hm₁)
    (ComputableInPolyTime.snd (encProd ctrlCallEnc encBits) encBits)
  have FS := Compiled.map (CheckAux.ext (fet F))
    (cz := fun c : CtrlCall × List Bool =>
      (Wire.realReply c.1.1.secParam).prod (simMemoryCode c.1.1.secParam))
    (Compiled.fetch (CheckAux.ext (fet F)) hk₁ .first
      (fun c : CtrlCall × List Bool => (r c.1).tape.k) hf₁)
    (fun (c : CtrlCall × List Bool) (d : (shape c.1.1.secParam).Answer .first) =>
      ((some (Message.keys (r c.1).tape.k),
        { r c.1 with stage := .check d, fromReceiver := some (Message.keys (r c.1).tape.k) }) :
        Option (shape c.1.1.secParam).Message × Sim.Memory (shape c.1.1.secParam)))
    (fun d : (CtrlCall × List Bool) × List Bool =>
      keysPostW d.1.1.1.secParam (word (simMemoryCode d.1.1.1.secParam) (r d.1.1)) d.2) hpost
    (fun (c : CtrlCall × List Bool) (d : (shape c.1.1.secParam).Answer .first) =>
      keysPostW_word (r c.1) d)
  have hreq : ComputableInPolyTime (fun c : CtrlCall × List Bool =>
      P.writesReq (c.1.1.secParam, rdS simK c.1.1.secParam (word (simMemoryCode _) (r c.1)),
        rdS simZ c.1.1.secParam (word (simMemoryCode _) (r c.1)), c.2))
      (encProd ctrlCallEnc encBits) encBits :=
    comp₁ P.writesReq_ppt (hk₁.prod ((rdS_lift hk₁ hm₁ simK).prod ((rdS_lift hk₁ hm₁ simZ).prod
      (ComputableInPolyTime.snd ctrlCallEnc encBits))))
  have hraw := IsOraclePPTOn.bind_with
    (second := fun (c : CtrlCall × List Bool) (_ : List Bool) => FS.run c)
    (idealWord_ppt (Sid := Sid) encBits _ _ id hreq (lift₁ (j := encBits) ctrl_lim) id')
    (FS.ppt.preprocess (ComputableInPolyTime.fst (encProd ctrlCallEnc encBits) encBits))
  WordStage.ofEq
    (WordStage.bind (Compiled.publicKeys (fet F) (hO.comap _ _ _) ctrl_k
        (fun x => (r x).tape.keys) hK)
      (fun x K => simInterp sid F (par x) (startCont (r x) K)) _ hraw
      (fun x K => by
        have h1 : rdS simK x.1.secParam (word (simMemoryCode _) (r x)) =
            word (Wire.first x.1.secParam) (r x).tape.k := simK.slice_word _ (r x)
        have h2 : rdS simZ x.1.secParam (word (simMemoryCode _) (r x)) =
            word (Sample.maskCode x.1.secParam) (r x).tape.z := simZ.slice_word _ (r x)
        dsimp only
        rw [FS.exact, h1, h2, P.writesReq_exact]
        exact start_hex sid F (par x) (r x) K))
    (fun x => by rw [startLeaf, simInterp_bind, simInterp_read]; rfl)

/-- **The check leaf**, compiled. -/
def checkStage : WordStage (Op := SimOp Sid) ctrlCallEnc
    (fun x : CtrlCall => (Wire.realReply x.1.secParam).prod (simMemoryCode x.1.secParam))
    (fun x => simInterp sid F (par x)
      (checkLeaf (r x) (digOf _ (r x).stage) (responseOf _ (r x).fromSender))) :=
  haveI := F.finite
  have hK := StartAux.slot_ppt simKeys ctrl_k hr
  have hR := StartAux.slot_ppt simRecv ctrl_k hr
  have I := P.inspect (fet F) (hO.comap _ _ _) ctrl_k (fun x => (r x).tape.keys) hK
    (fun x => (r x).tape.r) hR (fun x => digOf _ (r x).stage) (dig_ppt r hr)
    (fun x => responseOf _ (r x).fromSender) (resp_ppt r hr)
  have hk₁ := lift₁ (j := encBits) ctrl_k
  have hm₁ := lift₁ (j := encBits) hr
  have hw := ComputableInPolyTime.snd ctrlCallEnc encBits
  have hyes := (corrPostW_lift hk₁ hm₁ (comp₁ (tail (encA := encBool)) hw)).isOraclePPTOn
    (Operation := SimOp Sid)
  have hno := IsOraclePPTOn.bind_with
    (second := fun (c : CtrlCall × List Bool) (_ : List Bool) =>
      (pure (doneNoneW c.1.1.secParam (word (simMemoryCode c.1.1.secParam) (r c.1))) :
        FunctionOracleComp (SimOp Sid) (List Bool)))
    (idealWord_ppt (Sid := Sid) encBits (fun _ : CtrlCall × List Bool => abortReq) _ id (const _)
      (lift₁ (j := encBits) ctrl_lim) id')
    ((lift₁ (j := encBits) (doneNoneW_lift hk₁ hm₁)).isOraclePPTOn (Operation := SimOp Sid))
  have hrawI := IsOraclePPTOn.cond (condition := fun c : CtrlCall × List Bool => c.2.headD false)
    ((headD (encA := encBool) false).comp hw) hyes hno
  have IC := WordStage.bind I (fun x o => simInterp sid F (par x) (inspCont (r x) o)) _ hrawI
    (fun x o => by
      rcases o with _ | ⟨xl, δ⟩
      · dsimp only
        rw [NetworkAux.opt_head]
        exact insp_none sid F (par x) (r x)
      · dsimp only
        rw [NetworkAux.opt_some]
        simp only [List.headD_cons, List.tail_cons, ite_true]
        rw [corrPostW_word]
        simp only [inspCont, simInterp_pure, map_pure])
  { run := fun x => idealWord (Sid := Sid) statusReq x.1.replyBound statusWord >>= fun st =>
      if st.2 = true then IC.run x else pure (noneW x.1.secParam (word (simMemoryCode _) (r x)))
    ppt := by
      have hp := ComputableInPolyTime.fst ctrlCallEnc (encProd encBool encBool)
      have hc : ComputableInPolyTime (fun c : CtrlCall × (Bool × Bool) => c.2.2)
          (encProd ctrlCallEnc (encProd encBool encBool)) encBool :=
        comp₁ (ComputableInPolyTime.snd encBool encBool)
          (ComputableInPolyTime.snd ctrlCallEnc (encProd encBool encBool))
      have hn := (lift₁ (j := encProd encBool encBool) (noneW_lift ctrl_k hr)).isOraclePPTOn
        (Operation := SimOp Sid)
      exact IsOraclePPTOn.bind_with
        (second := fun (x : CtrlCall) (st : Bool × Bool) => if st.2 = true then IC.run x else
          pure (noneW x.1.secParam (word (simMemoryCode x.1.secParam) (r x))))
        (idealWord_ppt (Sid := Sid) (encProd encBool encBool) (fun _ : CtrlCall => statusReq)
          _ statusWord (const _) ctrl_lim statusWord_ppt)
        (IsOraclePPTOn.cond (condition := fun c : CtrlCall × (Bool × Bool) => c.2.2)
          hc (IC.ppt.preprocess hp) hn)
    exact := fun x => by
      rw [checkLeaf, simInterp_bind, simInterp_status, map_bind]
      refine bind_congr fun st => ?_
      by_cases hs : st.2 = true
      · rw [ite_eq_left hs, ite_eq_left hs, IC.exact x, checkYes, simInterp_bind, simInterp_read]
        rfl
      · rw [ite_eq_right hs, ite_eq_right hs, simInterp_pure, map_pure, noneW_word] }

/-- **The delivery leaf**, compiled. -/
def payStage : WordStage (Op := SimOp Sid) ctrlCallEnc
    (fun x : CtrlCall => (Wire.realReply x.1.secParam).prod (simMemoryCode x.1.secParam))
    (fun x => simInterp sid F (par x)
      (payLeaf (r x) (labOf _ (r x).stage) (delOf _ (r x).stage) (payOf _ (r x).fromSender))) :=
  haveI := F.finite
  have U := Compiled.unmask (fet F) (hO.comap _ _ _) ctrl_k (fun x => (r x).tape.u) (u_ppt r hr)
    (fun x => labOf _ (r x).stage) (lab_ppt r hr) (fun x => delOf _ (r x).stage) (del_ppt r hr)
    (fun x => payOf _ (r x).fromSender) (payOf_ppt r hr)
  have hk₁ := lift₁ (j := encBits) ctrl_k
  have hm₁ := lift₁ (j := encBits) hr
  have hp := ComputableInPolyTime.fst (encProd ctrlCallEnc encBits) encBits
  have h3 := IsOraclePPTOn.bind_with
    (second := fun (c : CtrlCall × List Bool) (_ : List Bool) =>
      (pure (doneNoneW c.1.1.secParam (word (simMemoryCode c.1.1.secParam) (r c.1))) :
        FunctionOracleComp (SimOp Sid) (List Bool)))
    (idealWord_ppt (Sid := Sid) encBits (fun _ : CtrlCall × List Bool => deliverReq) _ id
      (const _) (lift₁ (j := encBits) ctrl_lim) id')
    ((lift₁ (j := encBits) (doneNoneW_lift hk₁ hm₁)).isOraclePPTOn (Operation := SimOp Sid))
  have hraw := IsOraclePPTOn.bind_with
    (second := fun (c : CtrlCall × List Bool) (_ : List Bool) =>
      idealWord (Sid := Sid) deliverReq c.1.1.replyBound id >>= fun _ =>
        (pure (doneNoneW c.1.1.secParam (word (simMemoryCode c.1.1.secParam) (r c.1))) :
          FunctionOracleComp (SimOp Sid) (List Bool)))
    (idealWord_ppt (Sid := Sid) encBits (fun c : CtrlCall × List Bool => sendW c.1.1.secParam c.2)
      _ id (sendW_lift hk₁ (ComputableInPolyTime.snd ctrlCallEnc encBits))
      (lift₁ (j := encBits) ctrl_lim) id')
    (h3.preprocess hp)
  WordStage.ofEq
    (WordStage.bind U (fun x offer => simInterp sid F (par x) (payCont (r x) offer)) _ hraw
      (fun x offer => pay_hex sid F (par x) (r x) offer))
    (fun x => by rw [payLeaf, simInterp_bind, simInterp_read]; rfl)

end Stages

end QromOT.BatchOT.Grouped.Lattice.FourWay.CtrlSender
