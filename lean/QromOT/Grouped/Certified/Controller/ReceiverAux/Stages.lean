import QromOT.Grouped.Certified.Controller.ReceiverAux.Words
import QromOT.Grouped.Certified.Controller.TypedAux.Branch
import QromOT.Efficiency.Simulator.WordBranch

/-! # X3h1: the leaves of the corrupt-receiver simulation, compiled

On the handler calls (`CtrlCall`), at the branch parameter `par x` (corruption set `{1}`), for a
memory `r x` with a polynomial-time word, and for a coherent fetcher `F` with the canonical
gather orders (`hO : F.Orders`), the three ideal-calling leaves of `Sim.receiver` are
`WordStage`s with output `word ((Wire.realReply k).prod (simMemoryCode k))`:

* `keysStage`: `keysLeaf (r x)` (X1s1's `Compiled.split`, then the programming batch);
* `selStage`: `Sim.selected σ` (choice, delivery, output query; `selW`);
* `payStage`: `lastYes (r x) u` (`selStage`, then X1s1's `Compiled.selectedPayload` over the index
  extended by the output word);
* `corrStage`: `Sim.receiverLast (r x) (corrOf k (r x).fromReceiver)` (status, then `payStage`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.CtrlReceiver
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing Certified
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (flight5 flight6 output choice)
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod length_word)
open QromOT.BatchOT.Global.SimQPT (WordStage)
open SimState (simMemoryCode simSend simH simTags simPads)
open NetworkAux (keysOf corrOf)

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

/-! ## Compositions in beta-normal form

`ComputableInPolyTime.comp` states `f ∘ g`; unifying that with a beta-normal word function
unfolds the word codes. These forms instantiate to beta-normal functions. -/

theorem lift₁ {α β Y : Type} {i : α ↪ List Bool} {j : β ↪ List Bool} {out : Y ↪ List Bool}
    {f : α → Y} (h : ComputableInPolyTime f i out) :
    ComputableInPolyTime (fun c : α × β => f c.1) (encProd i j) out :=
  h.comp (ComputableInPolyTime.fst i j)

theorem comp₁ {α X Y : Type} {i : α ↪ List Bool} {eX : X ↪ List Bool} {out : Y ↪ List Bool}
    {f : X → Y} (hf : ComputableInPolyTime f eX out) {g : α → X}
    (hg : ComputableInPolyTime g i eX) : ComputableInPolyTime (fun a => f (g a)) i out :=
  hf.comp hg

theorem comp₂ {α X Y Z : Type} {i : α ↪ List Bool} {eX : X ↪ List Bool} {eY : Y ↪ List Bool}
    {out : Z ↪ List Bool} {f : X → Y → Z}
    (hf : ComputableInPolyTime (fun p : X × Y => f p.1 p.2) (encProd eX eY) out) {g : α → X}
    {h : α → Y} (hg : ComputableInPolyTime g i eX) (hh : ComputableInPolyTime h i eY) :
    ComputableInPolyTime (fun a => f (g a) (h a)) i out :=
  hf.comp (hg.prod hh)

/-! ## The branch parameter -/

/-- The parameter of a handler call in the branch: corruption set `{1}`. -/
abbrev par (x : CtrlCall) : PPTParam 2 := { x.1 with corrupted := {1} }

theorem par_ppt : ComputableInPolyTime par ctrlCallEnc (encPPTParam 2) := by
  unfold par ctrlCallEnc encHandlerCall
  fun_prop

theorem ctrl_lim : ComputableInPolyTime (fun x : CtrlCall => x.1.replyBound) ctrlCallEnc encUnary := by
  have h : ComputableInPolyTime (fun p : PPTParam 2 => p.replyBound) (encPPTParam 2) encUnary := by
    fun_prop
  exact h.comp ctrl_p

/-- The fetcher at the branch parameter. -/
abbrev fet (F : SimFetcher Sid) : Fetcher (SimOp Sid) ctrlCallEnc (fun x => (par x).secParam) :=
  F.comap ctrlCallEnc par par_ppt

/-! ## Exactness at a fixed parameter -/

section Fixed
variable (F : SimFetcher Sid) (p : PPTParam 2)

theorem keys_hex (m : Sim.Memory (shape p.secParam)) (R : (shape p.secParam).Response) :
    (fun _ => keysPostW p.secParam (word (simMemoryCode p.secParam) m)
        (word (Wire.response p.secParam) R)) <$>
      idealWord (Sid := Sid) (submitW p.secParam
        ((word (Wire.response p.secParam) R).take (Wire.body p.secParam).width)
        (rdS simH p.secParam (word (simMemoryCode p.secParam) m))) p.replyBound id =
    word ((Wire.realReply p.secParam).prod (simMemoryCode p.secParam)) <$>
      simInterp sid F p (keysCont m R) := by
  have hR : (word (Wire.response p.secParam) R).take (Wire.body p.secParam).width =
      word (Wire.body p.secParam) R.1 := by
    rw [Wire.response, word_prod]
    exact List.take_left' (length_word _ _)
  rw [hR, h_slice, submitW_exact, keysPostW_word, keysCont, simInterp_bind, simInterp_submit]
  simp only [simInterp_pure, idealWord, Functor.map_map, bind_map_left, map_bind, map_pure]
  rfl

theorem sel_exact (σ : (batch p.secParam).Choice) :
    (idealWord (Sid := Sid) (chooseW p.secParam (word (choice (batch p.secParam)) σ))
        p.replyBound id >>= fun _ =>
      idealWord (Sid := Sid) deliverReq p.replyBound id >>= fun _ =>
        selW p.secParam <$> idealWord (Sid := Sid) (queryW p.secParam) p.replyBound id) =
    word (output (batch p.secParam) (Wire.fields p.secParam)) <$>
      simInterp sid F p (Sim.selected σ) := by
  rw [simInterp_selected, chooseW_exact, queryW_exact]
  simp only [idealWord, map_bind, Functor.map_map, bind_map_left, selW_exact]
  rfl

theorem pay_hex (m : Sim.Memory (shape p.secParam)) (u : Correction (batch p.secParam))
    (v : (batch p.secParam).Output) :
    word ((Wire.realReply p.secParam).prod (simMemoryCode p.secParam)) <$>
        F.interp p ((fun Y => (some (Message.payload Y),
          { m with stage := .done, fromSender := some (Message.payload Y) })) <$>
          Reads.selectedPayload m.tape.s u m.tape.pads v) =
      word ((Wire.realReply p.secParam).prod (simMemoryCode p.secParam)) <$>
        simInterp sid F p (payCont m u v) := by
  rw [payCont, simInterp_bind, simInterp_read, interp_map]
  simp only [simInterp_pure, bind_pure_comp]

end Fixed

/-! ## The stages -/

section Stages
variable (F : SimFetcher Sid) (hO : F.Orders)
  (r : (x : CtrlCall) → Sim.Memory (shape x.1.secParam))
  (hr : ComputableInPolyTime (fun x => word (simMemoryCode x.1.secParam) (r x)) ctrlCallEnc encBits)

include hr in
theorem keys_raw_ppt : IsOraclePPTOn (Operation := SimOp Sid) (encProd ctrlCallEnc encBits) encBits
    (fun c : CtrlCall × List Bool =>
      (fun _ => keysPostW c.1.1.secParam (word (simMemoryCode c.1.1.secParam) (r c.1)) c.2) <$>
        idealWord (Sid := Sid) (submitW c.1.1.secParam (c.2.take (Wire.body c.1.1.secParam).width)
          (rdS simH c.1.1.secParam (word (simMemoryCode c.1.1.secParam) (r c.1))))
          c.1.1.replyBound id) := by
  have hw := ComputableInPolyTime.snd ctrlCallEnc encBits
  have hk₁ := lift₁ (j := encBits) ctrl_k
  have hm₁ := lift₁ (j := encBits) hr
  have hreq := submitW_lift hk₁ (bitsTakeWithInput hw (comp₁ Wire.width_body hk₁))
    (rdS_lift hk₁ hm₁ simH)
  have hq := idealWord_ppt (Sid := Sid) encBits _ _ id hreq (lift₁ (j := encBits) ctrl_lim) id'
  exact IsOraclePPTOn.map_with (f := fun (c : CtrlCall × List Bool) (_ : List Bool) =>
    keysPostW c.1.1.secParam (word (simMemoryCode c.1.1.secParam) (r c.1)) c.2) hq
    (keysPostW_lift (lift₁ (j := encBits) hk₁) (lift₁ (j := encBits) hm₁) (lift₁ (j := encBits) hw))

/-- **The keys leaf**, compiled. -/
def keysStage : WordStage (Op := SimOp Sid) ctrlCallEnc
    (fun x : CtrlCall => (Wire.realReply x.1.secParam).prod (simMemoryCode x.1.secParam))
    (fun x => simInterp sid F (par x) (keysLeaf (r x))) :=
  have hs := StartAux.slot_ppt simSend ctrl_k hr
  have hh := StartAux.slot_ppt simH ctrl_k hr
  have ht := StartAux.slot_ppt simTags ctrl_k hr
  have hk : ComputableInPolyTime (fun x : CtrlCall =>
      word (Wire.first x.1.secParam) (keysOf x.1.secParam (r x).fromReceiver)) ctrlCallEnc encBits :=
    (keysW_lift ctrl_k hr).of_enc_eq fun x => congrArg encBits (keysW_word (r x)).symm
  have hraw := keys_raw_ppt (Sid := Sid) r hr
  WordStage.ofEq
    (WordStage.bind (Compiled.split (fet F) (hO.comap _ _ _) ctrl_k (fun x => (r x).tape.s) hs
        (fun x => keysOf _ (r x).fromReceiver) hk (fun x => (r x).tape.h) hh
        (fun x => (r x).tape.tags) ht)
      (fun x R => simInterp sid F (par x) (keysCont (r x) R)) _ hraw
      (fun x R => keys_hex sid F (par x) (r x) R))
    (fun x => by rw [keysLeaf, simInterp_bind, simInterp_read]; rfl)

/-- **The selected output**, compiled. -/
def selStage (σ : (x : CtrlCall) → (batch x.1.secParam).Choice)
    (hσ : ComputableInPolyTime (fun x => word (choice (batch x.1.secParam)) (σ x)) ctrlCallEnc
      encBits) :
    WordStage (Op := SimOp Sid) ctrlCallEnc
      (fun x : CtrlCall => output (batch x.1.secParam) (Wire.fields x.1.secParam))
      (fun x => simInterp sid F (par x) (Sim.selected (σ x))) where
  run x := idealWord (Sid := Sid) (chooseW x.1.secParam (word (choice (batch x.1.secParam)) (σ x)))
      x.1.replyBound id >>= fun _ =>
    idealWord (Sid := Sid) deliverReq x.1.replyBound id >>= fun _ =>
      selW x.1.secParam <$> idealWord (Sid := Sid) (queryW x.1.secParam) x.1.replyBound id
  ppt := by
    have hp := ComputableInPolyTime.fst ctrlCallEnc encBits
    have h1 := idealWord_ppt (Sid := Sid) encBits _ _ id (chooseW_lift ctrl_k hσ) ctrl_lim id'
    have h2 := idealWord_ppt (Sid := Sid) encBits (fun _ : CtrlCall => deliverReq) _ id (const _)
      ctrl_lim id'
    have h3 := IsOraclePPTOn.map_with (f := fun (x : CtrlCall) (raw : List Bool) =>
      selW x.1.secParam raw)
      (idealWord_ppt (Sid := Sid) encBits _ _ id (comp₁ queryW_ppt ctrl_k) ctrl_lim id')
      (comp₂ (f := selW) selW_ppt (lift₁ ctrl_k) (ComputableInPolyTime.snd ctrlCallEnc encBits))
    have h23 := IsOraclePPTOn.bind_with (second := fun (x : CtrlCall) (_ : List Bool) =>
      selW x.1.secParam <$> idealWord (Sid := Sid) (queryW x.1.secParam) x.1.replyBound id)
      h2 (h3.preprocess hp)
    exact IsOraclePPTOn.bind_with (second := fun (x : CtrlCall) (_ : List Bool) =>
      idealWord (Sid := Sid) deliverReq x.1.replyBound id >>= fun _ =>
        selW x.1.secParam <$> idealWord (Sid := Sid) (queryW x.1.secParam) x.1.replyBound id)
      h1 (h23.preprocess hp)
  exact x := sel_exact sid F (par x) (σ x)

/-- **The correction leaf after the status**, compiled. -/
def payStage (u : (x : CtrlCall) → Correction (batch x.1.secParam))
    (hu : ComputableInPolyTime (fun x => word (flight5 (batch x.1.secParam) (Wire.fields x.1.secParam))
      (u x)) ctrlCallEnc encBits) :
    WordStage (Op := SimOp Sid) ctrlCallEnc
      (fun x : CtrlCall => (Wire.realReply x.1.secParam).prod (simMemoryCode x.1.secParam))
      (fun x => simInterp sid F (par x) (lastYes (r x) (u x))) :=
  have hs := StartAux.slot_ppt simSend ctrl_k hr
  have hpads := StartAux.slot_ppt simPads ctrl_k hr
  have hbase := StartAux.slot_ppt State.sndSlotBase ctrl_k hs
  have hσ : ComputableInPolyTime (fun x : CtrlCall => word (choice (batch x.1.secParam))
      (recover (r x).tape.s (u x))) ctrlCallEnc encBits :=
    (recW_lift ctrl_k (PayloadAux.corrFst_ppt ctrl_k u hu) (PayloadAux.corrSnd_ppt ctrl_k u hu)
      hbase).of_enc_eq fun x => congrArg encBits (recW_exact _ (r x).tape.s (u x)).symm
  have hv := CheckAux.fullDec_ppt (fun x : CtrlCall => output (batch x.1.secParam)
    (Wire.fields x.1.secParam)) (fun x => Wire.full_pi (Wire.full_plain x.1.secParam) _)
    (comp₁ State.uniform_output.width ctrl_k)
  have hk₁ := lift₁ (j := encBits) ctrl_k
  have hpost := donePostW_lift (lift₁ (j := encBits) hk₁) (lift₁ (j := encBits) (lift₁ (j := encBits) hr))
    (ComputableInPolyTime.snd (encProd ctrlCallEnc encBits) encBits)
  have SP := Compiled.map (CheckAux.ext (fet F))
    (cz := fun c : CtrlCall × List Bool =>
      (Wire.realReply c.1.1.secParam).prod (simMemoryCode c.1.1.secParam))
    (Compiled.selectedPayload (CheckAux.ext (fet F)) (CheckAux.ext_orders (hO.comap _ _ _))
      hk₁ (fun c : CtrlCall × List Bool => (r c.1).tape.s) (lift₁ hs)
      (fun c : CtrlCall × List Bool => u c.1) (lift₁ hu)
      (fun c : CtrlCall × List Bool => (r c.1).tape.pads) (lift₁ hpads)
      (fun c : CtrlCall × List Bool => CheckAux.fullDec (output (batch c.1.1.secParam)
        (Wire.fields c.1.1.secParam)) (Wire.full_pi (Wire.full_plain c.1.1.secParam) _) c.2) hv)
    (fun (c : CtrlCall × List Bool) (Y : Payload (batch c.1.1.secParam)) =>
      ((some (Message.payload Y),
        { r c.1 with stage := .done, fromSender := some (Message.payload Y) }) :
        Option (shape c.1.1.secParam).Message × Sim.Memory (shape c.1.1.secParam)))
    (fun d : (CtrlCall × List Bool) × List Bool =>
      donePostW d.1.1.1.secParam (word (simMemoryCode d.1.1.1.secParam) (r d.1.1)) d.2) hpost
    (fun (c : CtrlCall × List Bool) (Y : Payload (batch c.1.1.secParam)) =>
      donePostW_word (r c.1) Y)
  WordStage.ofEq
    (WordStage.bind (selStage sid F (fun x => recover (r x).tape.s (u x)) hσ)
      (fun x v => simInterp sid F (par x) (payCont (r x) (u x) v)) SP.run SP.ppt
      (fun x v => by
        rw [SP.exact]
        simp only [CheckAux.fullDec_word]
        exact pay_hex sid F (par x) (r x) (u x) v))
    (fun x => by rw [lastYes, simInterp_bind])

/-- **The correction leaf**, compiled. -/
def corrStage : WordStage (Op := SimOp Sid) ctrlCallEnc
    (fun x : CtrlCall => (Wire.realReply x.1.secParam).prod (simMemoryCode x.1.secParam))
    (fun x => simInterp sid F (par x) (Sim.receiverLast (r x) (corrOf _ (r x).fromReceiver))) :=
  have hu : ComputableInPolyTime (fun x : CtrlCall => word (flight5 (batch x.1.secParam)
      (Wire.fields x.1.secParam)) (corrOf x.1.secParam (r x).fromReceiver)) ctrlCallEnc encBits :=
    (corrW_lift ctrl_k hr).of_enc_eq fun x => congrArg encBits (corrW_word (r x)).symm
  have P := payStage sid F hO r hr (fun x => corrOf _ (r x).fromReceiver) hu
  { run := fun x => idealWord (Sid := Sid) statusReq x.1.replyBound statusWord >>= fun st =>
      if st.1 = true then P.run x else pure (noneW x.1.secParam (word (simMemoryCode _) (r x)))
    ppt := by
      have hp := ComputableInPolyTime.fst ctrlCallEnc (encProd encBool encBool)
      have hc : ComputableInPolyTime (fun c : CtrlCall × (Bool × Bool) => c.2.1)
          (encProd ctrlCallEnc (encProd encBool encBool)) encBool :=
        comp₁ (ComputableInPolyTime.fst encBool encBool)
          (ComputableInPolyTime.snd ctrlCallEnc (encProd encBool encBool))
      have hn := (lift₁ (j := encProd encBool encBool) (noneW_lift ctrl_k hr)).isOraclePPTOn
        (Operation := SimOp Sid)
      exact IsOraclePPTOn.bind_with
        (second := fun (x : CtrlCall) (st : Bool × Bool) => if st.1 = true then P.run x else
          pure (noneW x.1.secParam (word (simMemoryCode x.1.secParam) (r x))))
        (idealWord_ppt (Sid := Sid) (encProd encBool encBool) (fun _ : CtrlCall => statusReq)
          _ statusWord (const _) ctrl_lim statusWord_ppt)
        (IsOraclePPTOn.cond (condition := fun c : CtrlCall × (Bool × Bool) => c.2.1)
          hc (P.ppt.preprocess hp) hn)
    exact := fun x => by
      rw [receiverLast_eq, simInterp_bind, simInterp_status, map_bind]
      refine bind_congr fun st => ?_
      by_cases hs : st.1 = true
      · rw [ite_eq_left hs, ite_eq_left hs]
        exact P.exact x
      · rw [ite_eq_right hs, ite_eq_right hs, simInterp_pure, map_pure, noneW_word] }

end Stages

end QromOT.BatchOT.Grouped.Lattice.FourWay.CtrlReceiver
