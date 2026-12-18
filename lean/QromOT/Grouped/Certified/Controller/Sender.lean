import QromOT.Grouped.Certified.Controller.SenderAux.Stages

/-! # X3h2: the corrupt-sender branch of the controller certificate (`C = {0}`)

The simulated step `Sim.single {0}` (`Grouped/Controller.lean`), compiled on the handler calls
(`StepStage`, X3t), and the branch `ControllerBranchPPT … {0}` by X3t's `single_branch`.

* `sendStage`: `Sim.sender b` on a memory with a polynomial-time word and a polynomial-time start
  flag, by the four leaves of `sender_eq` (`startStage`, `checkStage`, `payStage`,
  `pure (none, m)`);
* `singleStage`: **the `StepStage` of `singleRun sid F {0}`**, by the two leaves of `single0_eq`
  (`sendStage` on the memory `smem q m` with flag `started q`, `pure (out q m, m)`), on the
  schedule `ctrlSched x` and the decoded memory `mem x`;
* **`sender_branch`**: `ControllerBranchPPT encoding sid setupPort external partyPort rawReal
  rawIdeal routedReal routedIdeal (fun _ => Fin.valEmbedding) {0}` for every fetcher `F` with
  `F.typed = simTyped sid` and the canonical gather orders `F.Orders`, given the D0 programs
  `P : SenderPrograms` (X1s2's `Compiled.inspect` and the request word of `Encoding.writes`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.CtrlSender
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing Certified
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord)
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod)
open QromOT.BatchOT.Global.SimQPT (WordStage)
open SimState (simMemoryCode)
open QromOT.BatchOT.Global.CertifiedPartyUniform (normalize_ppt)
open CtrlReceiver (out outW outW_word outW_lift noneW noneW_word noneW_lift)

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

/-! ## The sender simulation -/

section Send
variable (F : SimFetcher Sid) (hO : F.Orders) (P : SenderPrograms)
  (r : (x : CtrlCall) → Sim.Memory (shape x.1.secParam))
  (hr : ComputableInPolyTime (fun x => word (simMemoryCode x.1.secParam) (r x)) ctrlCallEnc encBits)
  (b : CtrlCall → Bool) (hb : ComputableInPolyTime b ctrlCallEnc encBool)

/-- **The sender simulation**, compiled. -/
def sendStage : WordStage (Op := SimOp Sid) ctrlCallEnc
    (fun x : CtrlCall => (Wire.realReply x.1.secParam).prod (simMemoryCode x.1.secParam))
    (fun x => simInterp sid F (par x) (Sim.sender (b x) (r x))) :=
  haveI := F.finite
  have hS : ComputableInPolyTime (fun x : CtrlCall =>
      b x && isStartW x.1.secParam (word (simMemoryCode x.1.secParam) (r x))) ctrlCallEnc encBool :=
    hb.bool_and' (isStartW_lift ctrl_k hr)
  have hC := isRespW_lift ctrl_k hr
  have hY := isPayW_lift ctrl_k hr
  have hN : ComputableInPolyTime (fun x : CtrlCall =>
      word ((Wire.realReply x.1.secParam).prod (simMemoryCode x.1.secParam))
        ((none : Option (shape x.1.secParam).Message), r x)) ctrlCallEnc encBits :=
    (noneW_lift ctrl_k hr).of_enc_eq fun x => congrArg encBits (noneW_word (r x)).symm
  let S := startStage sid F hO P r hr
  let C := checkStage sid F hO P r hr
  let Y := payStage sid F hO r hr
  let N := WordStage.pureWord (Op := SimOp Sid) (i := ctrlCallEnc)
    (cy := fun x : CtrlCall => (Wire.realReply x.1.secParam).prod (simMemoryCode x.1.secParam))
    (fun x : CtrlCall => ((none : Option (shape x.1.secParam).Message), r x)) hN
  have YN := WordStage.ite _ hY Y N
  have CYN := WordStage.ite _ hC C YN
  WordStage.ofEq (WordStage.ite _ hS S CYN)
    (fun x => by
      dsimp only
      rw [isStartW_word, isRespW_word, isPayW_word, sender_eq]
      by_cases h1 : (b x && isStart (r x)) = true
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : isResp (r x) = true
        · rw [ite_eq_left h2, ite_eq_left h2]
        · rw [ite_eq_right h2, ite_eq_right h2]
          by_cases h3 : isPay (r x) = true
          · rw [ite_eq_left h3, ite_eq_left h3]
          · rw [ite_eq_right h3, ite_eq_right h3, simInterp_pure])

end Send

/-! ## The step -/

/-- The decoded memory of a handler call (as X3h1's `CtrlReceiver.mem`). -/
abbrev mem (x : CtrlCall) : Sim.Memory (shape x.1.secParam) :=
  readWord (simMemoryCode x.1.secParam) (simMemoryCodeX3.dflt.val x.1.secParam) x.2.2

theorem mem_ppt :
    ComputableInPolyTime (fun x : CtrlCall => word (simMemoryCode x.1.secParam) (mem x))
      ctrlCallEnc encBits := by
  have h := (normalize_ppt simMemoryCode simMemoryCodeX3.dflt.val simMemoryCodeX3.valid
    simMemoryCodeX3.dflt.ppt).comp (ctrl_k.prod ctrl_state)
  simp only [Function.comp_def] at h
  exact h

/-- **X3h2: the compiled step of `Sim.single {0}`** (the argument `S` of `single_branch`). -/
def singleStage (F : SimFetcher Sid) (hO : F.Orders) (P : SenderPrograms) :
    StepStage simMemoryCode (fun k => simMemoryCodeX3.dflt.val k) (singleRun sid F {0}) :=
  haveI := F.finite
  have hsm : ComputableInPolyTime (fun x : CtrlCall =>
      word (simMemoryCode x.1.secParam) (smem (ctrlSched x) (mem x))) ctrlCallEnc encBits :=
    (smemW_lift ctrl_k ctrlSched_ppt mem_ppt).of_enc_eq fun x =>
      congrArg encBits (smemW_word (mem x) (ctrlSched x)).symm
  have hst : ComputableInPolyTime (fun x : CtrlCall => started (ctrlSched x)) ctrlCallEnc encBool :=
    (startedW_lift (e := ctrlCallEnc) ctrlSched_ppt).of_enc_eq fun x =>
      congrArg encBool (startedW_word (ctrlSched x)).symm
  have hout : ComputableInPolyTime (fun x : CtrlCall =>
      word ((Wire.realReply x.1.secParam).prod (simMemoryCode x.1.secParam))
        (out (ctrlSched x) (mem x), mem x)) ctrlCallEnc encBits :=
    (bitsAppend (outW_lift ctrl_k ctrlSched_ppt mem_ppt) mem_ppt).of_enc_eq fun x =>
      congrArg encBits (by rw [word_prod, outW_word])
  have hR := runsW_lift (e := ctrlCallEnc) ctrlSched_ppt
  let Sv := sendStage sid F hO P (fun x => smem (ctrlSched x) (mem x)) hsm
    (fun x => started (ctrlSched x)) hst
  let N := WordStage.pureWord (Op := SimOp Sid) (i := ctrlCallEnc)
    (cy := fun x : CtrlCall => (Wire.realReply x.1.secParam).prod (simMemoryCode x.1.secParam))
    (fun x : CtrlCall => (out (ctrlSched x) (mem x), mem x)) hout
  WordStage.ofEq (WordStage.ite _ hR Sv N)
    (fun x => by
      dsimp only
      rw [runsW_word]
      show _ = simInterp sid F (par x) (Sim.single {0} (ctrlSched x) (mem x))
      rw [single0_eq]
      by_cases h : runs (ctrlSched x) = true
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, simInterp_pure])

/-! ## The branch -/

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- **X3h2: the corrupt-sender branch** of the controller certificate (`C = {0}`), given the D0
programs `P` (X1s2's `Compiled.inspect` and the request word of `Encoding.writes`). -/
theorem sender_branch (F : SimFetcher Sid) (hF : F.typed = simTyped sid) (hO : F.Orders)
    (P : SenderPrograms) :
    ControllerBranchPPT encoding sid setupPort external partyPort rawReal rawIdeal routedReal
      routedIdeal (fun _ => Fin.valEmbedding) {0} :=
  single_branch sid external F hF {0} (by decide) (by decide) (singleStage sid F hO P)

end QromOT.BatchOT.Grouped.Lattice.FourWay.CtrlSender
