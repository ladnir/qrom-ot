import QromOT.Grouped.Certified.Controller.ReceiverAux.Stages

/-! # X3h1: the corrupt-receiver branch of the controller certificate (`C = {1}`)

The simulated step `Sim.single {1}` (`Grouped/Controller.lean`), compiled on the handler calls
(`StepStage`, X3t), and the branch `ControllerBranchPPT … {1}` by X3t's `single_branch`.

* `recvStage`: `Sim.receiver` on a memory with a polynomial-time word, by the three leaves of
  `receiver_eq` (`keysStage`, `corrStage`, `pure (none, m)`);
* `singleStage`: **the `StepStage` of `singleRun sid F {1}`**, by the two leaves of `single1_eq`
  (`recvStage` on the memory `rmem q m`, `pure (out q m, m)`), on the schedule `ctrlSched x` and the
  decoded memory `mem x`;
* **`receiver_branch`**: `ControllerBranchPPT encoding sid setupPort external partyPort rawReal
  rawIdeal routedReal routedIdeal (fun _ => Fin.valEmbedding) {1}` for every fetcher `F` with
  `F.typed = simTyped sid` and the canonical gather orders `F.Orders`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.CtrlReceiver
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing Certified
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord)
open QromOT.BatchOT.Global.CertifiedPartyUniform (normalize_ppt word_prod)
open QromOT.BatchOT.Global.SimQPT (WordStage)
open SimState (simMemoryCode)

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

/-! ## The receiver simulation -/

section Recv
variable (F : SimFetcher Sid) (hO : F.Orders)
  (r : (x : CtrlCall) → Sim.Memory (shape x.1.secParam))
  (hr : ComputableInPolyTime (fun x => word (simMemoryCode x.1.secParam) (r x)) ctrlCallEnc encBits)

/-- **The receiver simulation**, compiled. -/
def recvStage : WordStage (Op := SimOp Sid) ctrlCallEnc
    (fun x : CtrlCall => (Wire.realReply x.1.secParam).prod (simMemoryCode x.1.secParam))
    (fun x => simInterp sid F (par x) (Sim.receiver (r x))) :=
  haveI := F.finite
  have hK := isKeysW_lift ctrl_k hr
  have hC := isCorrW_lift ctrl_k hr
  have hN : ComputableInPolyTime (fun x : CtrlCall =>
      word ((Wire.realReply x.1.secParam).prod (simMemoryCode x.1.secParam))
        ((none : Option (shape x.1.secParam).Message), r x)) ctrlCallEnc encBits :=
    (noneW_lift ctrl_k hr).of_enc_eq fun x => congrArg encBits (noneW_word (r x)).symm
  let K := keysStage sid F hO r hr
  let C := corrStage sid F hO r hr
  let N := WordStage.pureWord (Op := SimOp Sid) (i := ctrlCallEnc)
    (cy := fun x : CtrlCall => (Wire.realReply x.1.secParam).prod (simMemoryCode x.1.secParam))
    (fun x : CtrlCall => ((none : Option (shape x.1.secParam).Message), r x)) hN
  WordStage.ofEq (WordStage.ite _ hK K (WordStage.ite _ hC C N))
    (fun x => by
      dsimp only
      rw [isKeysW_word, isCorrW_word, receiver_eq]
      by_cases h1 : isKeys (r x) = true
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : isCorr (r x) = true
        · rw [ite_eq_left h2, ite_eq_left h2]
        · rw [ite_eq_right h2, ite_eq_right h2, simInterp_pure])

end Recv

/-! ## The step -/

/-- The decoded memory of a handler call. -/
abbrev mem (x : CtrlCall) : Sim.Memory (shape x.1.secParam) :=
  readWord (simMemoryCode x.1.secParam) (simMemoryCodeX3.dflt.val x.1.secParam) x.2.2

theorem mem_ppt :
    ComputableInPolyTime (fun x : CtrlCall => word (simMemoryCode x.1.secParam) (mem x))
      ctrlCallEnc encBits := by
  have h := (normalize_ppt simMemoryCode simMemoryCodeX3.dflt.val simMemoryCodeX3.valid
    simMemoryCodeX3.dflt.ppt).comp (ctrl_k.prod ctrl_state)
  simp only [Function.comp_def] at h
  exact h

/-- **X3h1: the compiled step of `Sim.single {1}`** (the argument `S` of `single_branch`). -/
def singleStage (F : SimFetcher Sid) (hO : F.Orders) :
    StepStage simMemoryCode (fun k => simMemoryCodeX3.dflt.val k) (singleRun sid F {1}) :=
  haveI := F.finite
  have hrm : ComputableInPolyTime (fun x : CtrlCall =>
      word (simMemoryCode x.1.secParam) (rmem (ctrlSched x) (mem x))) ctrlCallEnc encBits :=
    (rmemW_lift ctrl_k ctrlSched_ppt mem_ppt).of_enc_eq fun x =>
      congrArg encBits (rmemW_word (mem x) (ctrlSched x)).symm
  have hout : ComputableInPolyTime (fun x : CtrlCall =>
      word ((Wire.realReply x.1.secParam).prod (simMemoryCode x.1.secParam))
        (out (ctrlSched x) (mem x), mem x)) ctrlCallEnc encBits :=
    (bitsAppend (outW_lift ctrl_k ctrlSched_ppt mem_ppt) mem_ppt).of_enc_eq fun x =>
      congrArg encBits (by rw [word_prod, outW_word])
  have hR := runsW_lift (e := ctrlCallEnc) ctrlSched_ppt
  let Rv := recvStage sid F hO (fun x => rmem (ctrlSched x) (mem x)) hrm
  let N := WordStage.pureWord (Op := SimOp Sid) (i := ctrlCallEnc)
    (cy := fun x : CtrlCall => (Wire.realReply x.1.secParam).prod (simMemoryCode x.1.secParam))
    (fun x : CtrlCall => (out (ctrlSched x) (mem x), mem x)) hout
  WordStage.ofEq (WordStage.ite _ hR Rv N)
    (fun x => by
      dsimp only
      rw [runsW_word]
      show _ = simInterp sid F (par x) (Sim.single {1} (ctrlSched x) (mem x))
      rw [single1_eq]
      by_cases h : runs (ctrlSched x) = true
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, simInterp_pure])

/-! ## The branch -/

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- **X3h1: the corrupt-receiver branch** of the controller certificate (`C = {1}`). -/
theorem receiver_branch (F : SimFetcher Sid) (hF : F.typed = simTyped sid) (hO : F.Orders) :
    ControllerBranchPPT encoding sid setupPort external partyPort rawReal rawIdeal routedReal
      routedIdeal (fun _ => Fin.valEmbedding) {1} :=
  single_branch sid external F hF {1} (by decide) (by decide) (singleStage sid F hO)

end QromOT.BatchOT.Grouped.Lattice.FourWay.CtrlReceiver
