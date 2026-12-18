import QromOT.Grouped.Certified.Controller.PassiveAux.Net

/-! # X3h0: the passive branch (`C = ∅`) of the controller certificate

At `C = ∅` the controller runs `Sim.honest` (`Grouped/Controller.lean`): a status query, the real
network activation on the memory with zero inputs (`honest_eq`), then at most one backdoor
signal. On words (`passProg`):

1. `idealWord statusReq limit statusWord`: the status query (X3t `simInterp_status`; the request
   word does not depend on `k`, `backdoorRequest_eq`);
2. `(passNet F hO).run (x, ready)`: X1n's `Compiled.network` over the call and the readiness bits
   at the fetcher `F.comap passEnc passParam passParam_ppt` (`Net.lean`);
3. `tailProg`: the signal, decided from the phase slots of the old memory word and of the new one
   (`doneW`, `deliveredW`), each a single `idealWord` (X3t `simInterp_signal`).

* `passStage F hO`: the `StepStage` of `passive_branch` (output
  `word ((realReply k).prod (memoryCode k))` of `passiveRun sid F p (ctrlSched x) (decoded state)`);
* **`passive_branch_cert`**: `ControllerBranchPPT … (fun _ => Fin.valEmbedding) ∅` for every
  fetcher `F` with `F.typed = simTyped sid` and `F.Orders` (X3t `passive_branch`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.ControllerPassive
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord)
open QromOT.BatchOT.Global.CertifiedNetworkIdeal (backdoor)
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod length_word)
open QromOT.BatchOT.Grouped.Lattice.Certified (Fetcher Compiled memoryCodeX2 ControllerBranchPPT)
open FS.Growing FS.Growing.Regev

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

/-! ## The word program -/

/-- The request word of a backdoor call (the same for every `k`, `backdoorRequest_eq`). -/
def signalReq (b : OTBackdoor) : List Bool := true :: false :: word backdoor b

/-- One discarded backdoor call returning `w`. -/
def signalProg (b : OTBackdoor) (limit : ℕ) (w : List Bool) :
    FunctionOracleComp (SimOp Sid) (List Bool) :=
  (fun _ => w) <$> idealWord (signalReq b) limit (fun _ => ())

/-- The tail on words: input `((call, ready), output word of the network activation)`. -/
def tailProg (z : PassCall × List Bool) : FunctionOracleComp (SimOp Sid) (List Bool) :=
  if doneW z.1.1.1.secParam (word (State.memoryCode z.1.1.1.secParam) (ctrlMem z.1.1)) then
    pure z.2
  else if doneW z.1.1.1.secParam (z.2.drop (Wire.realReply z.1.1.1.secParam).width) then
    (if deliveredW z.1.1.1.secParam (z.2.drop (Wire.realReply z.1.1.1.secParam).width) then
      signalProg .deliver z.1.1.1.replyBound z.2
    else signalProg .abort z.1.1.1.replyBound z.2)
  else pure z.2

/-- **The passive step on words**: status, compiled network activation, tail. -/
def passProg (F : SimFetcher Sid) (hO : F.Orders) (x : CtrlCall) :
    FunctionOracleComp (SimOp Sid) (List Bool) :=
  idealWord (signalReq .query) x.1.replyBound statusWord >>= fun ready =>
    (passNet F hO).run (x, ready) >>= fun w => tailProg ((x, ready), w)

/-! ## Polynomial time -/

theorem signalProg_ppt (b : OTBackdoor) :
    IsOraclePPTOn (encProd passEnc encBits) encBits
      (fun z : PassCall × List Bool => signalProg (Sid := Sid) b z.1.1.1.replyBound z.2) := by
  have hl : ComputableInPolyTime (fun z : PassCall × List Bool => z.1.1.1.replyBound)
      (encProd passEnc encBits) encUnary := by
    unfold passEnc ctrlCallEnc encHandlerCall
    fun_prop
  exact (idealWord_ppt (Sid := Sid) (encFinite Unit) (fun _ => signalReq b) _ (fun _ => ())
    (const _) hl (const ())).map_discard (snd _ _)

theorem tailProg_ppt :
    IsOraclePPTOn (encProd passEnc encBits) encBits (tailProg (Sid := Sid)) := by
  have hk : ComputableInPolyTime (fun z : PassCall × List Bool => z.1.1.1.secParam)
      (encProd passEnc encBits) encUnary := pass_k.comp (fst _ _)
  have hs0 : ComputableInPolyTime
      (fun z : PassCall × List Bool => word (State.memoryCode z.1.1.1.secParam) (ctrlMem z.1.1))
      (encProd passEnc encBits) encBits := (ctrlMem_ppt.comp (fst _ _)).comp (fst _ _)
  have hs1 : ComputableInPolyTime
      (fun z : PassCall × List Bool => z.2.drop (Wire.realReply z.1.1.1.secParam).width)
      (encProd passEnc encBits) encBits :=
    bitsDropWithInput (snd _ _) (Wire.width_realReply.comp hk)
  have hpure : IsOraclePPTOn (encProd passEnc encBits) encBits
      (fun z : PassCall × List Bool => (pure z.2 : FunctionOracleComp (SimOp Sid) (List Bool))) :=
    (snd _ _).isOraclePPTOn
  exact IsOraclePPTOn.cond (doneW_lift hk hs0) hpure
    (IsOraclePPTOn.cond (doneW_lift hk hs1)
      (IsOraclePPTOn.cond (deliveredW_lift hk hs1) (signalProg_ppt .deliver)
        (signalProg_ppt .abort)) hpure)

theorem passProg_ppt (F : SimFetcher Sid) (hO : F.Orders) :
    IsOraclePPTOn ctrlCallEnc encBits (passProg F hO) := by
  have hl : ComputableInPolyTime (fun x : CtrlCall => x.1.replyBound) ctrlCallEnc encUnary := by
    unfold ctrlCallEnc encHandlerCall
    fun_prop
  have hstatus := idealWord_ppt (Sid := Sid) (encProd encBool encBool)
    (fun _ : CtrlCall => signalReq .query) _ statusWord (const _) hl statusWord_ppt
  exact hstatus.bind_with ((passNet F hO).ppt.bind_with tailProg_ppt)

/-! ## Exactness -/

/-- The memory part of an output word. -/
private theorem drop_word (k : ℕ) (r : Shape.Step (shape k)) :
    (word ((Wire.realReply k).prod (State.memoryCode k)) r).drop (Wire.realReply k).width =
      word (State.memoryCode k) r.2 := by
  rw [word_prod, List.drop_left' (length_word (Wire.realReply k) r.1)]

/-- A discarded signal followed by the result, under `simInterp`. -/
theorem signal_exact (F : SimFetcher Sid) (p : PPTParam 2) (b : OTBackdoor) {Y : Type}
    (c : BitCode Y) (y : Y) :
    word c <$> simInterp sid F p
        ((Sim.signal (S := shape p.secParam) b >>= fun _ => pure y) :
          Sim.Code (shape p.secParam) Y) =
      signalProg b p.replyBound (word c y) := by
  rw [simInterp_bind, simInterp_signal]
  unfold signalProg idealWord
  simp only [simInterp_pure, map_eq_bind_pure_comp, Function.comp_def]
  rfl

/-- **The tail on words** is the interpretation of `honestTail` on the output word. -/
theorem tailProg_exact (F : SimFetcher Sid) (x : CtrlCall) (ready : Bool × Bool)
    (r : Shape.Step (shape x.1.secParam)) :
    tailProg ((x, ready),
        word ((Wire.realReply x.1.secParam).prod (State.memoryCode x.1.secParam)) r) =
      word ((Wire.realReply x.1.secParam).prod (State.memoryCode x.1.secParam)) <$>
        simInterp sid F { x.1 with corrupted := ∅ } (honestTail (ctrlMem x) r) := by
  unfold tailProg
  dsimp only
  rw [drop_word, doneW_word, doneW_word]
  unfold honestTail
  rcases h0 : (ctrlMem x).phase with _ | _ | _ | v0 <;>
    rcases h1 : r.2.phase with _ | _ | _ | (_ | _) <;>
    (try rw [deliveredW_word _ r.2 _ h1]) <;>
    simp only [isDone, isDelivered, passiveSig, Bool.false_eq_true, ↓reduceIte] <;>
    first
    | exact (signal_exact sid F { x.1 with corrupted := ∅ } _ _ r).symm
    | exact (map_pure _ r).symm

/-- **Exactness of the passive step on words.** -/
theorem passProg_exact (F : SimFetcher Sid) (hO : F.Orders) (x : CtrlCall) :
    passProg F hO x =
      word ((Wire.realReply x.1.secParam).prod (State.memoryCode x.1.secParam)) <$>
        passiveRun sid F x.1 (ctrlSched x)
          (readWord (State.memoryCode x.1.secParam) (State.memoryDefault.val x.1.secParam) x.2.2) := by
  change _ = _ <$> simInterp sid F { x.1 with corrupted := ∅ }
    (Sim.honest (ctrlSched x) (ctrlMem x))
  rw [honest_eq, simInterp_bind, simInterp_status, map_bind]
  unfold passProg
  congr 1
  funext ready
  rw [(passNet F hO).exact, bind_map_left, simInterp_bind, simInterp_read, map_bind]
  simp only [Certified.memoryCodeX2_code]
  congr 1
  funext r
  exact tailProg_exact sid F x ready r

/-! ## The branch -/

/-- **The X3h0 step stage**: the passive step compiled on the handler calls. -/
def passStage (F : SimFetcher Sid) (hO : F.Orders) :
    StepStage (fun k => State.memoryCode k) (fun k => State.memoryDefault.val k)
      (passiveRun sid F) where
  run := passProg F hO
  ppt := passProg_ppt F hO
  exact := passProg_exact sid F hO

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- **X3h0**: the passive branch (`C = ∅`, `Sim.honest`) of the controller certificate, for every
coherent fetcher (`F.typed = simTyped sid`) with the gather orders. -/
theorem passive_branch_cert (F : SimFetcher Sid) (hF : F.typed = simTyped sid) (hO : F.Orders) :
    ControllerBranchPPT encoding sid setupPort external partyPort rawReal rawIdeal routedReal
      routedIdeal (fun _ => Fin.valEmbedding) ∅ :=
  passive_branch sid external F hF (passStage sid F hO)

end QromOT.BatchOT.Grouped.Lattice.FourWay.ControllerPassive
