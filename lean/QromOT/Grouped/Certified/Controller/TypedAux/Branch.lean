import QromOT.Grouped.Certified.Controller.Typed
import QromOT.Grouped.Certified.Controller.Mail

/-! # X3t: a simulated branch of the controller certificate from a compiled step

The interface for X3h0 (`C = ∅`), X3h1 (`C = {1}`) and X3h2 (`C = {0}`), mirroring the honest
`NetCompiled` / `netBranch` / `honest_handle` (X2h).

A handler call is `(p, ((), request word), state word)` (`CtrlCall`, encoded by `ctrlCallEnc`,
the input encoding of `ControllerBranchPPT`). A routed request with tag bit `true` carries the
schedule `ctrlSched x`; the state word decodes to `readWord (code k) (dflt k) x.2.2`.

* `StepStage code dflt run`: **the X3h argument**, a `WordStage` on the handler calls computing
  `word ((realReply k).prod (code k))` of `run x.1 (ctrlSched x) (decoded state)`;
* `simStepWord_ppt`: `simStepWord` is uniform strict oracle PPT given a `StepStage` and the
  polynomial-time normalization of the state word;
* **`passive_branch`**, **`single_branch`**: `ControllerBranchPPT … (fun _ => Fin.valEmbedding) C`
  at the concrete ports, for every coherent fetcher (`F.typed = simTyped sid`) and every compiled
  step of `Sim.honest` (at `∅`) or `Sim.single C` (at `C ≠ ∅, univ`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open Turing.MultiTapeTM DepWordInterface ComputableInPolyTime
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord)
open QromOT.BatchOT.Global.CertifiedPartyUniform (normalize_ppt word_prod length_word)
open QromOT.BatchOT.Global.SimQPT (WordStage)
open Certified.ControllerMail (partyNone partyNone_exact)
open SimState (simMemoryCode)

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

/-! ## Handler calls -/

/-- A handler call of the controller certificate: parameter, (channel, request word), state. -/
abbrev CtrlCall : Type := PPTParam 2 × ((Unit × List Bool) × List Bool)

/-- The input encoding of the `handle` field of the controller certificate. -/
abbrev ctrlCallEnc : CtrlCall ↪ List Bool := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits

theorem ctrl_p : ComputableInPolyTime (fun x : CtrlCall => x.1) ctrlCallEnc (encPPTParam 2) := by
  unfold ctrlCallEnc encHandlerCall
  fun_prop

theorem ctrl_k : ComputableInPolyTime (fun x : CtrlCall => x.1.secParam) ctrlCallEnc encUnary := by
  have hk : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by
    fun_prop
  exact hk.comp ctrl_p

theorem ctrl_raw : ComputableInPolyTime (fun x : CtrlCall => x.2.1.2) ctrlCallEnc encBits := by
  unfold ctrlCallEnc encHandlerCall
  fun_prop

theorem ctrl_state : ComputableInPolyTime (fun x : CtrlCall => x.2.2) ctrlCallEnc encBits := by
  unfold ctrlCallEnc encHandlerCall
  fun_prop

/-- The schedule of a network request: the routed request after its tag bit, decoded. -/
def ctrlSched (x : CtrlCall) : (shape x.1.secParam).Schedule :=
  readWord (Wire.schedule x.1.secParam) (.read 0) x.2.1.2.tail

theorem ctrlSched_ppt :
    ComputableInPolyTime (fun x : CtrlCall => word (Wire.schedule x.1.secParam) (ctrlSched x))
      ctrlCallEnc encBits := by
  have hkw : ComputableInPolyTime (fun x : CtrlCall => (x.1.secParam, x.2.1.2.tail)) ctrlCallEnc
      (encProd encUnary encBits) := ctrl_k.prod ((tail (encA := encBool)).comp ctrl_raw)
  have h := (normalize_ppt Wire.schedule (fun _ => .read 0) Wire.valid_schedule
    Wire.default_schedule_ppt).comp hkw
  simp only [Function.comp_def] at h
  exact h

/-! ## The compiled step -/

section Step
variable {M : ℕ → Type} (code : ∀ k, BitCode (M k)) (dflt : ∀ k, M k)
  (run : (p : PPTParam 2) → (shape p.secParam).Schedule → M p.secParam →
    FunctionOracleComp (SimOp Sid) (Option (shape p.secParam).Message × M p.secParam))

/-- **The X3h argument**: the network activation of a simulated branch, compiled on the handler
calls (output `word ((realReply k).prod (code k))` of the typed step). -/
abbrev StepStage :=
  WordStage (Op := SimOp Sid) ctrlCallEnc
    (fun x : CtrlCall => (Wire.realReply x.1.secParam).prod (code x.1.secParam))
    (fun x => run x.1 (ctrlSched x) (readWord (code x.1.secParam) (dflt x.1.secParam) x.2.2))

variable {code dflt run}

/-- The word program of a simulated branch: tag bit `true` runs the compiled step and splits its
output; tag bit `false` (a party input) replies `none`. -/
def stepProg (S : StepStage code dflt run) (x : CtrlCall) :
    FunctionOracleComp (SimOp Sid) (List Bool × List Bool) :=
  if x.2.1.2.headD false = true then
    (fun w => (true :: w.take (Wire.realReply x.1.secParam).width,
      w.drop (Wire.realReply x.1.secParam).width)) <$> S.run x
  else pure (false :: partyNone x.1.secParam,
    word (code x.1.secParam) (readWord (code x.1.secParam) (dflt x.1.secParam) x.2.2))

theorem stepProg_ppt (S : StepStage code dflt run)
    (hnorm : ComputableInPolyTime
      (fun x : ℕ × List Bool => word (code x.1) (readWord (code x.1) (dflt x.1) x.2))
      (encProd encUnary encBits) encBits) :
    IsOraclePPTOn ctrlCallEnc (encProd encBits encBits) (stepProg S) := by
  have hW : ComputableInPolyTime (fun x : CtrlCall => (Wire.realReply x.1.secParam).width)
      ctrlCallEnc encUnary := Wire.width_realReply.comp ctrl_k
  have hm : ComputableInPolyTime (fun x : CtrlCall =>
      word (code x.1.secParam) (readWord (code x.1.secParam) (dflt x.1.secParam) x.2.2))
      ctrlCallEnc encBits := by
    have h := hnorm.comp (ctrl_k.prod ctrl_state)
    simp only [Function.comp_def] at h
    exact h
  have hpn : ComputableInPolyTime (fun x : CtrlCall => partyNone x.1.secParam) ctrlCallEnc
      encBits := by
    have h := (bitsReplicate false).comp (Wire.width_partyReply.comp ctrl_k)
    simp only [Function.comp_def] at h
    unfold partyNone
    exact h
  have hsplit : ComputableInPolyTime
      (fun y : CtrlCall × List Bool => (true :: y.2.take (Wire.realReply y.1.1.secParam).width,
        y.2.drop (Wire.realReply y.1.1.secParam).width))
      (encProd ctrlCallEnc encBits) (encProd encBits encBits) := by
    have hW' : ComputableInPolyTime (fun y : CtrlCall × List Bool =>
        (Wire.realReply y.1.1.secParam).width) (encProd ctrlCallEnc encBits) encUnary := by
      have h := hW.comp (fst ctrlCallEnc encBits)
      simp only [Function.comp_def] at h
      exact h
    exact (bitsCons (const true) (bitsTakeWithInput (snd _ _) hW')).prod
      (bitsDropWithInput (snd _ _) hW')
  have hnet := S.ppt.map_with (f := fun x w => (true :: w.take (Wire.realReply x.1.secParam).width,
    w.drop (Wire.realReply x.1.secParam).width)) hsplit
  have hparty : IsOraclePPTOn ctrlCallEnc (encProd encBits encBits) (fun x : CtrlCall =>
      pure (false :: partyNone x.1.secParam,
        word (code x.1.secParam) (readWord (code x.1.secParam) (dflt x.1.secParam) x.2.2))) :=
    ((bitsCons (const false) hpn).prod hm).isOraclePPTOn (Operation := SimOp Sid)
  have hhead : ComputableInPolyTime (fun x : CtrlCall => decide (x.2.1.2.headD false = true))
      ctrlCallEnc encBool := by
    have h := (headD (encA := encBool) (encL := encBits) false).comp ctrl_raw
    simp only [Function.comp_def] at h ⊢
    exact h
  exact IsOraclePPTOn.ite hhead hnet hparty

/-- **Exactness**: on every handler call, `simStepWord` is `stepProg`. -/
theorem simStepWord_eq (S : StepStage code dflt run) (x : CtrlCall) :
    simStepWord (code x.1.secParam) (dflt x.1.secParam) x.1.secParam (run x.1) x.2.1 x.2.2 =
      stepProg S x := by
  obtain ⟨p, ⟨⟨⟩, w⟩, s⟩ := x
  unfold simStepWord stepProg
  dsimp only
  rw [routedReal_decode]
  cases h : w.headD false
  · simp only [Bool.false_eq_true, ite_false]
    rw [partyNone_exact]
    rfl
  · simp only [ite_true]
    rw [S.exact, Functor.map_map]
    congr 1
    funext r
    simp only [word_prod, ← length_word (Wire.realReply p.secParam) r.1, List.take_left',
      List.drop_left']
    rfl

theorem simStepWord_ppt (S : StepStage code dflt run)
    (hnorm : ComputableInPolyTime
      (fun x : ℕ × List Bool => word (code x.1) (readWord (code x.1) (dflt x.1) x.2))
      (encProd encUnary encBits) encBits) :
    IsOraclePPTOn ctrlCallEnc (encProd encBits encBits) (fun x : CtrlCall =>
      simStepWord (code x.1.secParam) (dflt x.1.secParam) x.1.secParam (run x.1) x.2.1 x.2.2) :=
  (stepProg_ppt S hnorm).of_eq fun x => (simStepWord_eq S x).symm

end Step

/-! ## The branches -/

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- The typed step of the passive branch (`Sim.honest` at `C = ∅`). -/
abbrev passiveRun (F : SimFetcher Sid) (p : PPTParam 2) (q : (shape p.secParam).Schedule)
    (m : (shape p.secParam).Memory) :=
  simInterp sid F { p with corrupted := ∅ } (Sim.honest q m)

/-- The typed step of a simulated branch with one corrupt party (`Sim.single C`). -/
abbrev singleRun (F : SimFetcher Sid) (C : Finset (Fin 2)) (p : PPTParam 2)
    (q : (shape p.secParam).Schedule) (m : Sim.Memory (shape p.secParam)) :=
  simInterp sid F { p with corrupted := C } (Sim.single C q m)

/-- **X3h0's target from a compiled step**: the passive branch of the controller certificate. -/
theorem passive_branch (F : SimFetcher Sid) (hF : F.typed = simTyped sid)
    (S : StepStage (fun k => State.memoryCode k) (fun k => State.memoryDefault.val k)
      (passiveRun sid F)) :
    ControllerBranchPPT encoding sid setupPort external partyPort rawReal rawIdeal routedReal
      routedIdeal (fun _ => Fin.valEmbedding) ∅ := by
  have hnorm := normalize_ppt State.memoryCode State.memoryDefault.val State.valid_memoryCode
    State.memoryDefault.ppt
  refine (simStepWord_ppt S hnorm).of_eq fun x => ?_
  exact (passive_step sid external F hF x.1 x.2.1 x.2.2).symm

/-- **X3h1's (`C = {1}`) and X3h2's (`C = {0}`) target from a compiled step**. -/
theorem single_branch (F : SimFetcher Sid) (hF : F.typed = simTyped sid)
    (C : Finset (Fin 2)) (hu : C ≠ Finset.univ) (h0 : C ≠ ∅)
    (S : StepStage simMemoryCode (fun k => simMemoryCodeX3.dflt.val k) (singleRun sid F C)) :
    ControllerBranchPPT encoding sid setupPort external partyPort rawReal rawIdeal routedReal
      routedIdeal (fun _ => Fin.valEmbedding) C := by
  have hnorm := normalize_ppt simMemoryCode simMemoryCodeX3.dflt.val simMemoryCodeX3.valid
    simMemoryCodeX3.dflt.ppt
  refine (simStepWord_ppt S hnorm).of_eq fun x => ?_
  exact (single_step sid external F hF x.1 C hu h0 x.2.1 x.2.2).symm

end QromOT.BatchOT.Grouped.Lattice.FourWay
