import QromOT.Grouped.Certified.Controller.TypedAux.Branch
import QromOT.Grouped.Certified.Controller.PassiveAux.Tail
import QromOT.Grouped.Certified.Compile.Programs.Network

/-! # X3h0: the network activation of `Sim.honest`, compiled

After the status query, `Sim.honest` runs the real network activation `network ∅ q fresh` on the
memory with zero inputs (`freshMem`). Its reads go to the coherent fetcher at the parameter with
the empty corruption set (`passParam`). This file compiles it over the handler call together
with the two readiness bits (`PassCall`, encoded by `passEnc`):

* `ctrlMem x`: the memory decoded from the state word (`ctrlMem_ppt`);
* `passFresh y`: the fresh memory (`passFresh_ppt`, by `freshW`);
* **`passNet F hO`**: X1n's `Compiled.network` at `F.comap passEnc passParam passParam_ppt`, for
  every fetcher with the gather orders `hO : F.Orders`.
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
open QromOT.BatchOT.Global.CertifiedPartyUniform (normalize_ppt)
open QromOT.BatchOT.Grouped.Lattice.Certified (Fetcher Compiled memoryCodeX2)

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid]

/-- A network activation after the status query: the handler call and the readiness bits. -/
abbrev PassCall : Type := CtrlCall × (Bool × Bool)

/-- Its encoding. -/
abbrev passEnc : PassCall ↪ List Bool := encProd ctrlCallEnc (encProd encBool encBool)

/-- The fetcher index of the passive branch: the parameter with the empty corruption set. -/
abbrev passParam (y : PassCall) : PPTParam 2 := { y.1.1 with corrupted := ∅ }

theorem passParam_ppt : ComputableInPolyTime passParam passEnc (encPPTParam 2) := by
  unfold passParam passEnc ctrlCallEnc encHandlerCall
  fun_prop

theorem pass_k : ComputableInPolyTime (fun y : PassCall => y.1.1.secParam) passEnc encUnary :=
  ctrl_k.comp (fst _ _)

/-- The memory decoded from the state word of a handler call. -/
def ctrlMem (x : CtrlCall) : (shape x.1.secParam).Memory :=
  readWord (State.memoryCode x.1.secParam) (State.memoryDefault.val x.1.secParam) x.2.2

theorem ctrlMem_ppt :
    ComputableInPolyTime (fun x : CtrlCall => word (State.memoryCode x.1.secParam) (ctrlMem x))
      ctrlCallEnc encBits := by
  have h := (normalize_ppt State.memoryCode State.memoryDefault.val State.valid_memoryCode
    State.memoryDefault.ppt).comp (ctrl_k.prod ctrl_state)
  simp only [Function.comp_def] at h
  exact h

/-- The fresh memory of a network activation. -/
def passFresh (y : PassCall) : (shape y.1.1.secParam).Memory := freshMem (ctrlMem y.1) y.2

theorem passFresh_ppt :
    ComputableInPolyTime (fun y : PassCall => word (memoryCodeX2.code y.1.1.secParam) (passFresh y))
      passEnc encBits := by
  have hm : ComputableInPolyTime
      (fun y : PassCall => word (State.memoryCode y.1.1.secParam) (ctrlMem y.1)) passEnc encBits :=
    ctrlMem_ppt.comp (fst _ _)
  refine (freshW_lift pass_k hm (snd _ _)).of_enc_eq fun y => ?_
  rw [Certified.memoryCodeX2_code]
  exact congrArg encBits (freshW_word y.1.1.secParam (ctrlMem y.1) y.2).symm

/-- **The compiled network activation of `Sim.honest`** (X1n), for every fetcher with the gather
orders. -/
def passNet (F : SimFetcher Sid) (hO : F.Orders) :
    Compiled (F.comap passEnc passParam passParam_ppt)
      (fun y => (Wire.realReply y.1.1.secParam).prod (memoryCodeX2.code y.1.1.secParam))
      (fun y => Shape.network ∅ (ctrlSched y.1) (passFresh y)) :=
  Compiled.network (F.comap passEnc passParam passParam_ppt) (hO.comap _ _ _) pass_k
    (fun _ => ∅) (const ∅) (fun y => ctrlSched y.1) (ctrlSched_ppt.comp (fst _ _)) passFresh
    passFresh_ppt

end QromOT.BatchOT.Grouped.Lattice.FourWay.ControllerPassive
