import QromOT.Grouped.Certified.Controller.Mail
import QromOT.Grouped.Certified.Honest.Init
import QromOT.Grouped.Certified.Sample.Init

/-! # X3i: the `init` field of the controller certificate

The elementary controller `controllerL E sid k` (`Lowered.lean`) initializes as
`Shape.Encoding.controller` (lowering and access routing keep `init`), by cases on the
corruption set `C`:

| `C`          | initialization                         | encoded word                                  |
|--------------|----------------------------------------|-----------------------------------------------|
| `univ`       | `pure (none, none)`                    | X3m's `full_init_ppt`                         |
| `∅`          | the honest coin pair (`honest_init`)   | coin word `++` `State.restDefault` (as X2i)   |
| `{0}`, `{1}` | `Sim.init` (`sim_init`: the tape)      | tape word `++` `simRestDefault`               |

* `codec_empty_enc`, `codec_single_enc`: `controllerCodec` at `∅` and at `{0}`, `{1}` is the word of
  `State.memoryCode` and of `SimState.simMemoryCode`;
* `simRestDefault`, `simOf_word`: the initial simulator memory word is the tape word followed by
  the fixed word of the initial stage and the two empty mailboxes;
* `passive_init_ppt`, `single_init_ppt`: the branches `∅`, `{0}`, `{1}`;
* **`controller_init_ppt`** (general `E`) and **`FourWay.controller_initL`** (at `encoding`): the
  `init` field of `ControllerCertL` with codec `controllerCodec E sid`, by `finite_cases` on
  `p.corrupted`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational Cslib.Probability
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev
open QromOT.BatchOT.Global
open CertifiedNetworkPorts (word)
open CertifiedFixedCodec (DefaultWord)
open FourWay.SimState (simMemoryCode stage stageDefault)

variable {Sid : Type} (E : ∀ k, (shape k).Encoding Sid) (sid : Sid)

/-! ## The codec at `∅`, `{0}`, `{1}` -/

theorem empty_ne_univ : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
theorem zero_ne_univ : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
theorem one_ne_univ : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
theorem zero_ne_empty : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
theorem one_ne_empty : ({1} : Finset (Fin 2)) ≠ ∅ := by decide

/-- `controllerCodec` at `∅` writes the honest memory code. -/
theorem codec_empty_enc (k : ℕ) (st : (shape k).Memory) :
    (controllerCodec E sid k ∅).enc st = word (FourWay.State.memoryCode k) st := by
  rw [controllerCodec_enc]
  simp only [codeAt, FourWay.Wire.word_transfer, stateCodeAt, empty_ne_univ, ↓reduceDIte]
  rfl

/-- `controllerCodec` at `{0}` writes the simulator memory code. -/
theorem codec_zero_enc (k : ℕ) (st : Sim.Memory (shape k)) :
    (controllerCodec E sid k {0}).enc st = word (simMemoryCode k) st := by
  rw [controllerCodec_enc]
  simp only [codeAt, FourWay.Wire.word_transfer, stateCodeAt, zero_ne_univ, zero_ne_empty,
    ↓reduceDIte]
  rfl

/-- `controllerCodec` at `{1}` writes the simulator memory code. -/
theorem codec_one_enc (k : ℕ) (st : Sim.Memory (shape k)) :
    (controllerCodec E sid k {1}).enc st = word (simMemoryCode k) st := by
  rw [controllerCodec_enc]
  simp only [codeAt, FourWay.Wire.word_transfer, stateCodeAt, one_ne_univ, one_ne_empty,
    ↓reduceDIte]
  rfl

/-! ## The initial simulator memory word -/

/-- The initial stage and the two empty mailboxes (the simulator memory after the tape). -/
def simRestDefault :=
  stageDefault.prod ((DefaultWord.none FourWay.Wire.width_message).prod
    (DefaultWord.none FourWay.Wire.width_message))

/-- The code of the simulator memory after the tape. -/
abbrev simRestCode (k : ℕ) :=
  (stage k).prod ((FourWay.State.memMail k).prod (FourWay.State.memMail k))

/-- **The initial simulator memory word** is the tape word followed by the fixed word of
`simRestDefault`. -/
theorem simOf_word (k : ℕ) (t : Sim.Tape (shape k)) :
    word (simMemoryCode k) (FourWay.Sample.simOf k t) =
      word (FourWay.Sample.tapeCode k) t ++ word (simRestCode k) (simRestDefault.val k) := by
  have hr : simRestDefault.val k = (Sim.Stage.start, none, none) := rfl
  rw [FourWay.SimState.simMemory_word, hr, simRestCode, CertifiedPartyUniform.word_prod,
    CertifiedPartyUniform.word_prod, List.append_assoc, List.append_assoc]
  rfl

/-! ## The initializations -/

/-- At `∅` the controller draws the honest coin pair. -/
theorem passive_init_eq (k : ℕ) :
    ((Quantum.GlobalPort.routeAccess (controllerL E sid k)) k ∅).init =
      FourWay.Sample.memOf k <$> FourWay.Sample.realCoins k :=
  FourWay.Sample.honest_init k

/-- At `{0}` the controller runs `Sim.init`, which draws the tape. -/
theorem zero_init_eq (k : ℕ) :
    ((Quantum.GlobalPort.routeAccess (controllerL E sid k)) k {0}).init =
      FourWay.Sample.simOf k <$> FourWay.Sample.simTape k :=
  FourWay.Sample.sim_init k

/-- At `{1}` the controller runs `Sim.init`, which draws the tape. -/
theorem one_init_eq (k : ℕ) :
    ((Quantum.GlobalPort.routeAccess (controllerL E sid k)) k {1}).init =
      FourWay.Sample.simOf k <$> FourWay.Sample.simTape k :=
  FourWay.Sample.sim_init k

/-! ## The branches -/

/-- **The `∅` branch** of field `init`: the honest coin pair (as X2i). -/
theorem passive_init_ppt : IsPPTOn (encPPTParam 2) encBits (fun p : PPTParam 2 =>
    (controllerCodec E sid p.secParam ∅).enc <$>
      ((Quantum.GlobalPort.routeAccess (controllerL E sid p.secParam)) p.secParam ∅).init) := by
  have hk : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by
    fun_prop
  refine FourWay.Sample.init_ppt_of_coins
    (fun p => ((Quantum.GlobalPort.routeAccess (controllerL E sid p.secParam)) p.secParam ∅).init)
    (fun p => (controllerCodec E sid p.secParam ∅).enc)
    (fun p => FourWay.Sample.memOf p.secParam)
    (fun p => by rw [passive_init_eq])
    (fun x => x.2 ++ word (FourWay.State.restCode x.1.secParam)
      (FourWay.State.restDefault.val x.1.secParam))
    (bitsAppend (snd _ _) (FourWay.State.restDefault.ppt.comp (hk.comp (fst _ _))))
    (fun p rs => ?_)
  rw [codec_empty_enc]
  exact FourWay.State.memOf_word p.secParam rs

/-- **The `{0}` branch** of field `init`: `Sim.init`. -/
theorem zero_init_ppt : IsPPTOn (encPPTParam 2) encBits (fun p : PPTParam 2 =>
    (controllerCodec E sid p.secParam {0}).enc <$>
      ((Quantum.GlobalPort.routeAccess (controllerL E sid p.secParam)) p.secParam {0}).init) := by
  have hk : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by
    fun_prop
  refine FourWay.Sample.init_ppt_of_tape
    (fun p => ((Quantum.GlobalPort.routeAccess (controllerL E sid p.secParam)) p.secParam {0}).init)
    (fun p => (controllerCodec E sid p.secParam {0}).enc)
    (fun p => FourWay.Sample.simOf p.secParam)
    (fun p => by rw [zero_init_eq])
    (fun x => x.2 ++ word (simRestCode x.1.secParam) (simRestDefault.val x.1.secParam))
    (bitsAppend (snd _ _) (simRestDefault.ppt.comp (hk.comp (fst _ _))))
    (fun p t => ?_)
  rw [codec_zero_enc, simOf_word]

/-- **The `{1}` branch** of field `init`: `Sim.init`. -/
theorem one_init_ppt : IsPPTOn (encPPTParam 2) encBits (fun p : PPTParam 2 =>
    (controllerCodec E sid p.secParam {1}).enc <$>
      ((Quantum.GlobalPort.routeAccess (controllerL E sid p.secParam)) p.secParam {1}).init) := by
  have hk : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by
    fun_prop
  refine FourWay.Sample.init_ppt_of_tape
    (fun p => ((Quantum.GlobalPort.routeAccess (controllerL E sid p.secParam)) p.secParam {1}).init)
    (fun p => (controllerCodec E sid p.secParam {1}).enc)
    (fun p => FourWay.Sample.simOf p.secParam)
    (fun p => by rw [one_init_eq])
    (fun x => x.2 ++ word (simRestCode x.1.secParam) (simRestDefault.val x.1.secParam))
    (bitsAppend (snd _ _) (simRestDefault.ppt.comp (hk.comp (fst _ _))))
    (fun p t => ?_)
  rw [codec_one_enc, simOf_word]
/-! ## Field `init` -/

/-- **X3i: field `init`** of `ControllerCertL` with codec `controllerCodec E sid`, by
`finite_cases` on the corruption set. -/
theorem controller_init_ppt : IsPPTOn (encPPTParam 2) encBits (fun p : PPTParam 2 =>
    (controllerCodec E sid p.secParam p.corrupted).enc <$>
      ((Quantum.GlobalPort.routeAccess (controllerL E sid p.secParam)) p.secParam
        p.corrupted).init) := by
  have cases : ∀ C : Finset (Fin 2), C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ := by decide
  have hc (C : Finset (Fin 2)) : IsPPTOn (encPPTParam 2) encBits (fun p : PPTParam 2 =>
      (controllerCodec E sid p.secParam C).enc <$>
        ((Quantum.GlobalPort.routeAccess (controllerL E sid p.secParam)) p.secParam C).init) := by
    rcases cases C with rfl | rfl | rfl | rfl
    · exact passive_init_ppt E sid
    · exact zero_init_ppt E sid
    · exact one_init_ppt E sid
    · exact full_init_ppt E sid
  have htag : ComputableInPolyTime (fun p : PPTParam 2 => p.corrupted) (encPPTParam 2)
      (encFinite (Finset (Fin 2))) := by fun_prop
  -- `finite_cases` through the oracle form, as the binary `SimQPT.four_ppt`.
  exact (IsOraclePPTOn.finite_cases (tag := fun p : PPTParam 2 => p.corrupted)
    (branch := fun C p => ProbOracleComp.sample ((controllerCodec E sid p.secParam C).enc <$>
      ((Quantum.GlobalPort.routeAccess (controllerL E sid p.secParam)) p.secParam C).init))
    htag (fun C => (hc C).isOraclePPTOn (Operation := Empty))).isPPTOn

end QromOT.BatchOT.Grouped.Lattice.Certified

namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational Cslib.Probability
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape Certified
open Turing.MultiTapeTM

variable {Sid : Type} [Global.Session Sid] (sid : Sid)

/-- **X3i at the concrete encoding**: the `init` field of `controller_certificateL` with codec
`controllerCodec encoding sid`. -/
theorem controller_initL : IsPPTOn (encPPTParam 2) encBits (fun p : PPTParam 2 =>
    (controllerCodec (encoding (Sid := Sid)) sid p.secParam p.corrupted).enc <$>
      ((Quantum.GlobalPort.routeAccess (controllerL (encoding (Sid := Sid)) sid p.secParam))
        p.secParam p.corrupted).init) :=
  controller_init_ppt encoding sid

end QromOT.BatchOT.Grouped.Lattice.FourWay
