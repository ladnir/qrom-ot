import QromOT.Grouped.Certified.Controller.TypedAux.Call

/-! # X3t: the routed elementary controller in the simulated branches

`ctrlMachine sid k C` is the controller machine of `Shape.Encoding.controller` and
`routeLower sid k C M` the routing access of its elementary version: the routed machine of
`controllerL encoding sid k` at `C` is `routeLower sid k C (ctrlMachine sid k C)` by `rfl`
(`routeAccess_eq`).

* `ctrlMachine_empty`: at `C = ∅` the machine is `serve … Sim.honest` (`rfl`);
* `ctrlMachine_single`: for `C ≠ univ, ∅` it is `serve … (Sim.single C)` (a propositional
  equality, the `if` on `C` does not reduce for an open `C`);
* `run_of_eq`: an activation transported along an equality of machines;
* the codec `controllerCodec encoding sid` at `∅` is `wordCodec memoryCode` (`codec_empty_enc`,
  `codec_empty_decode`) and at a simulated `C` it is `wordCodec simMemoryCode` after the state
  cast (`codec_single_enc`, `codec_single_decode`).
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
open Turing.MultiTapeTM DepWordInterface
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord)
open SimState (simMemoryCode)

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

/-- The controller machine of `Shape.Encoding.controller` at `(k, C)`. -/
abbrev ctrlMachine (k : ℕ) (C : Finset (Fin 2)) :=
  ((encoding (Sid := Sid) k).controller sid (enc k) (key k)).machine k C

/-- The routing access of the elementary version of a controller machine. -/
def routeLower (k : ℕ) (C : Finset (Fin 2)) (M : type_of% (ctrlMachine sid k C)) :
    type_of% ((Quantum.GlobalPort.routeAccess (controllerL (encoding (Sid := Sid)) sid k)).machine
      k C) where
  State := M.State
  init := M.init
  handle q s := ProbOracleComp.simulate
    (Quantum.GlobalPort.stamp
      (Cslib.Crypto.Protocols.UC.GlobalPort.access (ProgrammableRO.held sid 2)
        ProgrammableRO.Position.party C))
    (ProbOracleComp.simulate
      (QromOT.BatchOT.Global.CertifiedSimLower.replace QromOT.BatchOT.Global.BasisGates.load)
      ((M.handle q).run s))

theorem routeAccess_eq (k : ℕ) (C : Finset (Fin 2)) :
    (Quantum.GlobalPort.routeAccess (controllerL (encoding (Sid := Sid)) sid k)).machine k C =
      routeLower sid k C (ctrlMachine sid k C) := rfl

/-- The simulated machine at a corruption set `C` other than `∅`, `univ`. -/
abbrev singleMachine (k : ℕ) (C : Finset (Fin 2)) : type_of% (ctrlMachine sid k C) :=
  (encoding (Sid := Sid) k).serve sid C (Sim.init (enc k) (key k) (shape k)) (Sim.single C)

theorem ctrlMachine_single (k : ℕ) (C : Finset (Fin 2)) (hu : C ≠ Finset.univ) (h0 : C ≠ ∅) :
    ctrlMachine sid k C = singleMachine sid k C := by
  unfold ctrlMachine Shape.Encoding.controller
  dsimp only
  rw [if_neg hu, if_neg h0]

/-- An activation transported along an equality of machines. -/
theorem run_of_eq {O ιI ιE : Type} {LI I : ιI → Type} {LE E : ιE → Type}
    {M N : QMachine O LI I LE E} (h : M = N) (q : ιE) (st : M.State) :
    (M.handle q).run st =
      (fun r => (r.1, cast (congrArg QMachine.State h).symm r.2)) <$>
        (N.handle q).run (cast (congrArg QMachine.State h) st) := by
  subst h
  simp

/-- The routed machine at a simulated corruption set. -/
theorem machine_single (k : ℕ) (C : Finset (Fin 2)) (hu : C ≠ Finset.univ) (h0 : C ≠ ∅) :
    (Quantum.GlobalPort.routeAccess (controllerL (encoding (Sid := Sid)) sid k)).machine k C =
      routeLower sid k C (singleMachine sid k C) := by
  rw [routeAccess_eq, ctrlMachine_single sid k C hu h0]

/-- The state type of the routed machine at a simulated corruption set. -/
theorem state_single (k : ℕ) (C : Finset (Fin 2)) (hu : C ≠ Finset.univ) (h0 : C ≠ ∅) :
    ((Quantum.GlobalPort.routeAccess (controllerL (encoding (Sid := Sid)) sid k)).machine k C).State =
      Sim.Memory (shape k) :=
  congrArg QMachine.State (machine_single sid k C hu h0)

/-! ## The codec at `∅` and at a simulated `C` -/

private theorem word_transfer {X Y : Type} (c : BitCode X) (e : Y ≃ X) (y : Y) :
    word (c.transfer e) y = word c (e y) := rfl

private theorem readWord_transfer {X Y : Type} (c : BitCode X) (e : Y ≃ X) (f : Y)
    (w : List Bool) : readWord (c.transfer e) f w = e.symm (readWord c (e f) w) := by
  unfold readWord
  change (if h : w.length = c.width then _ else f) = _
  split
  · change ((c.dec _).map e.symm).getD f = _
    conv_lhs => rw [← e.symm_apply_apply f]
    rw [Option.getD_map]
    rfl
  · simp

private theorem equiv_cast_symm_apply {X Y : Type} (h : X = Y) (y : Y) :
    (Equiv.cast h).symm y = cast h.symm y := rfl

theorem empty_ne_univ : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide

theorem codec_empty_enc (k : ℕ) (st : (shape k).Memory) :
    (controllerCodec (encoding (Sid := Sid)) sid k ∅).enc st = word (State.memoryCode k) st := by
  rw [controllerCodec_enc, codeAt, word_transfer]
  unfold stateCodeAt
  rw [dif_neg empty_ne_univ, dif_pos rfl, word_transfer]
  simp only [Equiv.cast_apply, cast_cast, cast_eq]

theorem codec_empty_decode (k : ℕ) (w : List Bool) :
    (controllerCodec (encoding (Sid := Sid)) sid k ∅).decode w =
      readWord (State.memoryCode k) (State.memoryDefault.val k) w := by
  rw [controllerCodec_decode, codeAt, readWord_transfer, controllerDefault]
  unfold stateCodeAt stateDefaultAt
  rw [dif_neg empty_ne_univ, dif_pos rfl, dif_neg empty_ne_univ, dif_pos rfl, readWord_transfer]
  simp only [Equiv.cast_apply, equiv_cast_symm_apply, cast_cast, cast_eq]

theorem stateCodeAt_single (k : ℕ) (C : Finset (Fin 2)) (hu : C ≠ Finset.univ) (h0 : C ≠ ∅) :
    stateCodeAt k C = (simMemoryCode k).transfer
      (Equiv.cast (by simp [ControllerState, hu, h0])) := by
  unfold stateCodeAt
  rw [dif_neg hu, dif_neg h0]

theorem stateDefaultAt_single (k : ℕ) (C : Finset (Fin 2)) (hu : C ≠ Finset.univ) (h0 : C ≠ ∅) :
    stateDefaultAt k C = cast (by simp [ControllerState, hu, h0]) (simMemoryCodeX3.dflt.val k) := by
  unfold stateDefaultAt
  rw [dif_neg hu, dif_neg h0]

theorem codec_single_enc (k : ℕ) (C : Finset (Fin 2)) (hu : C ≠ Finset.univ) (h0 : C ≠ ∅)
    (m : Sim.Memory (shape k)) :
    (controllerCodec (encoding (Sid := Sid)) sid k C).enc
      (cast (state_single sid k C hu h0).symm m) = word (simMemoryCode k) m := by
  rw [controllerCodec_enc, codeAt, word_transfer, stateCodeAt_single k C hu h0, word_transfer]
  simp only [Equiv.cast_apply, cast_cast, cast_eq]

theorem codec_single_decode (k : ℕ) (C : Finset (Fin 2)) (hu : C ≠ Finset.univ) (h0 : C ≠ ∅)
    (w : List Bool) :
    cast (state_single sid k C hu h0)
        ((controllerCodec (encoding (Sid := Sid)) sid k C).decode w) =
      readWord (simMemoryCode k) (simMemoryCodeX3.dflt.val k) w := by
  rw [controllerCodec_decode, codeAt, readWord_transfer, stateCodeAt_single k C hu h0,
    readWord_transfer, controllerDefault, stateDefaultAt_single k C hu h0]
  simp only [Equiv.cast_apply, equiv_cast_symm_apply, cast_cast, cast_eq]

end QromOT.BatchOT.Grouped.Lattice.FourWay
