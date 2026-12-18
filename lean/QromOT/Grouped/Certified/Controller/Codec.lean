import QromOT.Grouped.Certified.Lowered
import QromOT.Grouped.Certified.Controller.State
import QromOT.Grouped.Certified.Codes.Encoding
import QromOT.Efficiency.Honest.State

/-! # X3s2: the per-corruption state codec of the elementary controller

The elementary controller `controllerL E sid k` (`Lowered.lean`) has a different state type for
each corruption set (`Shape.Encoding.controller`, checked by `rfl`):

| `C`             | state                  | code (X3s1/X2s)              | default            |
|-----------------|------------------------|------------------------------|--------------------|
| `univ`          | `Encoding.Mail`        | `SimState.mailCode`          | `(none, none)`     |
| `∅`             | `(shape k).Memory`     | `State.memoryCode`           | `memoryDefault`    |
| `{0}`, `{1}`    | `Sim.Memory (shape k)` | `SimState.simMemoryCode`     | `simMemoryDefault` |

* `ControllerState k C`, `controller_state_eq`: the state type by cases on `C`;
* `stateCodeAt k C`, `stateDefaultAt k C`: the code and default on `ControllerState k C` (a
  `dite` on `C`, as `SimQPT.codeAt`), `stateWidth k C` its width;
* `codeAt E sid k C`: the code of the actual machine state, `transfer (Equiv.cast …)`;
* **`controllerCodec E sid`** (transparent `def`): `wordCodec (codeAt …) (default …)`;
* `codec_width`: every encoded state has length `stateWidth k C`; `stateWidth_ppt`,
  `stateWidth_poly`: the width is polynomial time / polynomially bounded in the parameter;
* `controllerCodec_bounded` (general `E`) and `FourWay.controllerCodec_boundedL` (at `encoding`):
  the exact body of `controller_boundedL` with the certificate's codec replaced by
  `controllerCodec`.

The per-branch handler shape consumed by X3f (`ControllerStep`, `ControllerBranchPPT`,
`controller_handle_from_cases`) is at the end of this file.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational Cslib.Probability
open Turing.MultiTapeTM
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord)
open FourWay.SimState (mailCode simMemoryCode)

/-! ## State types by corruption -/

/-- The state type of the elementary controller at corruption set `C`. -/
abbrev ControllerState (k : ℕ) (C : Finset (Fin 2)) : Type :=
  if C = Finset.univ then Encoding.Mail (shape k)
  else if C = ∅ then (shape k).Memory
  else Sim.Memory (shape k)

variable {Sid : Type}
  (E : ∀ k, (shape k).Encoding Sid) (sid : Sid)

theorem controller_state_eq (k : ℕ) (C : Finset (Fin 2)) :
    ((Quantum.GlobalPort.routeAccess (controllerL E sid k)) k C).State = ControllerState k C := by
  change (((E k).controller sid (enc k) (key k)).machine k C).State = _
  unfold Shape.Encoding.controller ControllerState
  by_cases hu : C = Finset.univ
  · simp only [hu, ite_true]
  by_cases h₀ : C = ∅
  · simp only [h₀, ite_true]
    rfl
  · simp only [hu, h₀, ite_false]
    rfl

/-! ## Codes on `ControllerState` -/

/-- The code of `ControllerState k C`. -/
def stateCodeAt (k : ℕ) (C : Finset (Fin 2)) : BitCode (ControllerState k C) :=
  if hu : C = Finset.univ then (mailCode k).transfer (Equiv.cast (by simp [ControllerState, hu]))
  else if h₀ : C = ∅ then
    (FourWay.State.memoryCode k).transfer (Equiv.cast (by simp [ControllerState, h₀]))
  else (simMemoryCode k).transfer (Equiv.cast (by simp [ControllerState, hu, h₀]))

/-- The default (fallback) state of `ControllerState k C`. -/
def stateDefaultAt (k : ℕ) (C : Finset (Fin 2)) : ControllerState k C :=
  if hu : C = Finset.univ then cast (by simp [ControllerState, hu]) (mailCodeX3.dflt.val k)
  else if h₀ : C = ∅ then
    cast (by simp [ControllerState, h₀]) (FourWay.State.memoryDefault.val k)
  else cast (by simp [ControllerState, hu, h₀]) (simMemoryCodeX3.dflt.val k)

/-- The state width at `(k, C)`. -/
def stateWidth (k : ℕ) (C : Finset (Fin 2)) : ℕ :=
  if C = Finset.univ then (mailCode k).width
  else if C = ∅ then (FourWay.State.memoryCode k).width
  else (simMemoryCode k).width

theorem stateCodeAt_width (k : ℕ) (C : Finset (Fin 2)) :
    (stateCodeAt k C).width = stateWidth k C := by
  unfold stateCodeAt stateWidth
  split_ifs <;> rfl

/-! ## The codec of the machine states -/

/-- **The state code** of the elementary controller at `(k, C)`. -/
def codeAt (k : ℕ) (C : Finset (Fin 2)) :
    BitCode ((Quantum.GlobalPort.routeAccess (controllerL E sid k)) k C).State :=
  (stateCodeAt k C).transfer (Equiv.cast (controller_state_eq E sid k C))

/-- The default machine state at `(k, C)`. -/
def controllerDefault (k : ℕ) (C : Finset (Fin 2)) :
    ((Quantum.GlobalPort.routeAccess (controllerL E sid k)) k C).State :=
  cast (controller_state_eq E sid k C).symm (stateDefaultAt k C)

theorem codeAt_width (k : ℕ) (C : Finset (Fin 2)) :
    (codeAt E sid k C).width = stateWidth k C :=
  stateCodeAt_width k C

/-- **The controller codec** (field `codec` of `controller_certificateL`; a transparent `def`,
unfolded by `controller_boundedL`). -/
def controllerCodec : DepQStateCodec (fun k C =>
    (Quantum.GlobalPort.routeAccess (controllerL E sid k)) k C) :=
  fun k C => QromOT.BatchOT.Global.HonestQPTState.wordCodec (codeAt E sid k C)
    (controllerDefault E sid k C)

theorem controllerCodec_enc (k : ℕ) (C : Finset (Fin 2))
    (st : ((Quantum.GlobalPort.routeAccess (controllerL E sid k)) k C).State) :
    (controllerCodec E sid k C).enc st = word (codeAt E sid k C) st := rfl

theorem controllerCodec_decode (k : ℕ) (C : Finset (Fin 2)) (w : List Bool) :
    (controllerCodec E sid k C).decode w =
      readWord (codeAt E sid k C) (controllerDefault E sid k C) w := rfl

/-- **Fixed width**: every encoded state has length `stateWidth k C`. -/
theorem codec_width (k : ℕ) (C : Finset (Fin 2))
    (st : ((Quantum.GlobalPort.routeAccess (controllerL E sid k)) k C).State) :
    ((controllerCodec E sid k C).enc st).length = stateWidth k C := by
  rw [← codeAt_width E sid k C]
  exact QromOT.BatchOT.Global.HonestQPTState.wordCodec_width _ _ _

/-! ## The width is polynomial -/

theorem stateWidth_ppt : ComputableInPolyTime
    (fun p : PPTParam 2 => stateWidth p.secParam p.corrupted) (encPPTParam 2) encUnary := by
  have hk : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by
    fun_prop
  have hc : ComputableInPolyTime (fun p : PPTParam 2 => p.corrupted) (encPPTParam 2)
      (encFinite (Finset (Fin 2))) := by fun_prop
  have hw (C : Finset (Fin 2)) : ComputableInPolyTime
      (fun p : PPTParam 2 => stateWidth p.secParam C) (encPPTParam 2) encUnary := by
    unfold stateWidth
    by_cases hu : C = Finset.univ
    · simp only [hu, ite_true]
      exact mailCodeX3.width.comp hk
    by_cases h₀ : C = ∅
    · simp only [h₀, ite_true]
      exact FourWay.State.width_memoryCode.comp hk
    · simp only [hu, h₀, ite_false]
      exact simMemoryCodeX3.width.comp hk
  exact ComputableInPolyTime.finite_cases hc hw

/-- **Width bound**: the state width is polynomially bounded in the encoded parameter. -/
theorem stateWidth_poly : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
    (fun p => stateWidth p.secParam p.corrupted) :=
  stateWidth_ppt.polyBounded

/-- **The bound of `controller_boundedL`** for `controllerCodec` (any encoding `E`). -/
theorem controllerCodec_bounded : ∃ size : PPTParam 2 → ℕ,
    PolyBounded (fun p => (encPPTParam 2 p).length) size ∧
    ∀ (p : PPTParam 2) (st : ((Quantum.GlobalPort.routeAccess
        (controllerL E sid p.secParam)) p.secParam p.corrupted).State),
      ((controllerCodec E sid p.secParam p.corrupted).enc st).length ≤ size p :=
  ⟨fun p => stateWidth p.secParam p.corrupted, stateWidth_poly,
    fun p st => (codec_width E sid p.secParam p.corrupted st).le⟩

/-! ## The handler shape consumed by X3f

`ControllerStep … own` is the word activation `qWordHandleDep` of `ControllerCertL` (field
`handle`) with codec `controllerCodec`. Each branch package (X3h0 `∅`, X3h2 `{0}`, X3h1 `{1}`,
X3m `univ`) proves `ControllerBranchPPT … own C`: the activation with the corruption set of
the parameter overwritten by the fixed `C`. `controller_handle_from_cases` glues the four by
`finite_cases` on `x.1.corrupted` (as the binary `explicit_handle_from_cases`). -/

section Handler

variable (port : SetupPort E)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  (party : PartyPort) (raw : RawPort realNetwork) (iraw : RawPort idealNetwork)
  (rwords : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (shape k).Schedule)
    (RoutedNetR (OTOutput (batch k).Output) (Option (shape k).Message))))
  (iwords : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (Sim.Back (shape k)))
    (RoutedNetR (OTOutput (batch k).Output) Sim.Reply)))
  (own : ∀ k, WirePos ((E k).Scratch))

/-- The word activation of the controller certificate (field `handle` of `ControllerCertL`
with `codec := controllerCodec E sid`). -/
abbrev ControllerStep :=
  qWordHandleDep (fun k C => (Quantum.GlobalPort.routeAccess (controllerL E sid k)) k C)
    ((idealRouted (LA := LA) external party iraw iwords).words.sum port.words)
    (realRouted (LA := LA) external party raw rwords).words
    (DepWordInterface.lendSum (idealRouted (LA := LA) external party iraw iwords).lend port.lend)
    (realRouted (LA := LA) external party raw rwords).lend own (controllerCodec E sid)

/-- **The branch obligation** at a fixed corruption set `C`. -/
abbrev ControllerBranchPPT (C : Finset (Fin 2)) :=
  IsOraclePPTOn
    (encHandlerCall (encPPTParam 2)
      (encFinite (realRouted (LA := LA) external party raw rwords).words.Channel) encBits)
    (encProd encBits encBits)
    (fun x => ControllerStep E sid port external party raw iraw rwords iwords own
      { x.1 with corrupted := C } x.2.1 x.2.2)

/-- **Field `handle`** of the controller certificate from the four branches. -/
theorem controller_handle_from_cases
    (passive : ControllerBranchPPT E sid port external party raw iraw rwords iwords own ∅)
    (sender : ControllerBranchPPT E sid port external party raw iraw rwords iwords own {0})
    (receiver : ControllerBranchPPT E sid port external party raw iraw rwords iwords own {1})
    (full : ControllerBranchPPT E sid port external party raw iraw rwords iwords own
      Finset.univ) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2)
        (encFinite (realRouted (LA := LA) external party raw rwords).words.Channel) encBits)
      (encProd encBits encBits)
      (fun x => ControllerStep E sid port external party raw iraw rwords iwords own
        x.1 x.2.1 x.2.2) := by
  have cases : ∀ C : Finset (Fin 2), C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ := by decide
  have hc (C : Finset (Fin 2)) :
      ControllerBranchPPT E sid port external party raw iraw rwords iwords own C := by
    rcases cases C with rfl | rfl | rfl | rfl
    · exact passive
    · exact sender
    · exact receiver
    · exact full
  have htag : ComputableInPolyTime
      (fun x : PPTParam 2 × ((realRouted (LA := LA) external party raw rwords).words.Channel ×
        List Bool) × List Bool => x.1.corrupted)
      (encHandlerCall (encPPTParam 2)
        (encFinite (realRouted (LA := LA) external party raw rwords).words.Channel) encBits)
      (encFinite (Finset (Fin 2))) := by
    unfold encHandlerCall
    fun_prop
  refine (IsOraclePPTOn.finite_cases htag hc).of_eq ?_
  rintro ⟨⟨k, cap, C⟩, q, s⟩
  rfl

end Handler

end QromOT.BatchOT.Grouped.Lattice.Certified

namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape Certified
open Turing.MultiTapeTM

variable {Sid : Type} [Global.Session Sid] (sid : Sid)

/-- **The body of `controller_boundedL`** at the concrete encoding, with
`(controller_certificateL sid external).codec` replaced by `controllerCodec encoding sid`. -/
theorem controllerCodec_boundedL : ∃ size : PPTParam 2 → ℕ,
    PolyBounded (fun p => (encPPTParam 2 p).length) size ∧
    ∀ (p : PPTParam 2) (st : ((Quantum.GlobalPort.routeAccess
        (controllerL (encoding (Sid := Sid)) sid p.secParam)) p.secParam p.corrupted).State),
      ((controllerCodec (encoding (Sid := Sid)) sid p.secParam p.corrupted).enc st).length ≤
        size p :=
  controllerCodec_bounded encoding sid

end QromOT.BatchOT.Grouped.Lattice.FourWay
