import QromOT.Grouped.Certified.Compile.Core
import QromOT.Grouped.Certified.Lowered
import QromOT.Grouped.Certified.Instance.Setup
import QromOT.Grouped.Certified.Instance.Party

/-! # X2t: the typed coherent read of the honest machine and its lowering

`honestTyped sid (p, a) x` is the read of address `x` at origin `a` as the lowered honest machine
`realL` performs it inside a network activation, lowered as `qWordHandleDep` lowers it: the
scratch-register frame, no lent wires, replies cut at `p.replyBound`
(`FOUR-WAY-PLAN3.md` §4.2, interface `audit/a3/HonestIface.lean`).

`honest_lower`: for every fetcher whose typed reads are `honestTyped sid`, a lowered network
activation of `realL` is the interpretation of the grouped code `network` under the fetcher at
`(p, active q)`. Lowering and the two device rewrites are substitutions
(`ProbOracleComp.simulate`), so this is associativity of substitution (`simulate_simulate`).
The fetcher is an argument: its `run`, `ppt`, `exact` (X2r) need D0b, its `typed` does not.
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
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

/-- X2t: the typed coherent read of the lowered honest machine, as `qWordHandleDep` runs it in a
network activation (frame of the scratch register, no lent wires, replies cut at `replyBound`). -/
def honestTyped (a : PPTParam 2 × Fin 2) (x : (shape a.1.secParam).Address) :
    FunctionOracleComp (DeviceOperation ⊕ (setupPort (Sid := Sid)).words.Channel)
      ((shape a.1.secParam).Value x) :=
  qLowerWith ((setupPort (Sid := Sid)).words.atParam a.1.secParam)
    ((setupPort (Sid := Sid)).lend a.1.secParam)
    (WirePos.frame (Fin.valEmbedding : (encoding (Sid := Sid) a.1.secParam).Scratch ↪ ℕ) 0
      (Equiv.equivOfIsEmpty Empty (Fin 0))) a.1.replyBound
    (ProbOracleComp.simulate (Quantum.GlobalPort.component _)
      (ProbOracleComp.simulate
        (QromOT.BatchOT.Global.CertifiedSimLower.replace QromOT.BatchOT.Global.BasisGates.load)
        ((encoding (Sid := Sid) a.1.secParam).read sid a.2 x)))

/-- The fetcher type of the honest coherent reads (index `(p, origin)`, parameter `p.secParam`). -/
abbrev HonestFetcher (Sid : Type) [Global.Session Sid] [DecidableEq Sid] :=
  Fetcher (DeviceOperation ⊕ (setupPort (Sid := Sid)).words.Channel)
    (encProd (encPPTParam 2) (encFinite (Fin 2))) (fun a : PPTParam 2 × Fin 2 => a.1.secParam)

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- X2t, fetcher-free form: a lowered network activation of `realL` substitutes `honestTyped` for
the reads of `network`. -/
theorem honest_lower_typed (p : PPTParam 2) (q : (shape p.secParam).Schedule)
    (st : (shape p.secParam).Memory) :
    qLowerWith ((setupPort (Sid := Sid)).words.atParam p.secParam)
      ((setupPort (Sid := Sid)).lend p.secParam)
      (WirePos.frame (Fin.valEmbedding : (encoding (Sid := Sid) p.secParam).Scratch ↪ ℕ) 0
        (Equiv.equivOfIsEmpty Empty (Fin 0))) p.replyBound
      (((Quantum.GlobalPort.bindTarget
        ((realL encoding sid setupPort (LA := LA) external partyPort).protocol p.secParam)
        p.secParam p.corrupted).handle (.inr q)).run st) =
    ProbOracleComp.simulate (honestTyped sid (p, active q)) (network p.corrupted q st) := by
  rw [realL_net]
  unfold honestTyped qLowerWith
  simp only [ProbOracleComp.simulate_simulate]

/-- **X2t** (`honest_lower`): for every fetcher whose typed reads are `honestTyped sid`, a lowered
network activation of `realL` is the interpretation of `network` at the active origin. -/
theorem honest_lower (F : HonestFetcher Sid) (hF : F.typed = honestTyped sid)
    (p : PPTParam 2) (q : (shape p.secParam).Schedule) (st : (shape p.secParam).Memory) :
    qLowerWith ((setupPort (Sid := Sid)).words.atParam p.secParam)
      ((setupPort (Sid := Sid)).lend p.secParam)
      (WirePos.frame (Fin.valEmbedding : (encoding (Sid := Sid) p.secParam).Scratch ↪ ℕ) 0
        (Equiv.equivOfIsEmpty Empty (Fin 0))) p.replyBound
      (((Quantum.GlobalPort.bindTarget
        ((realL encoding sid setupPort (LA := LA) external partyPort).protocol p.secParam)
        p.secParam p.corrupted).handle (.inr q)).run st) =
    F.interp (p, active q) (network p.corrupted q st) := by
  rw [honest_lower_typed, Fetcher.interp, hF]

end QromOT.BatchOT.Grouped.Lattice.FourWay
