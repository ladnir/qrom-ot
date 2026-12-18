import QromOT.Grouped.Certified.Close
import QromOT.Grouped.Certified.Slots
import QromOT.Grouped.Certified.Instance.Setup
import QromOT.Grouped.Certified.Instance.Party
import QromOT.Grouped.Certified.Instance.RealNet
import QromOT.Grouped.Certified.Instance.IdealNet
import QromOT.Grouped.Certified.Honest.Main
import QromOT.Grouped.Certified.Controller.Main
import QromOT.Grouped.Certified.Assembly.Caps

/-! # Four-way public theorems (F: final assembly)

`gaussian_global_four_way_ot` is `emulates_of_testsL` at the concrete encoding and ports, with
the honest certificate (`honest_certificateL`), the controller certificate and its state bound
(`controller_certificateL`, `controller_boundedL`), the slot reductions (`slots_reduce`, at the
concrete instance with the control cap `hcap`, `control`; its leaves reduce to the machine
obligations `sender_machine` and `honest_machine`), the
port facts (`setup_*`, `Wire.party_*`) and the reply caps of `Assembly/Caps.lean`.

Both theorems are about the elementary real family `realL` (`Lowered.lean`), exactly as the
binary theorem is about `CertifiedRealExec.lowerProtocol`: `realL` is `lowerProtocol` of
`(encoding k).real`, in which every constant-XOR load is replaced by single-wire X flips, and
its execution law equals that of `real` (`run_realL`); the simulator is built from the lowered
controller and has the same execution law as `simulator` (`run_simulatorL`). The unlowered
`real` admits no QPT certificate, since its reads apply a wide constant-XOR gate.
`regev_realizes_four_way_ot_real` states the emulation for `real` itself, from `run_realL`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- General control interface with polynomial reply bound. The real family is the elementary
`realL` (`lowerProtocol` of `(encoding k).real`), whose execution law equals that of `real`
(`run_realL`). -/
theorem gaussian_global_four_way_ot
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise) :
    Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
        ((realL encoding sid setupPort (LA := LA) external partyPort).protocol k) k C)
      (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words) (setupPort (Sid := Sid)).lend
      (DepWordInterface.lendSum partyPort.lend rawReal.lend)) ∧
    Computational.Global.EmulatesOn (setup encoding sid setupPort)
      (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal)
      (target encoding sid setupPort (LA := LA) external partyPort rawIdeal routedIdeal)
      (realL encoding sid setupPort (LA := LA) external partyPort)
      (ideal encoding sid setupPort (LA := LA) external partyPort) := by
  refine ⟨honest_certificateL sid external, ?_⟩
  obtain ⟨size, hsize, bounded⟩ := controller_boundedL sid external
  obtain ⟨capP, fitsP⟩ := routed_fit (Sid := Sid) external
  exact emulates_of_testsL encoding sid setupPort external partyPort rawReal rawIdeal routedReal
    routedIdeal hard Wire.party_norm setup_norm Wire.party_card setup_card (commonCap_poly hcap)
    (exports_fit sid external control) (imports_fit sid external)
    (controller_certificateL sid external) setup_cardCost capP fitsP size hsize bounded
    (fun A hA C Z hZ z hz i =>
      slots_reduce sid external hcap control A hA C Z hZ z hz i)

open Global.RegevInstance (ControlLend control) in
/-- Public theorem on the same concrete control interface as the binary theorem. As there, the
certified and emulating real family is the lowered protocol `realL` (`lowerProtocol` of
`(encoding k).real`), with the same execution law as `real` (`run_realL`). -/
theorem _root_.QromOT.regev_realizes_four_way_ot
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise) :
    Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
        ((realL encoding sid setupPort (LA := ControlLend) control partyPort).protocol k) k C)
      (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words) (setupPort (Sid := Sid)).lend
      (DepWordInterface.lendSum partyPort.lend rawReal.lend)) ∧
    Computational.Global.EmulatesOn (setup encoding sid setupPort)
      (source encoding sid setupPort (LA := ControlLend) control partyPort rawReal routedReal)
      (target encoding sid setupPort (LA := ControlLend) control partyPort rawIdeal routedIdeal)
      (realL encoding sid setupPort (LA := ControlLend) control partyPort)
      (ideal encoding sid setupPort (LA := ControlLend) control partyPort) :=
  gaussian_global_four_way_ot sid (LA := ControlLend) control n_ppt.polynomiallyBounded
    (fun _ _ _ => le_of_eq List.length_ofFn) hard

open Global.RegevInstance (ControlLend control) in
/-- The emulation of `regev_realizes_four_way_ot` for the original, unlowered real family
`real`: `realL` and `real` have the same execution law (`run_realL`). The QPT certificate is
only for `realL`, since the reads of `real` apply a wide constant-XOR gate. -/
theorem _root_.QromOT.regev_realizes_four_way_ot_real
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise) :
    Computational.Global.EmulatesOn (setup encoding sid setupPort)
      (source encoding sid setupPort (LA := ControlLend) control partyPort rawReal routedReal)
      (target encoding sid setupPort (LA := ControlLend) control partyPort rawIdeal routedIdeal)
      (Certified.real encoding sid setupPort (LA := ControlLend) control partyPort)
      (ideal encoding sid setupPort (LA := ControlLend) control partyPort) := by
  intro A hA
  obtain ⟨S, h⟩ := (QromOT.regev_realizes_four_way_ot sid hard).2 A hA
  refine ⟨S, h.eligible, h.carry, fun C Z hZ => ?_⟩
  have e : Computational.Global.run (setup encoding sid setupPort)
        (Certified.real encoding sid setupPort (LA := ControlLend) control partyPort) A C Z =
      Computational.Global.run (setup encoding sid setupPort)
        (realL encoding sid setupPort (LA := ControlLend) control partyPort) A C Z := by
    funext k z
    exact (run_realL encoding sid setupPort control partyPort A C Z k z).symm
  rw [e]
  exact h.close C Z hZ

end QromOT.BatchOT.Grouped.Lattice.FourWay
