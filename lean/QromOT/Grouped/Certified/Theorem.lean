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

`gaussian_global_four_way_ot` is `emulates_of_tests` at the concrete encoding and ports, with
the honest certificate (`honest_certificate`), the controller certificate and its state bound
(`controller_certificate`, `controller_bounded`), the slot reductions (`slots_reduce`), the
port facts (`setup_*`, `Wire.party_*`) and the reply caps of `Assembly/Caps.lean`. -/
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

/-- General control interface with polynomial reply bound. -/
theorem gaussian_global_four_way_ot
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise) :
    Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
        ((real encoding sid setupPort (LA := LA) external partyPort).protocol k) k C)
      (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words) (setupPort (Sid := Sid)).lend
      (DepWordInterface.lendSum partyPort.lend rawReal.lend)) ∧
    Computational.Global.EmulatesOn (setup encoding sid setupPort)
      (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal)
      (target encoding sid setupPort (LA := LA) external partyPort rawIdeal routedIdeal)
      (real encoding sid setupPort (LA := LA) external partyPort)
      (ideal encoding sid setupPort (LA := LA) external partyPort) := by
  refine ⟨honest_certificate sid external, ?_⟩
  obtain ⟨size, hsize, bounded⟩ := controller_bounded sid external
  obtain ⟨capP, fitsP⟩ := routed_fit (Sid := Sid) external
  exact emulates_of_tests encoding sid setupPort external partyPort rawReal rawIdeal routedReal
    routedIdeal hard Wire.party_norm setup_norm Wire.party_card setup_card (commonCap_poly hcap)
    (exports_fit sid external control) (imports_fit sid external)
    (controller_certificate sid external) setup_cardCost capP fitsP size hsize bounded
    (fun A hA C Z hZ z hz i =>
      slots_reduce encoding sid setupPort external partyPort rawReal routedReal A hA C Z hZ z hz i)

open Global.RegevInstance (ControlLend control) in
/-- Public theorem on the same concrete control interface as the binary theorem. -/
theorem _root_.QromOT.regev_realizes_four_way_ot
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise) :
    Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
        ((real encoding sid setupPort (LA := ControlLend) control partyPort).protocol k) k C)
      (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words) (setupPort (Sid := Sid)).lend
      (DepWordInterface.lendSum partyPort.lend rawReal.lend)) ∧
    Computational.Global.EmulatesOn (setup encoding sid setupPort)
      (source encoding sid setupPort (LA := ControlLend) control partyPort rawReal routedReal)
      (target encoding sid setupPort (LA := ControlLend) control partyPort rawIdeal routedIdeal)
      (real encoding sid setupPort (LA := ControlLend) control partyPort)
      (ideal encoding sid setupPort (LA := ControlLend) control partyPort) :=
  gaussian_global_four_way_ot sid (LA := ControlLend) control n_ppt.polynomiallyBounded
    (fun _ _ _ => le_of_eq List.length_ofFn) hard

end QromOT.BatchOT.Grouped.Lattice.FourWay
