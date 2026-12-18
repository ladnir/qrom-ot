import QromOT.Grouped.Certified.Sender.AssemblyAux.Common
import QromOT.Grouped.Certified.Assembly.Caps

/-! # X4f/X5f: the port facts at the concrete four-way instance

`slotPorts_four_way`: `SlotPorts` holds at `encoding`, `setupPort`, `partyPort`, `rawReal`,
`routedReal` for every control presentation whose replies are polynomially capped (the
hypotheses `hcap`, `control` of the public theorem):

* normalizations and lend cards: `Wire.party_norm`, `setup_norm`, `Wire.party_card`,
  `setup_card`;
* reply caps: `exports_fit`, `imports_fit` under `Wire.replyCap k + cap k` (`commonCap_poly`);
* `writes`: a programming request word of `setupPort` is the framed origin followed by
  `encList (setupEntry k) w`, which has at least one bit per entry (`length_le_length_encList`).
-/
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

variable {Sid : Type} [Global.Session Sid] (sid : Sid)

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- **The port facts of the slot assemblies hold at the concrete four-way instance.** -/
theorem slotPorts_four_way {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k) :
    SlotPorts encoding sid setupPort (LA := LA) external partyPort rawReal routedReal where
  normP := Wire.party_norm
  normG := setup_norm
  cardP := Wire.party_card
  cardG := setup_card
  caps := ⟨fun k => Wire.replyCap k + cap k, commonCap_poly hcap, exports_fit sid external control,
    imports_fit sid external⟩
  writes k c w := by
    rw [setupPort_request_program, List.length_append]
    exact (Cslib.Encoding.length_le_length_encList _ w).trans (Nat.le_add_left _ _)

end QromOT.BatchOT.Grouped.Lattice.FourWay
