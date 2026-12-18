import QromOT.Grouped.Certified.Family
import QromOT.Grouped.Certified.Instance.Setup
import QromOT.Grouped.Certified.Instance.Party
import QromOT.Grouped.Certified.Instance.RealNet
import QromOT.Grouped.Certified.Instance.IdealNet

/-! # F: reply caps of the concrete four-way ports

The three reply caps consumed by `emulates_of_tests` at the concrete instance:

* `exports_fit`: replies of `exports` (party ⊕ control) ⊕ setup, under `replyCap k + cap k`;
* `imports_fit`: replies of `imports source` (party ⊕ routed real network) ⊕ setup, under the
  same cap;
* `routed_fit`: replies of the routed real network ⊕ setup, under one polynomial.

Party, raw and routed network replies are bounded by `Wire.replyCap`, setup replies by one bit
(`setup_reply_le`, and `1 ≤ Wire.replyCap k`), control replies by the hypothesis `control`.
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

/-- Setup replies fit under the common network cap. -/
theorem setup_reply_le_cap (k : ℕ) (q) (r) :
    ((setupPort (Sid := Sid)).words.reply k q r).length ≤ Wire.replyCap k :=
  (setup_reply_le k q r).trans (by unfold Wire.replyCap; omega)

/-- The common cap of `exports` and `imports` replies. -/
theorem commonCap_poly {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap) :
    PolynomiallyBounded (fun k => Wire.replyCap k + cap k) :=
  Wire.replyCap_poly.add hcap

/-- `fits`: replies of `exports` (party ⊕ control) ⊕ setup. -/
theorem exports_fit {cap : ℕ → ℕ}
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k) :
    ∀ k q r, ((Computational.Global.exports (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort)).reply k q r).length ≤ Wire.replyCap k + cap k := by
  intro k q r
  rcases q with (q | q) | q
  · exact (Wire.party_reply_le k q r).trans (Nat.le_add_right _ _)
  · exact (control k q r).trans (Nat.le_add_left _ _)
  · exact (setup_reply_le_cap k q r).trans (Nat.le_add_right _ _)

/-- `fitsI`: replies of `imports source` (party ⊕ routed real network) ⊕ setup. -/
theorem imports_fit {cap : ℕ → ℕ} :
    ∀ k q r, ((Computational.Global.imports (source encoding sid setupPort (LA := LA) external
      partyPort rawReal routedReal)).reply k q r).length ≤ Wire.replyCap k + cap k := by
  intro k q r
  rcases q with (q | q) | q
  · exact (Wire.party_reply_le k q r).trans (Nat.le_add_right _ _)
  · exact (Wire.routedReal_reply_le k q r).trans (Nat.le_add_right _ _)
  · exact (setup_reply_le_cap k q r).trans (Nat.le_add_right _ _)

/-- `fitsP`: replies of the routed real network ⊕ setup, under one polynomial. -/
theorem routed_fit : ∃ capP : Polynomial ℕ, ∀ k q r,
    (((realRouted (LA := LA) external partyPort rawReal routedReal).words.sum
      (setupPort (Sid := Sid)).words).reply k q r).length ≤ capP.eval k := by
  obtain ⟨b, hb⟩ := Wire.replyCap_poly.exists_polynomial_le
  refine ⟨b, fun k q r => le_trans ?_ (hb k).2⟩
  rcases q with q | q
  · exact Wire.routedReal_reply_le k q r
  · exact setup_reply_le_cap k q r

end QromOT.BatchOT.Grouped.Lattice.FourWay
