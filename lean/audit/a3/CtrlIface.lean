import QromOT.Grouped.Certified
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open Turing.MultiTapeTM DepWordInterface
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

abbrev CtrlState (k : ℕ) (C : Finset (Fin 2)) : Type :=
  ((Quantum.GlobalPort.routeAccess (controllerL (encoding (Sid := Sid)) sid k)) k C).State

/-- X3s2: the three state types (the codec is a `dite` on `C` transported along these). -/
theorem ctrlState_univ (k : ℕ) : CtrlState sid k Finset.univ = Mail (shape k) := sorry
theorem ctrlState_empty (k : ℕ) : CtrlState sid k ∅ = (shape k).Memory := sorry
theorem ctrlState_single (k : ℕ) (C : Finset (Fin 2)) (h1 : C ≠ Finset.univ) (h0 : C ≠ ∅) :
    CtrlState sid k C = Sim.Memory (shape k) := sorry

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- X3s2: the codec, a transparent `def` (X3f's bound unfolds it). -/
def ctrlCodec : DepQStateCodec (fun k C =>
    (Quantum.GlobalPort.routeAccess (controllerL (encoding (Sid := Sid)) sid k)) k C) := sorry

/-- X3s2: one fixed width per `(k, C)`, polynomial in `k`. -/
theorem ctrlCodec_length : ∃ w : ℕ → ℕ, PolynomiallyBounded w ∧
    ∀ k C (st : CtrlState sid k C), ((ctrlCodec sid k C).enc st).length ≤ w k := sorry

/-- X3f: the certificate is assembled on `ctrlCodec`; the bound is `ctrlCodec_length`. -/
def controller_cert_fit
    (c : ControllerCertL encoding sid setupPort (LA := LA) external partyPort rawReal rawIdeal
      routedReal routedIdeal) (hc : c.codec = ctrlCodec sid) :
    ∃ size : PPTParam 2 → ℕ,
      PolyBounded (fun p => (encPPTParam 2 p).length) size ∧
      ∀ (p : PPTParam 2) (st : CtrlState sid p.secParam p.corrupted),
        ((c.codec p.secParam p.corrupted).enc st).length ≤ size p := sorry
end QromOT.BatchOT.Grouped.Lattice.FourWay
