import QromOT.Efficiency.Network.Bounds

/-! # Polynomial closure for the residual reply width -/

namespace QromOT.BatchOT.Global.CertifiedNetworkWidths

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkCodecs

variable (F : ℕ → Params) (D : ∀ k, Fields (F k))

/-- Widths of primitive symbols and counts of their block repetitions.
There is no cardinality hypothesis on a message alphabet. -/
structure PrimitiveBounds : Prop where
  rows : PolynomiallyBounded (fun k => Fintype.card (F k).Row)
  checks : PolynomiallyBounded (fun k => Fintype.card (F k).Check)
  n : PolynomiallyBounded (fun k => (F k).n)
  key : PolynomiallyBounded (fun k => (F k).keyCode.width)
  pad : PolynomiallyBounded (fun k => (F k).padCode.width)
  salt : PolynomiallyBounded (fun k => (F k).saltCode.width)
  offset : PolynomiallyBounded (fun k => (F k).offsetCode.width)
  rowCt : PolynomiallyBounded (fun k => (F k).rowCtCode.width)
  outSeed : PolynomiallyBounded (fun k => (D k).outSeed.width)
  outSalt : PolynomiallyBounded (fun k => (F k).outSaltCode.width)
  message : PolynomiallyBounded (fun k => (D k).message.width)

theorem flightWidths_poly (h : PrimitiveBounds F D) :
    PolynomiallyBounded (fun k => flightWidths (F k) (D k)) := by
  have h1 := h.rows.mul (h.key.add ((PolynomiallyBounded.const 2).mul h.pad))
  have h4 := (h.salt.add (h.offset.add (h.offset.add (h.rows.mul h.rowCt)))).add
    (h.checks.mul (PolynomiallyBounded.const 2))
  have h5 := h.outSeed.add (h.n.mul (PolynomiallyBounded.const 1))
  have h6 := h.outSalt.add (h.n.mul ((PolynomiallyBounded.const 2).mul h.message))
  exact (((h1.add h4).add h5).add h6)

theorem replyCap_poly (h : PrimitiveBounds F D) :
    PolynomiallyBounded (CertifiedNetworkBounds.replyCap F D) :=
  CertifiedNetworkBounds.replyCap_poly F D h.n h.message (flightWidths_poly F D h)

end QromOT.BatchOT.Global.CertifiedNetworkWidths
