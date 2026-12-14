import EchoOT.BatchOT.Global.M6HonestQPTSize

/-! # Polynomial width of native real OT state -/

noncomputable section
namespace EchoOT.BatchOT.Global.M6HonestQPTWidths

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq M6NetworkCodecs M6NetworkWidths M6HonestQPTState

variable (F : ℕ → Params) (D : ∀ k, Fields (F k)) (T : ∀ k, TapeFields (F k))

structure TapeBounds : Prop where
  odd : PolynomiallyBounded (fun k => (T k).odd.width)
  encryption : PolynomiallyBounded (fun k => (T k).encryption.width)
  keygen : PolynomiallyBounded (fun k => (T k).keygen.width)
  label : PolynomiallyBounded (fun k => (F k).labCode.width)
  seed : PolynomiallyBounded (fun k => (F k).seedCode.width)
  digest : PolynomiallyBounded (fun k => (F k).wb)

theorem cap_poly (h : PrimitiveBounds F D) (t : TapeBounds F T) :
    PolynomiallyBounded (fun k => cap (F k) (T k) (D k)) := by
  have hsend : PolynomiallyBounded (fun k => (sendCoins (F k) (T k)).width) := by
    simp only [sendCoins_width]
    exact (h.rows.mul t.label).add
      (t.odd.add (h.salt.add (h.offset.add (h.offset.add ((h.rows.mul t.encryption).add h.outSalt)))))
  have hrecv : PolynomiallyBounded (fun k => (recvCoins (F k) (T k) (D k)).width) := by
    simp only [recvCoins_width]
    exact (h.rows.mul (.const 1)).add ((h.rows.mul t.keygen).add
      ((h.rows.mul h.pad).add ((h.rows.mul h.pad).add (t.seed.add h.outSeed))))
  have hf := flightWidths_poly F D h
  have h4 : PolynomiallyBounded (fun k => (flight4 (F k) (D k)).width) :=
    hf.mono_of_le fun k => by
      change (flight4 (F k) (D k)).width ≤ flightWidths (F k) (D k)
      unfold flightWidths
      omega
  have hsc : PolynomiallyBounded (fun k => senderCap (F k) (T k) (D k)) :=
    (hsend.add ((PolynomiallyBounded.const 1).add (h.n.mul ((PolynomiallyBounded.const 2).mul h.message)))).add
      (((PolynomiallyBounded.const 1).add h4).add t.label) |>.add (.const 1) |>.add
        ((PolynomiallyBounded.const 2).mul ((PolynomiallyBounded.const 3).add hf))
  exact hsc.add hrecv |>.add ((PolynomiallyBounded.const 1).add h.n) |>.add
    ((((PolynomiallyBounded.const 3).add t.digest).add (h.rows.mul t.label)).add (h.n.mul h.message))

end EchoOT.BatchOT.Global.M6HonestQPTWidths
