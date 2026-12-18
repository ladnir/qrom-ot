import QromOT.Grouped.Certified.HonestSlot.Tape
import QromOT.Grouped.Certified.Sender.MixtureAux

/-! # X5t with a side input

`honest_mixture_aux`: `honest_mixture` with a free polynomial side input `aux k`: the machine sees
`((tape word, (context word, aux k)), x)` (the honest analogue of A3-C `sender_mixture_aux`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Seeded Seeded FourWay
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open Cslib.Encoding (encProd encBits encBool)
open Turing.MultiTapeTM
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

/-- `honest_mixture` with a free polynomial side input `aux k`: the machine sees
`((tape word, (context word, aux k)), x)`. -/
theorem honest_mixture_aux {W Ref : ℕ → Type} [∀ k, Wires (W k)] [∀ k, Fintype (Ref k)]
    [∀ k, DecidableEq (Ref k)] (E : ∀ k, (shape k).Encoding Sid)
    (Y : ∀ k, (E k).CallerProgram (W k) Bool) (ρ : ∀ k, Device (W k) (Ref k))
    {q : ℕ → ℕ} (hq : PolynomiallyBounded q)
    (cost : ∀ k, OracleComp.IsCostBounded ((E k).count (W k)) (Y k) (q k))
    (fake : Bool) (c : ∀ k, Context k) (aux : ℕ → List Bool)
    (haux : PolynomiallyBounded fun k => (aux k).length)
    (adv : QuantumAdvice) (M : ℕ → List Bool → Game)
    (hM : IsQPTWithAdvice adv encBool M)
    (run : ∀ k (t : HonestTape Sid k (q k)) (x : List Bool),
      M k (encProd encBits encBits (encProd encBits encBits
        (tapeWord Sid k (q k) t, encProd encBits encBits (contextWord k (c k), aux k)), x)) =
      fixedHonest (E k) sid (Y k) (ρ k) fake t
        (assembleWord (k, encProd encBits encBits (contextWord k (c k), x)))) :
    Reduces fun k => wordTest k (honestTest k (E k) sid (Y k) (ρ k) fake) (c k) := by
  refine Reduces.of_mixture (fun k => tape Sid k (q k)) (fun k => tapeWord Sid k (q k))
    (tapeBits_poly Sid hq) (fun k t => (length_tapeWord k (q k) t).le) adv M hM
    (fun k => encProd encBits encBits (contextWord k (c k), aux k)) (sideAux_poly c haux) 0
    negligible_zero fun k x => ?_
  rw [honest_tape (E k) sid (Y k) (ρ k) (cost k) fake (c k) x]
  simp only [run, Game.advantage_self, Pi.zero_apply, le_refl]

end QromOT.BatchOT.Grouped.Lattice.Certified
