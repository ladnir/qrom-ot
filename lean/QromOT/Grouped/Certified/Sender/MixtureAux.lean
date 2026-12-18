import QromOT.Grouped.Certified.Sender.Tape

/-! # X4t with a side input (audit 3, A3-C)

`sender_mixture_aux`: `sender_mixture` with a free polynomial side input `aux k`: the machine sees
`((tape word, (context word, aux k)), x)`. The assemblies put the caller's auxiliary word `z k`
and the machine's own side word (column, hybrid set, budgets) into `aux k`
(`Sender/AssemblyAux/Common.lean`). Copied from `audit/a3/Mixture.lean`.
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

/-- The auxiliary word of the side-input mixtures has polynomial length. -/
theorem sideAux_poly (c : ∀ k, Context k) {aux : ℕ → List Bool}
    (haux : PolynomiallyBounded fun k => (aux k).length) :
    PolynomiallyBounded fun k => (encProd encBits encBits (contextWord k (c k), aux k)).length := by
  simp only [length_encProd, encBits_apply]
  exact (((PolynomiallyBounded.const 2).mul (contextWord_polynomial c)).add
    (PolynomiallyBounded.const 1)).add haux

/-- A3-C: `sender_mixture` with a free polynomial side input `aux k` (the caller's auxiliary
input `z k`, the column `a k`, the hybrid set `B k`): the machine sees
`((tape word, (context word, aux k)), x)`. -/
theorem sender_mixture_aux {W Ref : ℕ → Type} [∀ k, Wires (W k)] [∀ k, Fintype (Ref k)]
    [∀ k, DecidableEq (Ref k)] (E : ∀ k, (shape k).Encoding Sid)
    (Y : ∀ k, (E k).CallerProgram (W k) Bool) (ρ : ∀ k, Device (W k) (Ref k))
    (ok : ∀ k, (E k).allowed sid {0} (Y k)) {q : ℕ → ℕ} (hq : PolynomiallyBounded q)
    (cost : ∀ k, OracleComp.IsCostBounded ((E k).count (W k)) (Y k) (q k))
    (b : ∀ k, (shape k).A) (A : ∀ k, Finset (shape k).A) (a : ∀ k, (shape k).A)
    (c : ∀ k, Context k) (aux : ℕ → List Bool) (haux : PolynomiallyBounded fun k => (aux k).length)
    (adv : QuantumAdvice) (M : ℕ → List Bool → Game)
    (hM : IsQPTWithAdvice adv encBool M)
    (run : ∀ k (t : SenderTape Sid k (q k)) (x : List Bool),
      M k (encProd encBits encBits (encProd encBits encBits
        (tapeWord Sid k (q k) t, encProd encBits encBits (contextWord k (c k), aux k)), x)) =
      fixedTest (E k) sid (Y k) (ρ k) (b k) (A k) (a k) t
        (assembleWord (k, encProd encBits encBits (contextWord k (c k), x)))) :
    Reduces fun k => wordTest k
      (Switch.test (key k) ((E k).senderView sid (enc k) (key k) (Y k) (ρ k) (b k)) (A k) (a k))
      (c k) := by
  refine Reduces.of_mixture (fun k => tape Sid k (q k)) (fun k => tapeWord Sid k (q k))
    (tapeBits_poly Sid hq) (fun k t => (length_tapeWord k (q k) t).le) adv M hM
    (fun k => encProd encBits encBits (contextWord k (c k), aux k)) (sideAux_poly c haux) 0
    negligible_zero fun k x => ?_
  rw [sender_tape (E k) sid (Y k) (ρ k) (ok k) (cost k) (b k) (A k) (a k) (c k) x]
  simp only [run, Game.advantage_self, Pi.zero_apply, le_refl]

end QromOT.BatchOT.Grouped.Lattice.Certified
