module

public import CslibFrontier.Computability.QueryComplexity.Quantum.XorComposition

public import EchoOT.BatchOTq.Oracle.Layout
public import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Basic

/-! # Encodings and routed XOR gates for the main and binding oracles -/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

/-- Without excluded addresses, a routed query uses the original decoder. -/
theorem routedAddr_false {a : ℕ} {X : Type} (addr : (Fin a → Bool) → Option X) :
    routedAddr addr (fun _ => false) = addr := by
  funext c
  cases h : addr c <;> simp [routedAddr, h]

end Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

namespace EchoOT.BatchOTq.Compact

open EchoOT.BatchOT EchoOT.BatchOTq Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

variable (P : Params)

/-- The injective value encoding for a main-oracle address. -/
def mainEnc (x : P.Addr) : P.Val x ↪ (Fin P.w → Bool) :=
  (⟨P.enc x.1, P.enc_injective x.1⟩ : P.Val x ↪ BitVec P.w).trans
    (bitVecEquiv P.w).toEmbedding

/-- The bit-string encoding for the packet hash. -/
def bindEnc (_ : P.Packet) : BitVec P.wb ↪ (Fin P.wb → Bool) :=
  (bitVecEquiv P.wb).toEmbedding

/-- The routed main oracle with no exclusions gives the protocol's main gate. -/
theorem main_gate_eq (T : P.Table) :
    xorGate (typedTableAnswer (mainEnc P) (routedAddr (decode P.Addr) (fun _ => false)) T) =
      xorGate (mainFun P T) := by
  rw [routedAddr_false]
  apply congrArg xorGate
  funext c
  cases h : decode P.Addr c <;> simp [typedTableAnswer, mainFun, h, mainEnc, Params.gate]

/-- The routed binding oracle with no exclusions gives the protocol's packet-hash gate. -/
theorem bind_gate_eq (Hb : P.BindTable) :
    xorGate (typedTableAnswer (bindEnc P) (routedAddr (decode P.Packet) (fun _ => false)) Hb) =
      xorGate (bindFun P Hb) := by
  rw [routedAddr_false]
  apply congrArg xorGate
  funext c
  cases h : decode P.Packet c <;> simp [typedTableAnswer, bindFun, h, bindEnc]

/-- A caller's local XOR on its programmed cells after the backend XOR on the other cells
applies the XOR of the overwritten table, including on strings outside the decoder's image. -/
theorem overlay_gate {X : Type} {V : X → Type} {a w : ℕ} (enc : (x : X) → V x ↪ (Fin w → Bool))
    (addr : (Fin a → Bool) → Option X) (S : X → Bool) (prog base : (x : X) → V x) :
    xorGate (typedTableAnswer enc (routedAddr addr (fun x => !S x)) prog) *
      xorGate (typedTableAnswer enc (routedAddr addr S) base) =
    xorGate (typedTableAnswer enc addr (fun x => if S x then prog x else base x)) := by
  rw [xorGate_mul]
  apply congrArg xorGate
  funext c i
  simp only [Pi.add_apply, typedTableAnswer_routedAddr]
  cases h : addr c with
  | none =>
    simp only [typedTableAnswer, h]
    rfl
  | some x =>
    cases hS : S x <;> simp [typedTableAnswer, h, hS] <;> rfl

end EchoOT.BatchOTq.Compact
