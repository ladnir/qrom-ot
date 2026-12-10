module

public import EchoOT.NativeReceiverFlight
import all EchoOT.ReceiverBeforeFlightNative
import all EchoOT.NativeOracleSchedule
import all EchoOT.NativeReplaySignature
import all EchoOT.NativeReceiverFlight
import all EchoOT.NativeReplayScheduler
import all EchoOT.LocalUC

/-! Two exceptional reconstructed keys at the actual first flight. -/
public section
namespace EchoOT.NativeReceiverTwoKey
open NativeReplay NativeReplayScheduler NativeReplayActors ReceiverBeforeFlight NativeReceiverFlight
open PackedInstance LocalUC Finset
open scoped BigOperators Classical
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad) (ports : Ports p B D)
local notation "I" => instanceAt p B D ports
variable (i : ℕ) (Z A : Controller D.oracle) {R : Type} [Fintype R]
variable (v : World Z A (R := R) i)

def start (pub : p.Matrix i) : Snapshot (ReceiverBeforeFlight.Short I i pub) where
  endpoint := {}
  envLeft := Z.activations.eval i
  sideLeft := A.activations.eval i

def layers (j : ℕ) := (2 * Z.activations.eval i + A.activations.eval i + 1) * (j + 4)

local instance (x : D.oracle.Address i) : Fintype (D.oracle.Value i x) := D.oracle.finite i x

/-- Fixing arbitrary honest tapes for each setup and table suffices here, since neither
tape is inspected before the receiver's address flight has been delivered. -/
noncomputable def probability (security : ℕ)
    (tapes : ∀ pub : p.Matrix i, ∀ H : D.oracle.Table i,
      Real.ReceiverTape (((I).routines i pub).bind H) × Real.SenderTape (((I).routines i pub).bind H)) : ℝ :=
  𝔼 pub : p.Matrix i, 𝔼 H : D.oracle.Table i,
    (addressesPrefix (R := R) I i pub H Z A
      {endpoint := Network.initial (tapes pub H), table := H, envLeft := Z.activations.eval i,
       sideLeft := A.activations.eval i}).score
      (fun b u => (if ReceiverPrefix.badFlight pub (D.tables i H).1 ((2 : ℚ)^security)⁻¹
        (nativePacket I i pub H b) then (1 : ℝ) else 0) * ‖u‖ ^ 2) v

theorem bound {W : ℕ} (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
    (room : Room Z A i W) (j security : ℕ)
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ j)
    (aCap : ∀ w, (CircuitPort.Description A.circuit i (A.read i w)).instructions.length ≤ j)
    (dimension : p.q i ^ (p.dim i + 1) * 2 ^ (6 * security) ≤ 2 ^ p.rows i)
    (unit : ‖v‖ = 1)
    (tapes : ∀ pub : p.Matrix i, ∀ H : D.oracle.Table i,
      Real.ReceiverTape (((I).routines i pub).bind H) × Real.SenderTape (((I).routines i pub).bind H)) :
    probability p B D ports i Z A v security tapes ≤
      (2 * (layers p D i Z A j : ℝ) + 1)^4 / 2^(4 * security + 2) := by
  let init := start p B D ports i Z A
  let P pub := script (R := R) I i pub fits Z A room (init pub)
  let u := environmentMemory fits Z A room.zMemory room.aMemory v
  let packetFor := packet I i
  let δ := ((2 : ℚ)^security)⁻¹
  have eq (pub : p.Matrix i) (H : D.oracle.Table i) :=
    score I i pub H (tapes pub H).1 (tapes pub H).2 fits Z A room (init pub)
      (fun t => if ReceiverPrefix.badFlight pub (D.tables i H).1 δ t then (1 : ℝ) else 0) v
  have cover (pub : p.Matrix i) : (P pub).within (layers p D i Z A j) :=
    run_within (R := R) (endpoint I i pub) fits Z A _ room (halt I i pub)
      ((init pub).rank+1) (init pub) j zCap aCap
  have norm : ‖u‖ = 1 := (environmentMemory_norm fits Z A room v).trans unit
  have h := PackedNativePrefix.two_exceptional (B := Result (ReceiverBeforeFlight.State (p.Keys i) (PackedRegev.Bits (p.challenge i)) (PackedRegev.Bits (p.message i)))) (q := p.q) (N := p.rows) (d := p.dim i) i (fun _ : Fin W => false) (layers p D i Z A j)
    D (fun _ => false) 0 P (fun _ => u) (fun _ => norm) packetFor security dimension cover
  apply le_trans (le_of_eq ?_) h
  unfold probability
  apply congrArg (fun f : p.Matrix i → ℝ => 𝔼 pub, f pub)
  funext pub
  apply congrArg (fun f : D.oracle.Table i → ℝ => 𝔼 H, f H)
  funext H
  have initial := ReceiverBeforeFlight.native_initial (tapes pub H).1 (tapes pub H).2
  have one := eq pub H
  simp only [init,start,Snapshot.restore,HonestSimulation.cursorMap] at one
  erw [initial] at one
  exact one

open Cslib

/-- One polynomial bounds all security indices, reference systems, advice vectors and
honest tapes for the given pair of native controllers. -/
theorem uniform_bound :
    ∃ cap : ℕ → ℕ, PolynomiallyBounded cap ∧
      ∀ i security, p.q i ^ (p.dim i + 1) * 2 ^ (6 * security) ≤ 2 ^ p.rows i →
      ∀ (R : Type) [Fintype R] (v : World Z A (R := R) i), ‖v‖ = 1 →
      ∀ tapes, probability p B D ports i Z A v security tapes ≤
        (2 * (cap i : ℝ) + 1)^4 / 2^(4 * security + 2) := by
  obtain ⟨W,J,_,pj,resource⟩ := exists_global_caps Z A
  refine ⟨fun i => layers p D i Z A (J i), ?_, ?_⟩
  · exact ((((PolynomiallyBounded.const 2).mul Z.activations.polynomiallyBounded).add
      A.activations.polynomiallyBounded).add (.const 1)).mul (pj.add (.const 4))
  · intro i security dimension R _ v unit tapes
    obtain ⟨⟨fits,room⟩,zc,ac⟩ := resource i
    exact bound p B D ports i Z A v fits room (J i) security zc ac dimension unit tapes

end EchoOT.NativeReceiverTwoKey
