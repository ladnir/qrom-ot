import EchoOT.BatchOT.Global.CleanScratch
import EchoOT.BatchOT.Global.RoutingCosts
import EchoOT.BatchOT.Global.Scheduled

/-! # Four native hash calls implement the scheduled public hash gate

The physical caller owns disjoint scratch for its four local ports. It lends
only the chosen port's scratch to each activation. The theorem identifies the
complete output density and the native protocol state after one public call,
so a continuation can measure the answer or use the scratch again. -/
noncomputable section
namespace EchoOT.BatchOT.Global.NativeBridge

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq FS SessionRouting FourPort NativeSequence NativeEval Matrix
open scoped Kronecker
variable {P : Params} {Sid Ref : Type} {a b : ℕ} [DecidableEq Sid]
variable [Fintype Ref] [DecidableEq Ref]

/-- Initialize zero address scratch and plus-state answer scratch alongside
the public density and its reference. -/
def prepareDevice (P : Params) (a b : ℕ) (ρ : DeviceState (a+b) Ref Unit) :
    DeviceState (Wires.card (PhysicalRouting.Wires P a b)) Ref Unit where
  density := densityConj (CleanScratch.encode P a b Ref) ρ.density
  isDensityMatrix := ρ.isDensityMatrix.densityConj (CleanScratch.encode_isometry P a b Ref)
  serviceState := ρ.serviceState

variable (L : Layout P Sid a b) (sid : Sid) (foreign : Word a → Word b)

/-- The product returned by the closed interpreter intertwines the scratch
encoding and the very gate used by the global scheduling theorem. -/
theorem evolve_prepared (st : FS.State P) (ρ : DeviceState (a+b) Ref Unit) :
    (prepareDevice P a b ρ).evolve
        (product (gates (PhysicalRouting.routing L sid foreign) st order)) =
      prepareDevice P a b (ρ.evolve (scheduledGate L st sid foreign)) := by
  apply DeviceState.ext
  · rw [DeviceState.evolve_density]
    change densityConj (jointMatrix Ref (gates (PhysicalRouting.routing L sid foreign) st order))
        (densityConj (CleanScratch.encode P a b Ref) ρ.density) =
      densityConj (CleanScratch.encode P a b Ref) (ρ.evolve (scheduledGate L st sid foreign)).density
    rw [DeviceState.evolve_density]
    apply MixedRouting.density_of_action
    intro ψ
    simp only [CleanScratch.encode_mulVec]
    exact PhysicalAction.physical_scheduledGate L st sid foreign ψ
  · rfl

/-- Actual network dispatch, lent wires, and closed-device semantics.
The four internal calls produce no packets. The classical state and the
prepared scratch are both returned for the next activation. -/
theorem run_protocol_gate (C : Finset (Fin 2)) (initial : ProbComp (FS.State P))
    (st : FS.State P) (ρ : DeviceState (a+b) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (PhysicalRouting.Wires P a b))
        ((realMachine C initial).runFrom (run (PhysicalRouting.routing L sid foreign) order) st)
        (prepareDevice P a b ρ) =
      PMF.pure ((List.replicate 4 none, st),
        prepareDevice P a b (ρ.evolve (scheduledGate L st sid foreign))) := by
  rw [run_protocol_closed, evolve_prepared]
  rfl

/-- Discard the four internal replies and resume any public continuation
with the FS state and the caller's full physical device state. -/
theorem resume_after_hash {α : Type} (C : Finset (Fin 2)) (initial : ProbComp (FS.State P))
    (st : FS.State P) (ρ : DeviceState (a+b) Ref Unit)
    (next : FS.State P → DeviceState (Wires.card (PhysicalRouting.Wires P a b)) Ref Unit → PMF α) :
    (ProbOracleComp.runWith (closedHandler (PhysicalRouting.Wires P a b))
      ((realMachine C initial).runFrom (run (PhysicalRouting.routing L sid foreign) order) st)
      (prepareDevice P a b ρ)).bind (fun out => next out.1.2 out.2) =
      next st (prepareDevice P a b (ρ.evolve (scheduledGate L st sid foreign))) := by
  rw [run_protocol_gate, PMF.pure_bind]

/-- After any adaptive native prefix, the four calls on the live network
still implement the public gate fixed by the initial table sample. -/
theorem after_prefix (C : Finset (Fin 2)) (initial : FS.State P)
    {W PrefixRef α : Type} [Wires W] [Fintype PrefixRef] [DecidableEq PrefixRef]
    (Z : ProbOracleComp (QPorts W (Sum.elim (LP P) (FS.lend P))
      (protocolSpec 2 (BatchInput P) (OTOutput P.Output) (FS.Query P) (Option (FS.Message P)))) α)
    (ρ₀ : DeviceState (Wires.card W) PrefixRef Unit)
    {x} (hx : x ∈ ((FixedTables.native C initial).runState Z ρ₀).support)
    (ρ : DeviceState (a+b) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (PhysicalRouting.Wires P a b))
        ((realMachine C (pure initial)).runFrom (run (PhysicalRouting.routing L sid foreign) order) x.2)
        (prepareDevice P a b ρ) =
      PMF.pure ((List.replicate 4 none, x.2),
        prepareDevice P a b (ρ.evolve (scheduledGate L initial sid foreign))) := by
  rw [run_protocol_gate, Scheduled.gate_after_native_prefix L sid foreign C initial Z ρ₀ hx]

end EchoOT.BatchOT.Global.NativeBridge
