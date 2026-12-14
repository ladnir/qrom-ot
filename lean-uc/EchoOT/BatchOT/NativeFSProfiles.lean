module

public import EchoOT.BatchOT.NativeFSSearch
public import EchoOT.BatchOT.AdaptiveFSProfiles
import all EchoOT.BatchOT.AdaptiveFSProfiles
import all CslibFrontier.Crypto.Protocols.UC.Quantum.FreshPair.TableOracle
import EchoOT.BatchOT.NativeFSHelpers

/-! # Adaptive packet selection in a native execution
The output is the packet at the first check, or none on a run with no check.
The bound concerns the switched-key experiment, with arbitrary auxiliary tables
and a mixed reference state independent of the binding table. -/

@[expose] public noncomputable section
namespace EchoOT.BatchOT.FS

open Cslib Cslib.Quantum Finset
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.FreshPair
open scoped BigOperators Classical
attribute [local instance] tagsFintype saltTagsFintype dataFintype labelDecEq

/-- Probability of returning a packet that satisfies the given binding-table predicate. -/
def packetMass {I X V Ref : Type} [Fintype I] [DecidableEq I] [Fintype X] [Wires V]
    [Fintype Ref] [DecidableEq Ref] (Y : (I → X) → ProbOracleComp (ClosedPorts V) (Option I))
    (s : DeviceState (Wires.card V) Ref Unit) (m : I → X → Bool) : ℝ :=
  𝔼 H : I → X, ∑ b : Option I,
    (b.map (fun i => if m i (H i) then (1:ℝ) else 0)).getD 0 *
    ((ProbOracleComp.runWith (closedHandler V) (Y H) s).map Prod.fst b).toReal

/-- The test runs a native program on the actual main, challenge and binding tables.
It scores zero if the program withholds its packet. -/
def NativeSelectionBound (P : Params) (view : P.Table → (Digest → Digest → Label) →
    P.Packet → Label → Prop) : Prop :=
  ∀ {V Ref : Type} [Wires V] [Fintype Ref] [DecidableEq Ref] (q : ℕ)
    (Y : P.Table → (Digest → Digest → Label) → (P.Packet → Digest) →
      ProbOracleComp (ClosedPorts V) (Option P.Packet))
    (s : P.Table → (Digest → Digest → Label) → DeviceState (Wires.card V) Ref Unit)
    (first : P.Table → (Digest → Digest → Label) → P.Packet → Digest),
    (∀ T F, TableLocal (Val := fun _ : P.Packet => Digest) Ref q (Y T F)) →
    (𝔼 T : P.Table, 𝔼 F : Digest → Digest → Label, packetMass (Y T F) (s T F)
      (fun L h => decide (view T F L (F (first T F L) h)))) ≤
      (29348 * (2^145 + 1024) / 2^416 : ℝ) * (2*(q:ℝ)+1)^2 + 1/2^336 + 1/2^292

private theorem nativeFromSplit (P : Params) {R : Type} [Fintype R]
    (e : P.Table ≃ SeedTable × R)
    (shape : P.Table → (Digest → Digest → Label) → P.Packet → ParamsForCheck)
    (view : P.Table → (Digest → Digest → Label) → P.Packet → Label → Prop)
    (desc : ∀ t f i r, view t f i r ↔ r ∈ badSeeds (shape t f i) (e t).1) :
    NativeSelectionBound P view := by
  intro V Ref _ _ _ q Y s first hY
  apply liftMean e _ (by positivity)
  intro rest
  let get (t : SeedTable) := e.symm (t, rest)
  let test (t : SeedTable) (f : Digest → Digest → Label) :=
    packetMass (Y (get t) f) (s (get t) f)
  have bounded (t f m) : test t f m ≤ 1 := by
    unfold test packetMass
    apply (expect_le_expect fun H _ => ?_).trans (le_of_eq (Fintype.expect_const (ι := P.Packet → Digest) (1:ℝ)))
    let p := (ProbOracleComp.runWith (closedHandler V) (Y (get t) f H) (s (get t) f)).map Prod.fst
    apply le_trans _ (le_of_eq (sum_toReal_pmf p))
    apply sum_le_sum
    intro b _
    cases b with
    | none => simp [p]
    | some i => cases hm : m i (H i) <;> simp [p, hm]
  have j := averageStructural cardDigest test (fun t => shape (get t)) (fun t => first (get t))
    ((2*(q:ℝ)+1)^2) (by positivity) bounded (fun t f m δ hδ den =>
      NativeFS.sparseSearchDevice (hY (get t) f) (s (get t) f) m hδ den)
  simpa only [test, get, desc, Equiv.apply_symm_apply] using j

/-- Native structural bound for reference MLWE ciphertexts. -/
theorem referenceNativeSelection (k : PacketKeys reference) :
    NativeSelectionBound reference (switchedEvent (fun r => r) k) :=
  nativeFromSplit reference referenceAux
    (fun T F L => bodyShape L.1 (rawLabels T.shared (k T F L) L)) _
    (fun T F L r => referenceEvent T r L (k T F L))

/-- Native structural bound for compact MLWE ciphertexts. -/
theorem compactNativeSelection (k : PacketKeys compact) :
    NativeSelectionBound compact (switchedEvent (fun r => r) k) :=
  nativeFromSplit compact compactAux
    (fun T F L => bodyShape L.1 (rawLabels T.shared (k T F L) L)) _
    (fun T F L r => compactEvent T r L (k T F L))

end EchoOT.BatchOT.FS
