module

public import QromOT.Grouped.FSBank
public import QromOT.Concrete.NativeFSProfiles

/-! # Adaptive bad-packet bound, with arbitrary quantum side information -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape
open Cslib Cslib.Quantum Finset FS General.Realization.AsymFS
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
open scoped Classical BigOperators
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

private theorem packetMass_le_one {I X V Ref : Type} [Fintype I] [DecidableEq I] [Fintype X]
    [Nonempty X] [Wires V] [Fintype Ref] [DecidableEq Ref]
    (Y : (I → X) → ProbOracleComp (ClosedPorts V) (Option I))
    (s : DeviceState (Wires.card V) Ref Unit) (mark : I → X → Bool) :
    packetMass Y s mark ≤ 1 := by
  unfold packetMass
  apply (expect_le_expect fun H _ => ?_).trans (le_of_eq (Fintype.expect_const (ι := I → X) (1:ℝ)))
  let p (H) := (ProbOracleComp.runWith (closedHandler V) (Y H) s).map Prod.fst
  have total : ∑ x, ((p H) x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun x _ => (p H).apply_ne_top x)]
    simpa only [tsum_fintype, ENNReal.toReal_one] using congrArg ENNReal.toReal (p H).tsum_coe
  apply le_trans _ (le_of_eq total)
  apply sum_le_sum
  intro b _
  cases b with
  | none => simp [p]
  | some i => cases h : mark i (H i) <;> simp [p, h]


variable {P : Params} {S : Grouped.Shape P} {V Ref : Type} [Wires V]
  [Fintype Ref] [DecidableEq Ref] [Nonempty P.Seed] [Nonempty (CheckSlice P)]

def stopped (m : S.Body → Prop) (Y : ProbOracleComp (ClosedPorts V) (Option S.Body))
    (s : DeviceState (Wires.card V) Ref Unit) : ℝ :=
  ∑ b : Option S.Body, (b.map (fun i => if m i then (1:ℝ) else 0)).getD 0 *
    ((ProbOracleComp.runWith (closedHandler V) Y s).map Prod.fst b).toReal

/-- The first message can be programmed as a function of the public matrices.
Only the binding table is charged to the search. The caller and its reference
may depend arbitrarily on all other tables. A run that never checks scores zero. -/
theorem adaptive {sec Q : ℕ} [Nonempty S.Table]
    (b : CountBudget sec (Fintype.card P.Seed) (Fintype.card (Dig P)) (Fintype.card S.Pattern))
    (hrate : ∀ v : S.Pattern, b.sliceDen * (univ.filter (badSlice v)).card ≤
      b.sliceNum * Fintype.card (CheckSlice P))
    (K : S.G → S.A → P.KeyCoins) (k : S.First) (z : S.Masks) (p : S.Table → S.Bank)
    (Y : S.Table → ProbOracleComp (ClosedPorts V) (Option S.Body))
    (s : DeviceState (Wires.card V) Ref Unit)
    (locality : ∀ T t F, TableLocal (Val := fun _ : S.Body => Dig P) Ref Q
      (fun H => Y (fsWrite T (t,F,H)))) :
    (𝔼 T : S.Table, stopped (badPacket (put k z T (p T)) K k) (Y T) s) ≤
      ((2 * (Q : ℝ) + 1)^2 + 2) / (2 : ℝ)^sec := by
  rw [fsMean]
  refine le_trans (expect_le_expect fun T _ => ?_) (le_of_eq (Fintype.expect_const _))
  let test (t : SeedSlices P) (F : Challenges P) :=
    packetMass (fun H => Y (fsWrite T (t,F,H))) s
  have h := averageSparse b (badSlice (S := S)) hrate test
    (fun _ _ => pattern T K) (fun _ _ _ => T ⟨.first,k⟩)
    ((2 * (Q : ℝ) + 1)^2) (by positivity) (fun _ _ _ => packetMass_le_one ..)
    (fun t F m hd => NativeFS.sparseSearchDevice (locality T t F) s m (by positivity) hd)
  refine le_trans (le_of_eq ?_) h
  unfold test packetMass stopped
  refine expect_congr rfl fun t _ => expect_congr rfl fun F _ => expect_congr rfl fun H _ =>
    sum_congr rfl fun i _ => ?_
  cases i with
  | none => rfl
  | some L => simp only [Option.map_some, Option.getD_some, desc, decide_eq_true_eq]

end QromOT.BatchOT.Grouped.Shape
