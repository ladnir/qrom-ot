import EchoOT.Compressed.AsymFSCount
import EchoOT.BatchOT.General.Realization
import EchoOT.Compressed.AsymFSSlice

/-! # From finite Fiat–Shamir counts to the native receiver's first check -/

noncomputable section
namespace EchoOT.BatchOT.General.Realization.AsymFS

open EchoOT.BatchOT.FS EchoOT.BatchOTq Cslib Cslib.Quantum CorruptSender Finset
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.FreshPair
open scoped BigOperators Classical

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

private theorem splitMean {A S R : Type} [Fintype A] [Fintype S] [Fintype R]
    (e : A ≃ S × R) (f : A → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ r, (𝔼 s : S, f (e.symm (s,r))) ≤ c) : (𝔼 a, f a) ≤ c := by
  rcases isEmpty_or_nonempty A with z | z
  · simpa [Fintype.expect_eq_sum_div_card] using hc
  have : Nonempty R := ⟨(e (Classical.ofNonempty : A)).2⟩
  calc
    _ = 𝔼 sr : S × R, f (e.symm sr) := Fintype.expect_equiv e _ _ fun _ => by simp
    _ = 𝔼 s : S, 𝔼 r : R, f (e.symm (s,r)) := by
      simpa only [univ_product_univ] using expect_product (univ : Finset S) (univ : Finset R) _
    _ = 𝔼 r : R, 𝔼 s : S, f (e.symm (s,r)) := expect_comm ..
    _ ≤ _ := by rw [← Fintype.expect_const (ι := R) c]; exact expect_le_expect fun r _ => h r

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

/-- The stopped native quantum experiment follows from a finite bad-slice count
and a deterministic description of which seed slice the check uses. Both the
caller and its reference may depend on the exposed tables. -/
theorem structuralOfSliceCounts {P : Params} [Nonempty P.Seed]
    {V Ω R : Type} [Fintype V] [Fintype Ω] [Nonempty Ω] [Fintype R] {sec : ℕ}
    (b : CountBudget sec (Fintype.card P.Seed) (Fintype.card (BitVec P.wb)) (Fintype.card V))
    (split : P.Table ≃ (P.Seed → Ω) × R) (badSlice : V → Ω → Prop)
    (hrate : ∀ v, b.sliceDen * (univ.filter (badSlice v)).card ≤ b.sliceNum * Fintype.card Ω)
    (program : P.Table → P.Table)
    (bad : P.Table → (Digests P → P.Seed) → P.Packet → P.Seed → Prop)
    (shape : P.Table → (Digests P → P.Seed) → P.Packet → V)
    (desc : ∀ T F L r, bad T F L r ↔ badSlice (shape T F L) ((split T).1 r)) :
    StructuralBound P (loss sec) bad program := by
  classical
  intro W β Ref _ _ _ q Z ρ first keys coins cost
  let unc (f : BitVec P.wb → BitVec P.wb → P.Seed) : Digests P → P.Seed :=
    fun d => f d.1 d.2
  let e : (Digests P → P.Seed) ≃ (BitVec P.wb → BitVec P.wb → P.Seed) := Equiv.curry _ _ _
  let st (T F) := initialRest (program T) ⟨first T F,F⟩ (coins T F).1 (coins T F).2
  let d (T F) := first T F ((keys T F).getD (Receiver.flight1 (program T) (coins T F).1))
  let score (T F) := packetMass (cutProgram (st T F) (keys T F) (Z T F))
    (zeroExtend (ρ T F) (Wires.card Empty)) (fun L h => decide (bad T F L (F (d T F,h))))
  change (𝔼 T : P.Table, 𝔼 F : Digests P → P.Seed, score T F) ≤ _
  apply splitMean split _ (loss_nonneg ..)
  intro rest
  let get (t : P.Seed → Ω) := split.symm (t,rest)
  let test (t : P.Seed → Ω) (f : BitVec P.wb → BitVec P.wb → P.Seed) :=
    packetMass (cutProgram (st (get t) (unc f)) (keys (get t) (unc f)) (Z (get t) (unc f)))
      (zeroExtend (ρ (get t) (unc f)) (Wires.card Empty))
  have j := averageSparse b badSlice hrate test (fun t f => shape (get t) (unc f))
    (fun t f _ => d (get t) (unc f)) ((2 * (q : ℝ) + 1)^2) (by positivity)
    (fun _ _ _ => packetMass_le_one ..) (fun t f mark den =>
      NativeFS.sparseSearchDevice (cutProgramLocal _ _ (cost (get t) (unc f)))
        (zeroExtend (ρ (get t) (unc f)) (Wires.card Empty)) mark (by positivity) den)
  apply le_of_eq_of_le _ j
  apply expect_congr rfl
  intro t _
  apply Fintype.expect_equiv e
  intro F
  have hunc : unc (e F) = F := by funext d'; rcases d' with ⟨_,_⟩; rfl
  simp only [test, hunc, score, desc, get, Equiv.apply_symm_apply]
  rfl

/-- The switched sender programs only the two first-message address domains.
The uniform check coordinates still carry the original bad-slice count. -/
theorem firstCheckOfCounts {P : Params} [Nonempty P.Table] [Nonempty P.Seed] {sec : ℕ}
    (b : CountBudget sec (Fintype.card P.Seed) (Fintype.card (BitVec P.wb)) (Fintype.card (Shape P)))
    (hrate : ∀ v, b.sliceDen * (univ.filter (badSlice P v)).card ≤ b.sliceNum * Fintype.card (Slice P))
    (n : FirstNonce P) (k : P.Row × ZMod 2 → P.KeyCoins) :
    StructuralBound P (loss sec)
      (fun T _ => structuralMark (SenderSim.programmed n k T) (fun _ => Function.curry k))
      (SenderSim.programmed n k) := by
  classical
  let s := FS.splitMain P
  have : Nonempty (Slice P) := ⟨(s (Classical.ofNonempty : P.Table)).1 (Classical.ofNonempty : P.Seed)⟩
  let shape (T : P.Table) (L : P.Packet) : Shape P :=
    let raw := rawLabels T.shared (Function.curry k) L
    (L.1, fun i => raw i 0, fun i => raw i 1 - raw i 0)
  apply structuralOfSliceCounts b s (badSlice P) hrate _ _ (fun T _ L => shape T L)
  intro T _ L r
  exact eventEq (SenderSim.programmed n k T) r L (Function.curry k)

theorem profileBoundsOfCounts {P : Params} [Nonempty P.Table] [Nonempty P.Seed] {sec : ℕ}
    (b : CountBudget sec (Fintype.card P.Seed) (Fintype.card (BitVec P.wb)) (Fintype.card (Shape P)))
    (hrate : ∀ v, b.sliceDen * (univ.filter (badSlice P v)).card ≤ b.sliceNum * Fintype.card (Slice P))
    {encS : ProbComp P.EncCoins} {keyS : ProbComp P.KeyCoins}
    {cfg : SimConfig P} {H : Receiver.Rows.RowHiding P} {r : ℝ} {ck ce : ℕ}
    (B : LocalBounds encS keyS cfg H r ck ce) :
    ProfileBounds encS keyS cfg H (loss sec) r ck ce where
  toLocalBounds := B
  loss_nonneg := loss_nonneg sec
  firstCheck := firstCheckOfCounts b hrate

/-- A label space of this size suffices for the zero-difference count. -/
theorem tweakRoomOfLabelWidth {P : Params} (S : P.Sound) (sec : ℕ)
    (hlabel : 2^(sec+6+Fintype.card P.Row) ≤ Fintype.card P.L) :
    2^(sec+5) * Fintype.card P.Row ≤ Fintype.card (LinearMap.ker P.π) := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [Separation.card_ker P.π S.pi_surjective]
  calc
    _ = 2^(sec+6) * Fintype.card P.Row := by rw [← mul_assoc, ← pow_succ' (2:ℕ) (sec+5)]
    _ ≤ 2^(sec+6) * 2^Fintype.card P.Row :=
      Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ ≤ _ := by rwa [← pow_add]

/-- A dyadic schedule discharges the native first check from the ordinary
label, seed, digest, and check dimensions of the sound protocol. -/
theorem firstCheckOfSound {P : Params} [Nonempty P.Table] [Nonempty P.Seed]
    (S : P.Sound) (sec shapeBits : ℕ)
    (hseed : Fintype.card P.Seed = 2^(sec + (sec + shapeBits + 4)))
    (hdigest : P.wb = sec + (sec + shapeBits + 4))
    (hshape : Fintype.card (Shape P) ≤ 2^shapeBits)
    (hlabel : 2^(sec+6+Fintype.card P.Row) ≤ Fintype.card P.L)
    (hchecks : 6 * (sec + 5 + 2*Fintype.card P.Row) ≤ S.m - 2*(S.k-1))
    (n : FirstNonce P) (k : P.Row × ZMod 2 → P.KeyCoins) :
    StructuralBound P (loss sec)
      (fun T _ => structuralMark (SenderSim.programmed n k T) (fun _ => Function.curry k))
      (SenderSim.programmed n k) := by
  have hX : Fintype.card (BitVec P.wb) = 2^(sec + (sec + shapeBits + 4)) := by
    rw [Fintype.card_congr (BitVec.equivFin.toEquiv : BitVec P.wb ≃ Fin (2^P.wb)),
      Fintype.card_fin, hdigest]
  let b := dyadicBudgetFor sec shapeBits hseed hX hshape
  have hrate (v : Shape P) :
      b.sliceDen * (univ.filter (badSlice P v)).card ≤ b.sliceNum * Fintype.card (Slice P) := by
    simpa only [b, dyadicBudgetFor_sliceDen, dyadicBudgetFor_sliceNum, one_mul] using
      sliceRateOfSound S sec (tweakRoomOfLabelWidth S sec hlabel) (separationRoom _ _ _ hchecks) v
  exact @firstCheckOfCounts P _ _ sec b hrate n k

theorem profileBoundsOfSound {P : Params} [Nonempty P.Table] [Nonempty P.Seed]
    (S : P.Sound) (sec shapeBits : ℕ)
    (hseed : Fintype.card P.Seed = 2^(sec + (sec + shapeBits + 4)))
    (hdigest : P.wb = sec + (sec + shapeBits + 4))
    (hshape : Fintype.card (Shape P) ≤ 2^shapeBits)
    (hlabel : 2^(sec+6+Fintype.card P.Row) ≤ Fintype.card P.L)
    (hchecks : 6 * (sec + 5 + 2*Fintype.card P.Row) ≤ S.m - 2*(S.k-1))
    {encS : ProbComp P.EncCoins} {keyS : ProbComp P.KeyCoins}
    {cfg : SimConfig P} {H : Receiver.Rows.RowHiding P} {r : ℝ} {ck ce : ℕ}
    (B : LocalBounds encS keyS cfg H r ck ce) :
    ProfileBounds encS keyS cfg H (loss sec) r ck ce where
  toLocalBounds := B
  loss_nonneg := loss_nonneg sec
  firstCheck := firstCheckOfSound S sec shapeBits hseed hdigest hshape hlabel hchecks

end EchoOT.BatchOT.General.Realization.AsymFS
