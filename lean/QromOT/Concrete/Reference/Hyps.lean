module

public import QromOT.Concrete.Reference.Instance
public import QromOT.Algebra.Receiver.Hiding169
public import QromOT.Algebra.Sender.Proofs.StatBounds
public import QromOT.Algebra.Sender.Proofs.FirstFlight
public import QromOT.Algebra.Passive.Proofs.OutOnto
public import QromOT.Algebra.Passive.Sim

/-!
# The hypotheses of the four cases at `batch169`

One lemma per hypothesis of the case theorems, at `Instance.batch169` with the samplers
`encS169`, `keyS169` and the simulator configuration `cfg169`.

* **Receiver** (`Receiver.Case.receiverCase`): `hS` is `encS169_eval` (`Instance.lean`);
  `RowHiding` is `rowHiding169` (`QromOT.Algebra.Receiver.Hiding169`), with `τ ≤ 2⁻²²⁸`
  (`rowHiding169_τ_le`).
* **Sender** (`Sender.Case.senderCase`): `hpad169` (`Instance.lean`); `hrows169`, `hsolve169`
  on `cfg169` (`QromOT.Algebra.Sender.Batch169`); `zeroBound169`, `sepBound169`, `rankBound169`
  at `pz = 169 / 2²⁷¹`, `ps = C(2¹⁶⁹, 2) 7¹⁹⁸⁵ / 8¹⁹⁸⁵`, `pr = 2⁻⁴¹`, which add up to
  `Profile.dAff` (`statConst169`); `firstCellsCover169` (step 11, proved generically).
* **Passive**: `sound169`, `keyS169_eval` (`hk`), `encS169_eval` (`he`, `hS`), `hpad169`
  (`Instance.lean`); `honestFormat169`, `bothTails169`, `outOnto169`.
* The instances are global (`Instance.lean`).
-/

@[expose] public section

namespace QromOT.BatchOTq.Final.Batch169

open QromOT.BatchOT QromOT.BatchOT.Instance QromOT.BatchOT.CorruptSender
open QromOT.BatchOT.CorruptSender.Batch169 (cfg169)
open QromOT.BatchOT.Receiver.Hiding169 (rowHiding169)

/-! ### Receiver -/

/-- `τ ≤ 2⁻²²⁸`. -/
theorem rowHiding169_τ_le : rowHiding169.τ ≤ 2 ^ (-228 : ℤ) := Receiver.Hiding169.tau169_le

theorem rowHiding169_τ_nonneg : 0 ≤ rowHiding169.τ := rowHiding169.τ_nonneg

/-! ### Sender -/

/-- `cfg169` enumerates every row. -/
theorem hrows169 : ∀ i, i ∈ cfg169.rows := Batch169.cfg169_complete.1

/-- `cfg169`'s solver (Gaussian elimination over `𝔽₂`) meets its contract. -/
theorem hsolve169 : cfg169.solve.Correct := Batch169.cfg169_solve_correct

/-- The zero-difference bound at `batch169`: `169 / 2²⁷¹`. -/
theorem zeroBound169 : ZeroBound batch169 (169 / 2 ^ 271) :=
  (Proofs.statBounds_batch169 _ DecBound.decBound_batch169).1

/-- The separation bound at `batch169`: `C(2¹⁶⁹, 2) · 7¹⁹⁸⁵ / 8¹⁹⁸⁵`. -/
theorem sepBound169 : SepBound batch169 ((Nat.choose (2 ^ 169) 2 : ℝ) * 7 ^ 1985 / 8 ^ 1985) :=
  (Proofs.statBounds_batch169 _ DecBound.decBound_batch169).2.1

/-- The rank bound at `batch169`: `2⁻⁴¹`. -/
theorem rankBound169 : RankBound batch169 (1 / 2 ^ 41) :=
  (Proofs.statBounds_batch169 _ DecBound.decBound_batch169).2.2.1

/-- The three constants add up to `Profile.dAff`. -/
theorem statConst169 :
    (169 / 2 ^ 271 + (Nat.choose (2 ^ 169) 2 : ℝ) * 7 ^ 1985 / 8 ^ 1985 + 1 / 2 ^ 41 : ℝ) =
      (Profile.dAff : ℝ) :=
  Proofs.statConst_batch169

/-- The first-flight cover at `batch169` (proved for every `P`). -/
theorem firstCellsCover169 : FirstCellsCover batch169 := Proofs.firstCover batch169

/-! ### Passive -/

/-- **(A1) at `batch169`.** Honest ciphertexts pass the (trivial) format check. -/
theorem honestFormat169 : Passive.HonestFormat batch169 := fun _ _ _ _ _ _ => rfl

/-- **(A2) at `batch169`.** Both tails replaced leave only the label-free head. -/
theorem bothTails169 : Passive.BothTails batch169 rowHiding169 := by
  intro A DU k μ μ' D e v0 v1
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [Passive.hideTails, Receiver.Hiding169.rowHiding169, Receiver.Hiding169.replaceTail,
    h10, ↓reduceIte]
  rfl

/-- **(A3) at `batch169`.** The output map is onto for every seed. -/
theorem outOnto169 : Passive.OutOnto batch169 := Passive.Proofs.outOntoOfSound sound169

end QromOT.BatchOTq.Final.Batch169
