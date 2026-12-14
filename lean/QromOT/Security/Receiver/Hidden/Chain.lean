module

public import QromOT.Security.Receiver.Hidden.LazyU

/-!
# Steps 5–7 of the corrupt-receiver chain: from the rows-end world to the hidden world

* `step5` (Salt): `Wend` → `SaltEnd`, `2 Qm / √|OutSalt|`.
* `step6` (Hidden, merged): `SaltEnd` → `SaltHid`, `2 Qm / √|OddL|`. `SaltEnd` is side A of the
  coupled machine (`saltEnd_eq_LZ`, `CMA_eq_LZ`), `SaltHid` its side B (`saltHid_eq_CMB`), and the
  two sides are within `2 Qm / √|OddL|` (`step6_core`).
* `step7` (Unsalt): `SaltHid` → `Whid`, `2 Qm / √|OutSalt|`.

## Main results

* `step6`, `wend_whid`: `|Pr[Wend] − Pr[Whid]| ≤ 4 Qm / √|OutSalt| + 2 Qm / √|OddL|` for every
  admissible rows part, every program `Y` whose coherent main-table queries are at most `Qm`, every
  state `ρ` of its wires and every event `S`.
-/

@[expose] public section

namespace QromOT.BatchOTq.Receiver.Hidden

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability
open QromOT.BatchOTq.Receiver.HiddenSpike (OddL)

variable {P : Params} [Nonempty P.Table] [Nonempty (OddL P)] [Nonempty P.Salt] [Nonempty P.OutSalt]
  {R : RowsPart P} {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **Step 6, Hidden (merged).** -/
theorem step6 (hR : R.Admissible) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {Qm : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (mainCost P)) Y Qm)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((SaltEnd P R).run Y ρ).toOuterMeasure S).toReal -
      (((SaltHid P R).run Y ρ).toOuterMeasure S).toReal| ≤
      2 * Qm / √(Fintype.card (OddL P)) := by
  rw [saltEnd_eq_LZ, ← CMA_eq_LZ hR, saltHid_eq_CMB]
  exact step6_core Y hQ ρ S

/-- **Steps 5–7: the rows-end world and the hidden world.** -/
theorem wend_whid (hR : R.Admissible) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    {Qm : ℕ} (hQ : OracleComp.IsCostBounded (portCost (mainCost P)) Y Qm)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((Wend P R).run Y ρ).toOuterMeasure S).toReal -
      (((Whid P R).run Y ρ).toOuterMeasure S).toReal| ≤
      4 * Qm / √(Fintype.card P.OutSalt) + 2 * Qm / √(Fintype.card (OddL P)) := by
  calc _ ≤ |(((Wend P R).run Y ρ).toOuterMeasure S).toReal -
          (((SaltEnd P R).run Y ρ).toOuterMeasure S).toReal| +
        (|(((SaltEnd P R).run Y ρ).toOuterMeasure S).toReal -
          (((SaltHid P R).run Y ρ).toOuterMeasure S).toReal| +
        |(((SaltHid P R).run Y ρ).toOuterMeasure S).toReal -
          (((Whid P R).run Y ρ).toOuterMeasure S).toReal|) :=
        (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_le _ _ _))
    _ ≤ 2 * Qm / √(Fintype.card P.OutSalt) +
        (2 * Qm / √(Fintype.card (OddL P)) + 2 * Qm / √(Fintype.card P.OutSalt)) :=
        add_le_add (step5 hR Y hQ ρ S) (add_le_add (step6 hR Y hQ ρ S) (step7 hR Y hQ ρ S))
    _ = _ := by ring

end QromOT.BatchOTq.Receiver.Hidden
