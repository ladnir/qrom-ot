module

public import QromOT.Security.Receiver.Hidden.Core

/-!
# Steps 5 (Salt) and 7 (Unsalt): instances of `stepSaltFlat`

The rows-end world `Wend` and the hidden world `Whid` are the one-table sides of the rows-end core
`Cend` and the hidden core `Chid` (`SaltFlat.oneWorld`). Steps 5 and 7 move each to its salt side
(`SaltFlat.saltWorld`), where the slice of the out-salt is taken from an independent uniform table
`U` from the activation that sends flight 6 on.

## Main definitions

* `kInitE`, `kInitH`: the initial laws of the two cores. `Δ` is uniform odd; `W` and `oM` are
  uniform.
* `Wend`, `Whid`, `SaltEnd`, `SaltHid`.

## Main results

* `step5`: `|Pr[Wend] − Pr[SaltEnd]| ≤ 2 Qm / √|OutSalt|`.
* `step7`: `|Pr[SaltHid] − Pr[Whid]| ≤ 2 Qm / √|OutSalt|`.
-/

@[expose] public section

namespace QromOT.BatchOTq.Receiver.Hidden

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability
open QromOT.BatchOTq.Receiver.SaltFlat (oneWorld saltWorld stepSaltFlat)
open QromOT.BatchOTq.Receiver.HiddenSpike (OddL WTab)

variable {P : Params}

section Worlds

variable [Nonempty P.Table] [Nonempty (OddL P)] [Nonempty P.Salt] [Nonempty P.OutSalt]

variable (P) in
/-- The law of the rows-end coin: `Δ` uniform odd. -/
noncomputable def xE : ProbComp (OddL P) := ProbComp.uniform (OddL P)

variable (P) in
/-- The law of the hidden coin: `W` and `oM`, uniform and independent. -/
noncomputable def xH : ProbComp (HX P) := do
  let W ← ProbComp.uniform (WTab P)
  let oM ← ProbComp.uniform (Fin P.n → P.M)
  return (W, oM)

variable (P) (R : RowsPart P)

/-- The initial law of the rows-end core. -/
noncomputable abbrev kInitE : ProbComp (HState P R (OddL P)) := kInit R (xE P)

/-- The initial law of the hidden core. -/
noncomputable abbrev kInitH : ProbComp (HState P R (HX P)) := kInit R (xH P)

/-- **The rows-end world**: the one-table side of `Cend`. -/
noncomputable abbrev Wend := oneWorld (Cend P R) (kInitE P R)

/-- The salt side of `Cend`. -/
noncomputable abbrev SaltEnd := saltWorld (Cend P R) (kInitE P R)

/-- The salt side of `Chid`. -/
noncomputable abbrev SaltHid := saltWorld (Chid P R) (kInitH P R)

/-- **The hidden world**: the one-table side of `Chid`. -/
noncomputable abbrev Whid := oneWorld (Chid P R) (kInitH P R)

end Worlds

section Steps

variable [Nonempty P.Table] [Nonempty (OddL P)] [Nonempty P.Salt] [Nonempty P.OutSalt]
  {R : RowsPart P} {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **Step 5, Salt.** -/
theorem step5 (hR : R.Admissible) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {Qm : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (mainCost P)) Y Qm)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((Wend P R).run Y ρ).toOuterMeasure S).toReal -
      (((SaltEnd P R).run Y ρ).toOuterMeasure S).toReal| ≤
      2 * Qm / √(Fintype.card P.OutSalt) :=
  stepSaltFlat (Cend_gated hR) (kInit R (xE P)) (kInitU R (endF P) (xE P)).eval
    (kInit_eval (endF P) (xE P)) Y hQ ρ S

omit [Nonempty (OddL P)] in
/-- **Step 7, Unsalt.** -/
theorem step7 (hR : R.Admissible) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {Qm : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (mainCost P)) Y Qm)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((SaltHid P R).run Y ρ).toOuterMeasure S).toReal -
      (((Whid P R).run Y ρ).toOuterMeasure S).toReal| ≤
      2 * Qm / √(Fintype.card P.OutSalt) := by
  rw [abs_sub_comm]
  exact stepSaltFlat (Chid_gated hR) (kInit R (xH P)) (kInitU R (hidF P) (xH P)).eval
    (kInit_eval (hidF P) (xH P)) Y hQ ρ S

end Steps

end QromOT.BatchOTq.Receiver.Hidden
