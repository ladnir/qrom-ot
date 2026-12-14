module

public import QromOT.Protocol.Interactive.Machine
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

/-!
# Call budgets of the coin samplers

The call budgets of the samplers of `Protocol/Machine.lean` (`sampleVec`, `samplePi`, `drawOpt`)
and of a private sample, which the simulators and the reductions had each proved as copies. Each is
stated once here, in the namespace `QromOT.BatchOTq`.

## Main results

* `uniform_isQueryBounded`, `drawOpt_isQueryBounded`: one call.
* `isQueryBounded_sample`: a private sample costs the calls of the sampled program.
* `sampleVec_isQueryBounded`, `samplePi_isQueryBounded`: independent draws.
* `sendCoinsS_isQueryBounded`: the sender's coins.
-/

@[expose] public section

namespace QromOT.BatchOTq

open Cslib
open OracleComp (IsQueryBounded IsCostBounded)

/-- A uniform draw is one call. -/
theorem uniform_isQueryBounded (α : Type) [Fintype α] [Nonempty α] :
    IsQueryBounded (ProbComp.uniform α) 1 :=
  IsCostBounded.liftBind _ _ 0 fun _ => .pure _ 0

/-- A lazy coin is at most one call. -/
theorem drawOpt_isQueryBounded {α : Type} [Fintype α] [Nonempty α] (o : Option α) :
    IsQueryBounded (drawOpt o) 1 := by
  cases o with
  | none => exact uniform_isQueryBounded α
  | some a => exact .pure _ _

/-- A private sample costs the calls of the sampled program. -/
theorem isQueryBounded_sample {Q : Type} {spec : Q → Type} {α : Type} {p : ProbComp α} {c : ℕ}
    (h : IsQueryBounded p c) : IsQueryBounded (ProbOracleComp.sample (spec := spec) p) c := by
  rw [ProbOracleComp.sample, OracleComp.substitute_eq_interpret]
  exact h.interpret fun _ => IsCostBounded.query _

/-- `k` independent draws of a program of `c` calls make `k * c` calls. -/
theorem sampleVec_isQueryBounded {α : Type} {S : ProbComp α} {c : ℕ} (hS : IsQueryBounded S c) :
    ∀ k, IsQueryBounded (sampleVec S k) (k * c)
  | 0 => .pure _ _
  | k + 1 => by
    refine (hS.bind fun _ => (sampleVec_isQueryBounded hS k).bind fun _ =>
      IsCostBounded.pure _ 0).mono ?_
    rw [Nat.succ_mul]
    omega

/-- Independent draws over a finite type. -/
theorem samplePi_isQueryBounded {ι α : Type} [Fintype ι] {S : ProbComp α} {c : ℕ}
    (hS : IsQueryBounded S c) : IsQueryBounded (samplePi (ι := ι) S) (Fintype.card ι * c) :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (sampleVec_isQueryBounded hS _)

/-- The sender's coins: six uniform draws and the encryption coins of every row. -/
theorem sendCoinsS_isQueryBounded {P : QromOT.BatchOT.Params} [Nonempty {Δ : P.L // P.π Δ = 1}]
    [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] {encS : ProbComp P.EncCoins}
    {c : ℕ} (hc : IsQueryBounded encS c) :
    IsQueryBounded (sendCoinsS P encS) (Fintype.card P.Row * c + 6) := by
  have u := uniform_isQueryBounded
  have he := samplePi_isQueryBounded (ι := P.Row) hc
  exact ((u _).bind fun _ => (u _).bind fun _ => (u _).bind fun _ => (u _).bind fun _ =>
    (u _).bind fun _ => he.bind fun _ => (u _).bind fun _ => IsCostBounded.pure _ 0).mono
    (by omega)

end QromOT.BatchOTq
