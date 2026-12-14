module

public import QromOT.Security.OracleSimulation.Split
public import QromOT.Security.OracleSimulation.PairTable

/-! # Exact replacement of the both-corrupt simulator by two compressed oracle machines -/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Passive QromOT.BatchOTq.Passive.SimP
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable (P : Params) [Nonempty P.Table]

/-- Switching each independent oracle under the relay preserves the complete output law. -/
theorem simBc_eq_simBt (κ : ℕ) :
    RunEq (idealWorld (simBc P) κ Finset.univ) (idealWorld (simBt P) κ Finset.univ) := by
  intro W Ref α _ _ _ Z ρ
  exact (bind_compressed_compressed P κ Z ρ).symm.trans <|
    (RunEq.comp (main_runEq P) (withBind (compressedBind P)) Z ρ).trans <|
    (bind_table_compressed P κ Z ρ).trans <|
    (main_table_compressed P κ Z ρ).symm.trans <|
    (RunEq.comp (bind_runEq P) (withMain (tableMain P)) Z ρ).trans (main_table_table P κ Z ρ)

/-- The concrete compressed simulator agrees with the audited both-corrupt ideal machine for
every program and every reference-entangled initial state. -/
theorem simBc_run (κ : ℕ) :
    RunEq (idealWorld (simBc P) κ Finset.univ) (idealWorld (simB P) κ Finset.univ) := by
  intro W Ref α _ _ _ Z ρ
  exact (simBc_eq_simBt P κ Z ρ).trans (simBt_run P κ Z ρ)

/-- The both-corrupt case of the UC construction with the two compressed oracle registers. -/
theorem bothCase_compact [Nonempty P.Seed] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) :
    BothCase P encS keyS (fun _ => simBc P) := by
  intro AdvQ AdvR LAdv A κ WZ _ Ref _ _ α Z ρ
  exact (bothCase P encS keyS AdvQ AdvR LAdv A κ WZ Ref α Z ρ).trans
    (idealAdv_run_eq (S := fun _ => simBc P) (S' := fun _ => simB P) A κ Finset.univ
      (simBc_run P κ) Z ρ).symm

end QromOT.BatchOTq.Compact
