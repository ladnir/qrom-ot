import QromOT.Efficiency.Reduction.Direct

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOT.FS.Seeded
open QromOT.BatchOT.FS.Domains

set_option backward.isDefEq.respectTransparency false

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

/-- Mathematical view of the four fixed backend tables. No table enumeration
appears in the handlers or in the evaluator implementation. -/
noncomputable def fixedFourTableView (H : Seeded.Hashes P) (k : Dom4 → ℕ)
    (c : (seededFour H k).State) : (Oracles.tables P).State :=
  ((sigmaFamily (fun i => (H.main i).hash) c.1.1,
    KeyMemory.packetPolynomial H.enc H.out H.digest c.1.2),
   H.first.hash c.2.1, H.challenge.hash c.2.2)

noncomputable def fixedDenseFour (H : Seeded.Hashes P) (k : Dom4 → ℕ)
    (c : (seededFour H k).State) :=
  { Oracles.tables P with init := pure (fixedFourTableView H k c) }

omit [Nonempty P.OutSeed] in
theorem fixedFour_run_dense (H : Seeded.Hashes P) (k : Dom4 → ℕ)
    (c : (seededFour H k).State) :
    QMachine.RunEq (fixedFour H k c) (fixedDenseFour H k c) := by
  intro W Ref α _ _ _ Y ρ
  apply QMachine.run_eq_of_map (fixedFour H k c) (fixedDenseFour H k c) (fixedFourTableView H k) _ _ Y ρ
  · exact (PMF.pure_map _ _).symm
  · rintro ((q | q) | q | q) st
    all_goals
      cases q <;> simp only [fixedFour, fixedDenseFour, seededFour, Oracles.tables, Oracles.twoTables,
        QMachine.Parallel.pair, StateT.run, ProbOracleComp.simulate_map,
        ProbOracleComp.simulate_pure, map_pure, Functor.map_map]
      all_goals rfl

theorem fixedKernel_run_dense (keyS : ProbComp P.KeyCoins) (H : Seeded.Hashes P) (B : ℕ)
    (c : (seededFour H (fun _ => 2 * B)).State) (ch : CorruptSender.Lattice.Challenge P) :
    QMachine.RunEq (fixedKernel keyS H B c ch)
      ((KeyMemory.sampleMachine keyS ch).comp (fixedDenseFour H (fun _ => 2 * B) c)) := by
  intro W Ref α _ _ _ Y ρ
  have hi : QMachine.RunEq (fixedKernel keyS H B c ch)
      ((KeyMemory.sampleMachine keyS ch).comp (fixedFour H (fun _ => 2 * B) c)) := by
    intro W Ref α _ _ _ Y ρ
    simp only [QMachine.run_eq_bind, fixedKernel, fixedFour, seededKernel, QMachine.comp,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rfl
  refine (hi Y ρ).trans ?_
  rw [QMachine.run_comp, QMachine.run_comp]
  exact fixedFour_run_dense H _ c _ _

end QromOT.BatchOT.Global.CertifiedFixed
