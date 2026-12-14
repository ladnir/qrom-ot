module

public import QromOT.Security.OracleSimulation.Placement
public import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-! # Exact closed-machine substitution from the native action of each placed handler -/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {O O' ι : Type} {L E : ι → Type}
variable (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty L E)

private noncomputable def hostedAction (W R : Type) [Wires W] [Wires O] [Fintype R] [DecidableEq R] :
    (q : _) → StateT (M.State × DeviceState (Wires.card (W ⊕ O)) R Unit) PMF (QPorts W L E q) :=
  fun q s => (ProbOracleComp.runWith (closedHandler (W ⊕ O)) (((M.host W).handle q).run s.1)
    s.2).map fun x => (x.1.1, x.1.2, x.2)

private theorem run_hostedAction {W R α : Type} [Wires W] [Wires O] [Fintype R] [DecidableEq R]
    (Z : ProbOracleComp (QPorts W L E) α) (ρ : DeviceState (Wires.card W) R Unit) :
    M.run Z ρ = M.init.eval.bind fun s =>
      (ProbOracleComp.runWith (hostedAction M W R) Z (s, zeroExtend ρ (Wires.card O))).map Prod.fst := by
  rw [QMachine.run_eq_map_runState, QMachine.runState, ProbOracleComp.runWith_sample_bind,
    PMF.map_bind, PMF.map_bind]
  apply congrArg _
  funext s
  erw [ProbOracleComp.runWith_run_interpret ((M.host W).handle) (closedHandler (W ⊕ O)) Z s _,
    PMF.map_comp, PMF.map_comp]
  rfl

/-- The state map acts only on classical machine memory. Both sides retain the entire final
device state, including the reference, for every wire placement. -/
theorem runEq_of_placed_steps [Wires O] [Wires O']
    (N : QMachine O' (fun _ : Empty => Empty) OracleSpec.empty L E) (p : O ≃ O')
    (f : M.State → N.State) (hinit : M.init.eval.map f = N.init.eval)
    (hstep : ∀ {W R : Type} [Wires W] [Fintype R] [DecidableEq R]
      (q : ι) (e : O' ⊕ L q ↪ W) (s : M.State) (d : DeviceState (Wires.card W) R Unit),
      (ProbOracleComp.runWith (closedHandler W) (ProbOracleComp.simulate
        (wireMap ((Equiv.sumCongr p (Equiv.refl (L q))).toEmbedding.trans e))
        ((M.handle q).run s)) d).map (fun x => ((x.1.1, f x.1.2), x.2)) =
      ProbOracleComp.runWith (closedHandler W) (ProbOracleComp.simulate (wireMap e)
        ((N.handle q).run (f s))) d) : RunEq M N := by
  intro W Ref α _ _ _ Z ρ
  refine (QMachine.place_run M p Z ρ).symm.trans ?_
  let A := QMachine.place M p
  change A.run Z ρ = N.run Z ρ
  rw [run_hostedAction, run_hostedAction, ← hinit, PMF.bind_map]
  apply congrArg _
  funext s
  let rep (x : A.State × DeviceState (Wires.card (W ⊕ O')) Ref Unit) := (f x.1, x.2)
  have hs : ∀ q st, ((hostedAction A W Ref q) st).map (fun x => (x.1, rep x.2)) =
      hostedAction N W Ref q (rep st) := by
    rintro (op | ⟨q, e⟩) ⟨a, d⟩
    · unfold hostedAction
      erw [QMachine.host_handle_inl A W op a, QMachine.host_handle_inl N W op (f a),
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_map]
      simp only [PMF.map_comp]
      rfl
    · have hh := congrArg (PMF.map (fun x => (x.1.1, x.1.2, x.2))) (hstep q (resolve e) a d)
      simp only [hostedAction, A, QMachine.place, StateT.run,
        simulate_wireMap_wireMap, PMF.map_comp] at hh ⊢
      exact hh
  have hz := ProbOracleComp.runWith_map_state (hostedAction A W Ref) (hostedAction N W Ref)
    rep hs Z (s, zeroExtend ρ (Wires.card O'))
  have hh := congrArg (PMF.map Prod.fst) hz
  rw [PMF.map_comp] at hh
  exact hh

end QromOT.BatchOTq.Compact
