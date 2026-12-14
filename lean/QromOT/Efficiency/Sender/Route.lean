import QromOT.Efficiency.Sender.Seeded

/-! The corrupt-sender port adapter preserves the seeded kernel's workspace. -/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedSender

open QromOT.BatchOTq Cslib Cslib.Quantum CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open FS (CutLend CutReply RoutedReply senderCall)
variable {P : Params}

private theorem runMap {ι σ α β : Type} {spec : ι → Type} (f : α → β)
    (x : StateT σ (ProbOracleComp spec) α) (s : σ) :
    (f <$> x).run s = (fun p => (f p.1, p.2)) <$> x.run s := StateT.run_map f x s

theorem senderProgram {O W α : Type}
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty (CutLend P) (CutReply P))
    (Z : ProbOracleComp (QPorts W (FS.SenderSim.RL P) (RoutedReply P)) α) (s : M.State) :
    (((M.routeCorrupt {0}).host W).runFrom Z s) =
      (M.host W).runFrom (ProbOracleComp.simulate senderCall Z) s := by
  have h := Machine.runFrom_simulate_left (M.host W) ((M.routeCorrupt {0}).host W) id
    senderCall (fun i => ProbOracleComp.query i) (fun q t => ?_) Z s
  · erw [ProbOracleComp.simulate_query_self, Prod.map_id, id_map] at h
    exact h.symm
  · erw [ProbOracleComp.simulate_query_self, Prod.map_id, id_map]
    rcases q with op | ⟨(⟨i,x⟩ | ⟨i,x⟩ | q),e⟩
    · exact Machine.runFrom_query _ _ _
    · by_cases h : i = 0
      · simp only [senderCall,h,↓reduceIte]
        erw [QMachine.host_handle_inr,QMachine.routeCorrupt_handle_inl_of_mem _ _ (by simpa using h)]
        rfl
      · simp only [senderCall,h,↓reduceIte]
        erw [Machine.runFrom_query,QMachine.host_handle_inr,QMachine.host_handle_inr,QMachine.routeCorrupt_handle_inl_of_notMem _ _ (by simpa using h)]
        rfl
    · by_cases h : i = 0
      · simp only [senderCall,h,↓reduceIte]
        erw [Machine.runFrom_map,Machine.runFrom_query,QMachine.host_handle_inr,QMachine.host_handle_inr,QMachine.routeCorrupt_handle_inr_inl_of_mem _ _ (by simpa using h),
          runMap,ProbOracleComp.simulate_map]
        rfl
      · simp only [senderCall,h,↓reduceIte]
        erw [QMachine.host_handle_inr,QMachine.routeCorrupt_handle_inr_inl_of_notMem _ _ (by simpa using h)]
        rfl
    · simp only [senderCall]
      erw [Machine.runFrom_map,Machine.runFrom_query,QMachine.host_handle_inr,QMachine.host_handle_inr,QMachine.routeCorrupt_handle_inr_inr,
        runMap,ProbOracleComp.simulate_map]
      rfl

theorem senderRun {O W Ref α : Type} [Wires O] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty (CutLend P) (CutReply P))
    (Z : ProbOracleComp (QPorts W (FS.SenderSim.RL P) (RoutedReply P)) α)
    (ψ : DeviceState (Wires.card W) Ref Unit) :
    (M.routeCorrupt {0}).run Z ψ = M.run (ProbOracleComp.simulate senderCall Z) ψ := by
  rw [QMachine.run_eq_bind,QMachine.run_eq_bind]
  congr 1
  funext s
  erw [senderProgram M Z s]
  rfl



end QromOT.BatchOT.Global.CertifiedSender
