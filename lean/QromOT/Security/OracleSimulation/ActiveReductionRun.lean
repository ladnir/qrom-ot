module

public import QromOT.Security.OracleSimulation.ActiveReductionCanonical
public import QromOT.Security.OracleSimulation.PlacedSteps

/-! # The active reduction's joint execution with a fixed lattice world -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.ActiveReduction

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOTq.Sender
  Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params}

abbrev Reg := Empty ⊕ (Empty ⊕ Empty ⊕ Empty) ⊕ Empty

noncomputable def next (d : Data P) (s : Live P) : (q : RIdx P) → RSpec P q × Live P
  | .inl (i,x) => party d s i x
  | .inr (.inl _) => (.inl none, s)
  | .inr (.inr q) => let r := network d s q; (.inr r.1, r.2)

noncomputable def gate (d : Data P) (s : Live P) : (q : RIdx P) →
    ProbOracleComp (ClosedPorts ((Empty ⊕ Empty) ⊕ RLend P q)) Unit
  | .inr (.inr (.ro .mainQuery)) =>
    ProbOracleComp.query (spec := ClosedPorts _) (.inl (mainGateOp P (s.core d).T Function.Embedding.inr))
  | .inr (.inr (.ro .bindQuery)) =>
    ProbOracleComp.query (spec := ClosedPorts _) (.inl (bindGateOp P d.B Function.Embedding.inr))
  | _ => pure ()

abbrev Joint (P : Params) := Data P × Option (Live P)

def toOld (j : Joint P) : Key.RState P × Lattice.Challenge P :=
  let d := j.1
  (match j.2 with
   | none => .pending (d.c.attach d.T d.v d.B)
   | some s => .running (s.core d, d.B), d.ch)

def toSmall (j : Joint P) : (Coins P × Option (Warm P)) × (P.Table × P.Table × P.BindTable) ×
    Lattice.Challenge P := ((j.1.c, j.2.map (Live.warm j.1)), ((j.1.T,j.1.v,j.1.B),j.1.ch))

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
variable (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (law : ProbComp (Lattice.Challenge P)) (κ : ℕ)

noncomputable abbrev audited := (Key.R0 P keyS cfg).comp ((keyWorld P law) κ)
noncomputable abbrev grouped := (controller keyS).comp (world law κ)

noncomputable def joint : Parallel.Closed (Empty ⊕ Empty) (RLend P) (RSpec P) where
  State := Joint P
  init := do
    let ch ← law
    let B ← ProbComp.uniform P.BindTable
    let T ← ProbComp.uniform P.Table
    let v ← ProbComp.uniform P.Table
    let c ← coins keyS
    return (⟨c,T,v,B,ch⟩, none)
  handle q := fun (d, o) => do
    let s := o.getD Live.start
    let _ ← gate d s q
    let r := next d s q
    pure (r.1, (d, some r.2))

theorem old_init : (joint keyS law).init.eval.map toOld = (audited keyS cfg law κ).init.eval := by
  simp only [joint, audited, QMachine.comp, keyWorld, Key.R0, initR_eq,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  rfl

theorem small_init : (joint keyS law).init.eval.map toSmall = (grouped keyS law κ).init.eval := by
  simp only [joint, grouped, world, QMachine.comp, Parallel.keepRight, tripleTables,
    Parallel.pair, tableMain, tableBind, RoutedOracle.TableRO, controller, keyWorld,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, PMF.bind_map]
  apply congrArg _
  funext ch
  apply congrArg _
  funext B
  exact PMF.bind_comm _ _ _

omit [Nonempty P.Seed] in
theorem flat_step (d : Data P) (s : Live P) (q : RIdx P) :
    ((flatCore P cfg HybCfg.h2.knobs q).run (s.core d,d.B)) =
      (do let _ ← gate d s q
          let r := next d s q
          pure (r.1, (r.2.core d,d.B))) := by
  rcases q with ⟨i,x⟩ | a | z
  · have h := party_core d s i x
    exact congrArg (fun r => (pure (r.1, (r.2,d.B)) :
      ProbOracleComp (ClosedPorts ((Empty ⊕ Empty) ⊕ RLend P (.inl (i,x)))) _)) h.symm
  · rfl
  · cases z with
    | ro o => cases o <;> rfl
    | inject | deliver | read =>
      simp only [flatCore, StateT.run, network_core, ProbOracleComp.sample_pure, map_pure]
      rfl

theorem joint_old : RunEq (joint keyS law) (audited keyS cfg law κ) := by
  intro W Ref α _ _ _ Z ρ
  apply QMachine.run_eq_of_map _ _ toOld (old_init keyS cfg law κ).symm _ Z ρ
  rintro q ⟨d,o⟩
  erw [Key.R0_comp_handle]
  have ht : Key.flatOf (toOld (d,o)).1 d.ch = ((o.getD Live.start).core d,d.B) := by
    cases o with
    | none => exact (core_start d).symm
    | some s => rfl
  change _ = (fun x => (x.1, Key.RState.running x.2, d.ch)) <$>
    ((flatCore P cfg HybCfg.h2.knobs q).run (Key.flatOf (toOld (d,o)).1 d.ch))
  rw [ht, flat_step]
  change (fun x => (x.1, toOld x.2)) <$>
    (gate d (o.getD Live.start) q >>= fun _ =>
      pure ((next d (o.getD Live.start) q).1, d, some (next d (o.getD Live.start) q).2)) = _
  rw [map_bind, map_bind]
  rfl

end QromOT.BatchOTq.Compact.ActiveReduction
