import QromOT.Efficiency.Simulator.Link.LowerRun
import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedSimLowerEq

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open CertifiedSimLowerRun

variable {O OB ιI ιJ ιE : Type} {LI I : ιI → Type} {LJ J : ιJ → Type} {LE E : ιE → Type}

abbrev Activation (M : QMachine O LI I LE E) :=
  (q : ιE) → StateT M.State (ProbOracleComp (QPorts (O ⊕ LE q) LI I)) (E q)

def patch (M : QMachine O LI I LE E) (handle : Activation M) :
    QMachine O LI I LE E := { M with handle }

def Equivalent (M : QMachine O LI I LE E) (handle : Activation M) : Prop :=
  ∀ q s {τ : Type} (h : Handler (O ⊕ LE q) τ LI I) (_hp : Physical h) t,
    ProbOracleComp.runWith h ((handle q).run s) t =
      ProbOracleComp.runWith h ((M.handle q).run s) t

theorem lower (M : QMachine O LI I LE E) : Equivalent M (CertifiedSimLowerController.machine M).handle :=
  @fun q s _ h hp t => CertifiedSimLower.runWith_replace BasisGates.load h hp ((M.handle q).run s) t

theorem comp_right (M : QMachine O LJ J LE E) (handle : Activation M) (hM : Equivalent M handle)
    (B : QMachine OB LI I LJ J) :
    Equivalent (M.comp B) (((patch M handle).comp B).handle) := by
  intro q st τ h hp t
  rw [QMachine.comp_handle_run_below, QMachine.comp_handle_run_below,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_map, Machine.runWith_runFrom,
    Machine.runWith_runFrom]
  let below := B.below O (Function.Embedding.refl ((O ⊕ OB) ⊕ LE q))
  let f : O ⊕ LE q ↪ (O ⊕ OB) ⊕ LE q := compWires
  have hd (op : QOp (O ⊕ LE q)) s : (below.handle (.inl op)).run s =
      (fun r => (r,s)) <$> ProbOracleComp.query (spec := QPorts ((O ⊕ OB) ⊕ LE q) LI I)
        (.inl (op.map f)) := by
    rw [QMachine.below_handle_inl]
    rfl
  change PMF.map _ (PMF.map _ (ProbOracleComp.runWith (stack below h) _ (st.2,t))) =
    PMF.map _ (PMF.map _ (ProbOracleComp.runWith (stack below h)
      ((M.handle q).run st.1) (st.2,t)))
  change PMF.map _ (PMF.map _ (ProbOracleComp.runWith (stack below h) ((handle q).run st.1) (st.2,t))) = _
  rw [hM q st.1 (stack below h) (stack_physical below h f hd hp)]
  rfl

theorem run_eq (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (handle : Activation M) (hM : Equivalent M handle)
    {W Ref α : Type} [Wires O] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts W LE E) α) (ρ : DeviceState (Wires.card W) Ref Unit) :
    (patch M handle).run Z ρ = M.run Z ρ := by
  have hc : (patch M handle).closedCall W Ref = M.closedCall W Ref := by
    funext q st
    rcases q with op | ⟨j,e⟩
    · rw [QMachine.closedCall_inl, QMachine.closedCall_inl]
    · rw [QMachine.closedCall_inr, QMachine.closedCall_inr]
      simp only [ProbOracleComp.runWith_simulate (handler := wireMap (resolve e))]
      apply congrArg (PMF.map _)
      exact hM j st.1 _ (relabel_physical _ _ (resolve e) (fun _ => rfl) (closed_physical _)) st.2
  rw [QMachine.run_eq_closedCall, QMachine.run_eq_closedCall, hc]
  rfl

end QromOT.BatchOT.Global.CertifiedSimLowerEq
