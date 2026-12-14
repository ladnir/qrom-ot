import QromOT.Efficiency.Oracle.Gate.Clean
import QromOT.Global.Sender.WideFlat
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Closed

/-! # Reusing clean private wires throughout an adaptive execution -/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedGate
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open OracleComp (IsCostBounded)
open ReceiverIndependentProgramming

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {I W Ref α : Type} {L E : I → Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    {s : ℕ}

abbrev Closed (O : Type) (L E : I → Type) :=
  QMachine O (fun _ : Empty => Empty) OracleSpec.empty L E

abbrev Device (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] :=
  DeviceState (Wires.card W) Ref Unit

def pad {σ τ : Type} (store : σ → τ) (s : ℕ) (u : σ × Device W Ref) :
    τ × Device (W ⊕ Fin s) Ref :=
  (store u.1,zeroExtend u.2 s)

private theorem pad_device (M : Closed Empty L E) (N : Closed (Fin s) L E)
    (store : M.State → N.State) (x : M.State) (ρ : Device W Ref) (op : QOp W) :
    N.closedCall W Ref (.inl op) (pad store s (x,ρ)) =
      (M.closedCall W Ref (.inl op) (x,ρ)).map (Prod.map id (pad store s)) := by
  rw [QMachine.closedCall_inl, QMachine.closedCall_inl, PMF.map_comp]
  erw [SenderWideFlat.closed_empty op ρ, ← closedHandler_zeroExtend (P := Fin s) op ρ]
  rw [PMF.map_comp]
  rfl

/-- Appending workspace to a machine preserves all adaptive caller outputs.
The potential counts the accumulated size of the persistent correction list.
The step hypothesis only has to hold where the remaining input fits the budget. -/
theorem run_pad (M : Closed Empty L E) (N : Closed (Fin s) L E)
    (store : M.State → N.State) (init : N.init.eval = M.init.eval.map store)
    (price : I → ℕ) (size : M.State → ℕ) (limit : ℕ)
    (fresh : ∀ x ∈ M.init.eval.support, size x = 0)
    (step : ∀ i (e : L i ↪ W) (x : M.State) (ρ : Device W Ref),
      size x + price i ≤ limit →
      N.closedCall W Ref (.inr ⟨i,e⟩) (pad store s (x,ρ)) =
        (M.closedCall W Ref (.inr ⟨i,e⟩) (x,ρ)).map (Prod.map id (pad store s)))
    (growth : ∀ i (e : L i ↪ W) (x : M.State) (ρ : Device W Ref),
      size x + price i ≤ limit → ∀ r ∈ (M.closedCall W Ref (.inr ⟨i,e⟩) (x,ρ)).support,
        size r.2.1 ≤ size x + price i)
    {Y : ProbOracleComp (QPorts W L E) α} (h : IsCostBounded (portCost price) Y limit)
    (ρ : Device W Ref) :
    N.run Y ρ = M.run Y ρ := by
  rw [QMachine.run_eq_closedCall, QMachine.run_eq_closedCall, init, PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro x hx
  have go {Z : ProbOracleComp (QPorts W L E) α} {n : ℕ} (hz : IsCostBounded (portCost price) Z n)
      (y : M.State) (d : Device W Ref) (hy : size y + n ≤ limit) :
      (ProbOracleComp.runWith (N.closedCall W Ref) Z (pad store s (y,d))).map Prod.fst =
        (ProbOracleComp.runWith (M.closedCall W Ref) Z (y,d)).map Prod.fst := by
    induction hz generalizing y d with
    | pure a n => simp only [ProbOracleComp.runWith_pure,PMF.pure_map]
    | liftBind q k m _ ih =>
      rcases q with j | (op | ⟨i,e⟩)
      · change PMF.map _ (((ProbComp.unifOracle j).map (·,pad store s (y,d))).bind _) =
          PMF.map _ (((ProbComp.unifOracle j).map (·,(y,d))).bind _)
        rw [PMF.bind_map,PMF.bind_map,PMF.map_bind,PMF.map_bind]
        exact congrArg _ (funext fun a => ih a y d hy)
      · change PMF.map _ ((N.closedCall W Ref (.inl op) (pad store s (y,d))).bind _) =
          PMF.map _ ((M.closedCall W Ref (.inl op) (y,d)).bind _)
        rw [pad_device, PMF.bind_map, PMF.map_bind, PMF.map_bind]
        apply Probability.PMF.bind_congr_on_support
        intro a ha
        rw [QMachine.closedCall_inl] at ha
        rw [PMF.support_map] at ha
        obtain ⟨b,_,rfl⟩ := ha
        exact ih b.1 y b.2 hy
      · change PMF.map _ ((N.closedCall W Ref (.inr ⟨i,e⟩) (pad store s (y,d))).bind _) =
          PMF.map _ ((M.closedCall W Ref (.inr ⟨i,e⟩) (y,d)).bind _)
        simp only [portCost] at hy
        have hfit : size y + price i ≤ limit := by omega
        rw [step i e y d hfit, PMF.bind_map,PMF.map_bind,PMF.map_bind]
        apply Probability.PMF.bind_congr_on_support
        rintro ⟨a,y',d'⟩ ha
        have hg : size y' ≤ size y + price i := growth i e y d hfit _ ha
        exact ih a y' d' (by omega)
  have h0 : zeroExtend ρ (Wires.card Empty) = ρ := zeroExtend_none _
  erw [h0]
  exact go h x ρ (by rw [fresh x hx, zero_add])

end QromOT.BatchOT.Global.CertifiedGate
