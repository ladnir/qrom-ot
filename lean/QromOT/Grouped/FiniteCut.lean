import QromOT.Grouped.SceneLaw
import CslibFrontier.Probability.PMF.Map

/-! # Finiteness of reachable continuations for a fixed closed program

This is a statement about the support of one run. The advice and the
residual quantum states themselves can range over arbitrary density matrices.
-/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

variable {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

theorem device_finite (op : QOp W) (ρ : Device W Ref) :
    (closedHandler W (.inl op) ρ).support.Finite := by
  rcases op with ⟨k,e,u|_⟩
  · simp [closedHandler,qHandler]
  · simp only [closedHandler,qHandler,DeviceState.measure,PMF.support_bindOnSupport,
      PMF.support_pure]
    exact Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_singleton _

theorem cut_finite (Y : ProbOracleComp (ClosedPorts W) α) (ρ : Device W Ref) :
    (ProbOracleComp.runWith (closedHandler W) Y ρ).support.Finite := by
  induction Y using ProbOracleComp.induction generalizing ρ with
  | pure a => simp
  | sample_bind n next ih =>
    rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,PMF.bind_map,PMF.support_bind]
    exact Set.finite_iUnion fun a => Set.finite_iUnion fun _ => ih a ρ
  | query_bind q next ih =>
    rcases q with op|⟨e,_⟩
    · rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.support_bind]
      exact (device_finite op ρ).biUnion (fun a _ => ih a.1 a.2)
    · exact e.elim

theorem finite_rep (p : PMF α) (h : p.support.Finite) :
    ∃ (Ω : Type) (_ : Fintype Ω) (q : PMF Ω) (f : Ω → α), p = q.map f := by
  classical
  let a : p.support := p.support_nonempty.to_subtype.some
  let r : α → p.support := fun x => if hx : x ∈ p.support then ⟨x,hx⟩ else a
  refine ⟨p.support,h.fintype,p.map r,Subtype.val,?_⟩
  rw [PMF.map_comp]
  exact (Cslib.Probability.PMF.map_congr_on_support _ _ id (by
    intro x hx; simp only [Function.comp_apply,r,dite_eq_left hx,id_eq])).trans (PMF.map_id p) |>.symm

end QromOT.BatchOT.Grouped.Shape.Encoding
