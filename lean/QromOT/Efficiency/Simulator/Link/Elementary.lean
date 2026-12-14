import QromOT.Efficiency.Simulator.Link.Budget
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Lowering

/-! # The elementary-instruction boundary of the raw simulator -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedSimElementary

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq SessionRouting Programmable

theorem elementary_arity {k : ℕ} {U : Gate k} (h : Elementary U) : k ≤ 3 := by
  obtain ⟨m,⟨phase,⟨had,t,cs⟩⟩,g,hg,he⟩ := h
  have hsize : g.arity = k := congrArg Sigma.fst he
  rw [← hsize]
  rcases phase with _ | _ <;> rcases had with _ | _ <;>
    rcases cs with _ | ⟨a,_ | ⟨b,_ | cs⟩⟩ <;>
    simp only [PhaseGateCode.toPlacedGate?, GateCode.toPlacedGate?] at hg <;>
    first | contradiction | (split at hg <;> cases hg; first | exact (show 1 ≤ 3 by decide) | exact (show 2 ≤ 3 by decide) | exact (show 3 ≤ 3 by decide))

/-- The legacy raw public read starts with one wide unitary. Its call count
alone does not meet CSLib's elementary-instruction condition. -/
theorem raw_read_not_elementary {J W : Type} {L R : J → Type} {a b : ℕ}
    (e : Fin (a+b) ↪ W) (x : Word a) (hw : 3 < a+b) :
    ¬ OracleComp.QueriesSatisfy IsElementaryReq
      (ReceiverBasisRead.readPublic (OtherL := L) (OtherSpec := R) (b := b) e x) := by
  intro h
  unfold ReceiverBasisRead.readPublic ReceiverBasisRead.readWord at h
  have h' := (OracleComp.QueriesSatisfy.liftBind_iff.mp h).1
  exact (Nat.not_le_of_gt hw) (elementary_arity (U := OracleLayout.xorConstGate (Fin.append x (0 : Word b))) h')

variable {P : Params} {Sid : Type} [Session Sid]

/-- The full-corruption controller performs only a mailbox transition.
Its operation discipline already holds before any rewriting of basis reads. -/
theorem both_elementary (sid : Sid) (k : ℕ) (C : Finset (Fin 2))
    (q : AuthenticatedReceiver.Control P) (m : ((AuthenticatedBoth.relay (P := P) sid).machine k C).State) :
    OracleComp.QueriesSatisfy IsElementaryReq
      ((((AuthenticatedBoth.relay sid).machine k C).handle q).run m) := by
  cases q <;> exact OracleComp.QueriesSatisfy.pure _

end QromOT.BatchOT.Global.CertifiedSimElementary
