module

public import QromOT.Security.Passive.SimP.Both
public import QromOT.Security.OracleSimulation.Transfer

/-! # Factoring the two flight slots from the oracle in the both-corrupt ideal world -/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Passive QromOT.BatchOTq.Passive.SimP
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable (P : Params)

/-- The two messages retained by the network when both parties are corrupted. -/
structure Slots where
  /-- Last flight injected for the sender. -/
  sout : Option (Flight P)
  /-- Last flight injected for the receiver. -/
  rout : Option (Flight P)

/-- The both-corrupt routed interface with the oracle ports as imports. -/
noncomputable def bothRelay : QMachine Empty (RO.lend P) (RO.reply P) (RLend P) (RSpec P) where
  State := Slots P
  init := pure ⟨none, none⟩
  handle
    | .inl _ => fun s => pure (none, s)
    | .inr (.inl _) => fun s => pure (.inl none, s)
    | .inr (.inr (.deliver _)) => fun s => pure (.inr none, s)
    | .inr (.inr (.read i)) => fun s => pure (.inr (if i = 0 then s.sout else s.rout), s)
    | .inr (.inr (.inject i m)) => fun s =>
      pure (.inr none, if i = 0 then { s with sout := some m } else { s with rout := some m })
    | .inr (.inr (.ro q)) => fun s => do
      let _ ← ProbOracleComp.query (spec := ROPorts P (Empty ⊕ LN P (.ro q)))
        (.inr ⟨q.toPort P, Function.Embedding.inr⟩)
      return (.inr none, s)

/-- One activation of the relay makes at most one call. -/
theorem bothRelay_isBounded : (bothRelay P).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, ?_⟩
  intro q s
  rcases q with p | p | q
  · exact .pure _ _
  · exact .pure _ _
  · cases q with
    | deliver _ => exact .pure _ _
    | read _ => exact .pure _ _
    | inject _ _ => exact .pure _ _
    | ro _ =>
      exact ((OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by omega)

/-- Reassemble the state of the audited ideal machine, whose functionality stays at its start. -/
def inlineBoth (s : Slots P × RO.State P) : BSt P × BatchState P :=
  (⟨s.2.1, s.2.2, s.1.sout, s.1.rout⟩, {})

variable [Nonempty P.Table]

/-- Sampling the two tables in the backend induces the simulator's initial law. -/
theorem bothRelay_init (κ : ℕ) :
    (WidB P κ).init.eval = ((bothRelay P).comp (ro P)).init.eval.map (inlineBoth P) := by
  change (((pure {} : ProbComp (BatchState P)) >>= fun sF =>
    (simB P).init >>= fun s => pure (s, sF)) : ProbComp _).eval = _
  simp only [simB, bothRelay, QMachine.comp, ro, RO.init, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, inlineBoth]

/-- For every pair of slot contents and tables, one activation agrees as an oracle program. -/
theorem bothRelay_handle (κ : ℕ) (q : PIdx P) (s : Slots P × RO.State P) :
    (fun x => (x.1, inlineBoth P x.2)) <$> (((bothRelay P).comp (ro P)).handle q).run s =
      ((WidB P κ).handle q).run (inlineBoth P s) := by
  obtain ⟨slots, tables⟩ := s
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · rcases fin_two_cases i with rfl | rfl <;> rfl
  · rcases fin_two_cases i with rfl | rfl <;> rfl
  · cases q with
    | deliver i => rfl
    | read i => rfl
    | inject i m => rcases fin_two_cases i with rfl | rfl <;> rfl
    | ro c => cases c <;> rfl

/-- Factoring out the two tables preserves every environment program's distribution, including
programs whose lent query registers are entangled with a reference. -/
theorem bothRelay_run (κ : ℕ) {WZ Ref α : Type} [Wires WZ] [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ((bothRelay P).comp (ro P)).run Z ρ = (WidB P κ).run Z ρ :=
  QMachine.run_eq_of_map _ _ (inlineBoth P) (bothRelay_init P κ) (bothRelay_handle P κ) Z ρ

/-- An implementation of the four oracle ports with the same run law can replace the table
backend even if it uses a different private quantum register. -/
theorem bothRelay_replace {O : Type} [Wires O]
    (B : QMachine O (fun _ : Empty => Empty) OracleSpec.empty (RO.lend P) (RO.reply P))
    (h : RunEq B (ro P)) (κ : ℕ) : RunEq ((bothRelay P).comp B) (WidB P κ) := by
  intro W Ref α _ _ _ Z ρ
  exact (h.comp (bothRelay P) Z ρ).trans (bothRelay_run P κ Z ρ)

/-- The ideal execution with the audited simulator runs as the adversary in front of the relay
and the table oracle. The adversary can keep and act on its own quantum register. -/
theorem bothRelay_ideal {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type}
    (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ) :
    RunEq
      ((((A κ Finset.univ).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((bothRelay P).comp (ro P))))
      (qExecMachine (idealProtocol P) (idealAdv A (fun _ => simB P)) κ Finset.univ) := by
  intro W Ref α _ _ _ Z ρ
  have h : RunEq ((bothRelay P).comp (ro P)) (WidB P κ) := fun Y σ => bothRelay_run P κ Y σ
  refine (h.comp ((A κ Finset.univ).liftRight _ _) Z ρ).trans ?_
  change _ = (((((A κ Finset.univ).comp (simB P)).liftRight _ _).comp _).run Z ρ)
  rw [QMachine.liftRight_comp]
  exact (QMachine.run_comp_assoc _ _ _ Z ρ).symm

end QromOT.BatchOTq.Compact
