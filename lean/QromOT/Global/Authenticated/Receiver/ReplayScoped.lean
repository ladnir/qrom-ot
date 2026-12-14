import QromOT.Global.Authenticated.Receiver.ReplayNative

/-! # From an installed authenticated machine to its native replay handler -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.AuthReceiverReplayMatch

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped outside)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open QromOT.BatchOTq AuthenticatedLayout AuthReceiverReplay

variable {P : Params} {Sid J τ O W Ref : Type} [Session Sid] [DecidableEq Sid]
  {L R : J → Type} [Wires W] [Wires O] [Fintype Ref] [DecidableEq Ref]

variable {t : Sid} {C : Finset (Fin 2)}
variable (M : NativeMachine P Sid O L R) (repr : τ × Bank P Sid → M.State)

/-- The setup activations of the installed machine access only its bank.
State representation may include fixed routing or relay state. -/
structure ScopedSetupLaws (t : Sid) (C : Finset (Fin 2)) (ok : τ × Bank P Sid → Prop) : Prop where
  eval : ∀ c u g, ok (u,g) →
    (((M.handle (.inr (c,.eval))).run (repr (u,g)))) = (do
      WriteExecution.evalOn Function.Embedding.inr (xorGate (bankAnswer g))
      pure ((),repr (u,g)))
  program : ∀ c w u g, ok (u,g) →
    (((M.handle (.inr (c,.program w))).run (repr (u,g)))) =
      let r := g.program c w
      pure (r.1, repr (u,r.2))
  keepProgram : ∀ (c : Cslib.Crypto.Protocols.UC.GlobalPort.Caller (Position Sid 2)) w u g, c ∈ outside (held t 2) Position.party C → ok (u,g) → ok (u,(g.program c w).2)

set_option maxHeartbeats 1000000 in
theorem closedCall_native_scoped {ok : τ × Bank P Sid → Prop}
    (setup : ScopedSetupLaws M repr t C ok)
    (step : ∀ j, τ × Bank P Sid → PMF (R j × τ × Bank P Sid))
    (classicalStep : ClassicalLaw (W := W) (Ref := Ref) M repr step ok)
    (q : Query P Sid W L) (st : Runtime W Ref (τ × Bank P Sid)) (h : ok st.1) :
    (nativeHandler step q st).map (Prod.map id (placeState M repr)) =
      QMachine.closedCall M W Ref q (placeState M repr st) := by
  obtain ⟨⟨u,g⟩,ρ⟩ := st
  rcases q with op | ⟨j | ⟨c, _ | w⟩,e⟩
  · rw [QMachine.closedCall_inl]
    simp only [nativeHandler, PMF.map_comp, placeState, Function.comp_def, Prod.map_apply, id_eq]
    have hc := closedHandler_zeroExtend (P := O) op ρ
    have hm := congrArg (PMF.map (fun (r,ρ') => (r,repr (u,g),ρ'))) hc
    simp only [PMF.map_comp, Function.comp_def] at hm
    exact hm
  · rw [classicalStep j e u g ρ h]
    simp only [nativeHandler, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
  · rw [QMachine.closedCall_inr, show (placeState M repr ((u,g),ρ)).1 = repr (u,g) from rfl,
      setup.eval c u g h]
    simp only [nativeHandler, placeState, WriteExecution.evalOn, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query, wireMap, QOp.map,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, closedHandler_unitary,
      ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.pure_map, Prod.map_apply, id_eq]
    have he : (Function.Embedding.inr : Scratch P Sid ↪ O ⊕ Scratch P Sid).trans (resolve e) =
        e.trans (Function.Embedding.inl : W ↪ W ⊕ O) := by
      ext i
      rfl
    rw [he, trans_inl_wiresEquiv, zeroExtend_evolve_place]
    rfl
  · rw [QMachine.closedCall_inr, show (placeState M repr ((u,g),ρ)).1 = repr (u,g) from rfl,
      setup.program c w u g h]
    simp only [nativeHandler, placeState, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure,
      PMF.pure_map, Prod.map_apply, id_eq]


/-- A scoped caller preserves the endpoint invariant even when unauthorized
direct writes would break it. -/
theorem runFrom_native_scoped {ok : τ × Bank P Sid → Prop} {α : Type}
    (setup : ScopedSetupLaws M repr t C ok)
    (step : ∀ j, τ × Bank P Sid → PMF (R j × τ × Bank P Sid))
    (classicalStep : ClassicalLaw (W := W) (Ref := Ref) M repr step ok)
    (keep : ∀ j st r st', ok st → (r,st') ∈ (step j st).support → ok st')
    (Y : ProbOracleComp (WidePorts P Sid W L R) α)
    (hY : Y.QueriesSatisfy (permitted t C))
    (st : τ × Bank P Sid) (ρ : DeviceState (Wires.card W) Ref Unit) (hok : ok st) :
    (ProbOracleComp.runWith (nativeHandler step) Y (st,ρ)).map Prod.fst =
      (ProbOracleComp.runWith (QMachine.closedCall M W Ref) Y (placeState M repr (st,ρ))).map Prod.fst := by
  have h := ProbOracleComp.runWith_map_fst_simulation_of_queries (nativeHandler step)
    (QMachine.closedCall M W Ref) (PMF.pure ∘ placeState M repr) (permitted t C)
      (fun st => ok st.1) ?_ (fun q st _ hs => by
        simp only [Function.comp_def, PMF.pure_map, PMF.pure_bind]
        exact closedCall_native_scoped M repr setup step classicalStep q st hs) Y (st,ρ) hY hok
  · simp only [Function.comp_def, PMF.pure_bind] at h
    exact h
  · intro q x hq hx r x' hm
    obtain ⟨⟨u,g⟩,ρ₀⟩ := x
    rcases q with op | ⟨j | ⟨c, _ | w⟩,e⟩
    · obtain ⟨⟨a,ρ'⟩,_,he⟩ := (PMF.mem_support_map_iff ..).mp hm
      cases he
      exact hx
    · obtain ⟨⟨a,u',g'⟩,hh,he⟩ := (PMF.mem_support_map_iff ..).mp hm
      have hp := keep j (u,g) a (u',g') hx hh
      cases he
      exact hp
    · have he := (PMF.mem_support_pure_iff ..).mp hm
      cases he
      exact hx
    · have he := (PMF.mem_support_pure_iff ..).mp hm
      cases he
      exact setup.keepProgram c w u g hq hx

/-- Initialize and run the stock native endpoint against a scoped caller.
Only admissible writes have to preserve its invariant. -/
theorem closed_native_run_scoped {ok : τ × Bank P Sid → Prop} {α : Type}
    (setup : ScopedSetupLaws M repr t C ok)
    (step : ∀ j, τ × Bank P Sid → PMF (R j × τ × Bank P Sid))
    (classicalStep : ClassicalLaw (W := W) (Ref := Ref) M repr step ok)
    (keep : ∀ j st r st', ok st → (r,st') ∈ (step j st).support → ok st')
    (init : PMF (τ × Bank P Sid)) (hi : M.init.eval = init.map repr)
    (hi' : ∀ st ∈ init.support, ok st)
    (Y : ProbOracleComp (WidePorts P Sid W L R) α)
    (hY : Y.QueriesSatisfy (permitted t C))
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    M.run Y ρ = init.bind fun st => (ProbOracleComp.runWith (nativeHandler step) Y (st,ρ)).map Prod.fst := by
  rw [QMachine.run_eq_closedCall, hi, PMF.bind_map]
  refine Cslib.Probability.PMF.bind_congr_on_support init _ _ fun st hst => ?_
  exact (runFrom_native_scoped M repr setup step classicalStep keep Y hY st ρ (hi' st hst)).symm

end QromOT.BatchOT.Global.AuthReceiverReplayMatch
