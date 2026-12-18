import QromOT.Grouped.IdealMount

/-! # The joint device law for an arbitrary adaptive simulator program -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000

theorem mount_run {A I J X : Type} {D : A → Type} {F : I → Type} {G : J → Type}
    (m : Machine F G) (f : (a : A) → ProbOracleComp G (D a))
    (closed : (i : I) → StateT X PMF (F i)) (x : X)
    (model : (a : A) → StateT m.State PMF (D a))
    (step : ∀ a s, ProbOracleComp.runWith closed (m.runFrom (f a) s) x =
      (model a s).map (·,x)) {α : Type} (p : ProbOracleComp D α) (s : m.State) :
    ProbOracleComp.runWith closed (m.runFrom (ProbOracleComp.simulate f p) s) x =
      (ProbOracleComp.runWith model p s).map (·,x) := by
  erw [ProbOracleComp.runWith_run_interpret m.handle closed (ProbOracleComp.simulate f p) s x,
    ProbOracleComp.runWith_simulate]
  let target := fun a (s : m.State × X) =>
    (ProbOracleComp.runWith closed (m.runFrom (f a) s.1) s.2).map
      fun y => (y.1.1,y.1.2,y.2)
  have h : ∀ a s, (model a s).map (fun y => (y.1,y.2,x)) = target a (s,x) := by
    intro a t
    unfold target
    rw [step, PMF.map_comp]
    rfl
  have eq := ProbOracleComp.runWith_map_state model target (·,x) h p s
  have he (a : A) (t : m.State × X) :
      ProbOracleComp.runWith (fun q state =>
        (ProbOracleComp.runWith closed ((m.handle q).run state.1) state.2).map
          (fun ⟨⟨v,u⟩,z⟩ => (v,u,z))) (f a) t = target a t := by
    unfold target
    erw [ProbOracleComp.runWith_run_interpret m.handle closed (f a) t.1 t.2, PMF.map_comp]
    exact (PMF.map_id _).symm
  rw [show _ = target from funext fun a => funext (he a), ← eq, PMF.map_comp]
  rfl

variable {P : Params} {S : Shape P} {Sid W Ref α : Type}
  (E : S.Encoding Sid) (sid : Sid) (C : Finset (Fin 2)) (k : ℕ)
  [∀ x, Nonempty (S.Value x)] [Fintype Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref] (e : Empty ↪ W)
  (w : Sim.World S Sid) (ρ : DeviceState (Wires.card W) Ref Unit)

theorem ideal_run (p : Sim.Code S α) :
    ProbOracleComp.runWith (closedHandler (W ⊕ E.RealW))
      ((E.under sid C k e).runFrom (ProbOracleComp.simulate (E.instr sid C k) p) w)
      (zeroExtend ρ E.Width) =
      (ProbOracleComp.runWith (Sim.interpret sid C) p w).map (·,zeroExtend ρ E.Width) := by
  apply mount_run
  rintro (x|a) st
  · erw [instr_read,ProbOracleComp.runWith_map,load_run]
    simp [Sim.interpret]
    erw [PMF.pure_map]
    rfl
  · erw [instr_net,ProbOracleComp.runWith_pure]
    simp [Sim.interpret]
    erw [PMF.pure_map]

end QromOT.BatchOT.Grouped.Shape.Encoding
