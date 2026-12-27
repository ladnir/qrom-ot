module

public import QromOT.Security.OracleSimulation.ReceiverWorld
public import CslibFrontier.Crypto.Protocols.UC.Machine.Execution
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ClosedRun
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Invariant
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-! # Interpreting receiver schedules in the native ideal execution -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.ReceiverHost

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Compact QromOT.BatchOTq.Receiver.Sim
  QromOT.BatchOTq.Compact.ReceiverSchedule Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params} {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
  (κ : ℕ) (C : Finset (Fin 2))

noncomputable abbrev nativeF := ((idealProtocol P) κ C).routeCorrupt C
abbrev State (P : Params) (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] :=
  BatchState P × DeviceState (Wires.card (W ⊕ (Empty ⊕ Empty))) Ref Unit
abbrev Input (P : Params) (W : Type) := QPorts W (RLend P) (RSpec P)
abbrev Label (P : Params) (W : Type) (q : NetQ P) := LN P q ↪ W

/-- A host query chooses its lent-wire embedding on every network activation. -/
def encode (P : Params) (W : Type) : (q : _) → ProbOracleComp (Calls (Input P W) (Label P W)) (Input P W q)
  | .inl op => ProbOracleComp.query (spec := Calls (Input P W) (Label P W)) (.inl (.inl op))
  | .inr ⟨.inl p,e⟩ => ProbOracleComp.query (spec := Calls (Input P W) (Label P W)) (.inl (.inr ⟨.inl p,e⟩))
  | .inr ⟨.inr (.inl p),e⟩ => ProbOracleComp.query (spec := Calls (Input P W) (Label P W)) (.inl (.inr ⟨.inr (.inl p),e⟩))
  | .inr ⟨.inr (.inr q),e⟩ => ProbOracleComp.query (spec := Calls (Input P W) (Label P W)) (.inr ⟨q,e⟩)

noncomputable def placed {L : Type} (e : L ↪ W) : (x : _) →
    StateT (DeviceState (Wires.card (W ⊕ (Empty ⊕ Empty))) Ref Unit) PMF (ClosedPorts ((Empty ⊕ Empty) ⊕ L) x) :=
  fun x => ProbOracleComp.runWith (closedHandler (W ⊕ (Empty ⊕ Empty))) (wireMap (resolve e) x)

noncomputable def below {L : Type} (e : L ↪ W) :
    (x : _) → StateT (State P W Ref) PMF (QPorts (Empty ⊕ L)
      (Sum.elim (LP P) (FLend P)) (partySpec 2 (BatchInput P) (OTOutput P.Output) ⊕ₒ FSpec P) x) :=
  fun x st => (ProbOracleComp.runWith (placed e)
    ((((nativeF (P := P) κ C).below Empty (Function.Embedding.refl _)).handle x).run st.1) st.2).map
    fun ((a,f),d) => (a,f,d)

/-- Calls made by a network handler run under the routed functionality and the placed joint device. -/
noncomputable def dev (q : NetQ P) (e : Label P W q) : (x : _) →
    StateT (State P W Ref) PMF (QPorts (Empty ⊕ LN P q) (FLend P) (FSpec P) x) :=
  fun x => ProbOracleComp.runWith (below κ C e)
    (liftImports (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output)) x)

/-- Direct client gates and party inputs share the device and functionality states with the
network handler. The network entries here are unused by the translation. -/
noncomputable def external : (x : _) → StateT (State P W Ref) PMF (Input P W x)
  | .inl op, (f,d) =>
      (closedHandler (W ⊕ (Empty ⊕ Empty)) (.inl (op.map Function.Embedding.inl)) d).map
        fun (v,d') => (v,f,d')
  | .inr ⟨.inl p,e⟩, st => below κ C e (.inr ⟨.inl p,Function.Embedding.inr⟩) st
  | .inr ⟨.inr (.inl _),_⟩, st => PMF.pure (.inl none,st)
  | .inr ⟨.inr (.inr _),_⟩, st => PMF.pure (.inr none,st)

/-- Run an arbitrary open receiver simulator against the native party and device handlers. -/
noncomputable def action (S : Simulator P Empty) :
    (q : _) → StateT (S.State × State P W Ref) PMF (Calls (Input P W) (Label P W) q)
  | .inl i, (s,t) => (external κ C i t).map fun (a,t') => (a,s,t')
  | .inr ⟨q,e⟩, (s,t) => (ProbOracleComp.runWith (dev κ C q e) ((S.handle (.inr q)).run s) t).map
      fun ((a,s'),t') => (a,s',t')

/-- Reassociate the simulator and functionality states in one actual closed-host activation. -/
theorem step (S : Simulator P Empty)
    (hs : ∀ p s, (S.handle (.inl p)).run s = pure (.inl none,s))
    (q : _) (s : S.State) (f : BatchState P)
    (d : DeviceState (Wires.card (W ⊕ (Empty ⊕ Empty))) Ref Unit) :
    (QMachine.closedCall (idealWorld S κ C) W Ref q ((s,f),d)).map
      (fun (a,(s',f'),d') => (a,s',f',d')) =
    ProbOracleComp.runWith (action κ C S) (encode P W q) (s,f,d) := by
  rcases q with op | ⟨p | p | q,e⟩
  · erw [QMachine.closedCall_inl, encode, ProbOracleComp.runWith_query]
    simp only [action, external, PMF.map_comp]
    rfl
  · erw [QMachine.closedCall_inr_eq_map, encode, ProbOracleComp.runWith_query]
    change ((ProbOracleComp.runWith (placed e) _ d).map _).map _ = _
    erw [QMachine.comp_handle_run_below, QMachine.liftRight_handle_inl, Machine.runFrom_map,
      Machine.runFrom_query, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map]
    simp only [action, external, below, PMF.map_comp]
    rfl
  · erw [QMachine.closedCall_inr_eq_map, encode, ProbOracleComp.runWith_query]
    change ((ProbOracleComp.runWith (placed e) _ d).map _).map _ = _
    erw [QMachine.comp_handle_run_below, QMachine.liftRight_handle_inr, hs,
      ProbOracleComp.simulate_pure, Machine.runFrom_pure, map_pure, ProbOracleComp.runWith_pure]
    simp only [action, external, PMF.pure_map]
    rfl
  · erw [QMachine.closedCall_inr_eq_map, encode, ProbOracleComp.runWith_query]
    change ((ProbOracleComp.runWith (placed e) _ d).map _).map _ = _
    erw [QMachine.comp_handle_run_below, QMachine.liftRight_handle_inr, ProbOracleComp.runWith_map,
      Machine.runWith_runFrom, ProbOracleComp.runWith_simulate]
    simp only [action, PMF.map_comp]
    rfl

/-- The native ideal run is the translated adaptive program from the actual functionality
and simulator initial laws, on the full joint workspace and reference. -/
theorem run (S : Simulator P Empty) (hs : ∀ p s, (S.handle (.inl p)).run s = pure (.inl none,s))
    {α : Type} (Z : ProbOracleComp (Input P W) α)
    (d : DeviceState (Wires.card W) Ref Unit) :
    (idealWorld S κ C).run Z d =
      (nativeF (P := P) κ C).init.eval.bind fun f => S.init.eval.bind fun s =>
        (ProbOracleComp.runWith (action κ C S) (ProbOracleComp.simulate (encode P W) Z)
          (s,f,zeroExtend d (Wires.card (Empty ⊕ Empty)))).map Prod.fst := by
  rw [QMachine.run_eq_closedCall, QMachine.comp_init_eval, PMF.bind_bind]
  congr 1
  funext f
  erw [PMF.bind_map]
  congr 1
  funext s
  rw [ProbOracleComp.runWith_simulate]
  have eq := ProbOracleComp.runWith_map_state (QMachine.closedCall (idealWorld S κ C) W Ref)
    (fun q => ProbOracleComp.runWith (action κ C S) (encode P W q))
    (fun ((a,b),c) => (a,b,c)) (fun q ((a,b),c) => step κ C S hs q a b c) Z
    ((s,f),zeroExtend d (Wires.card (Empty ⊕ Empty)))
  rw [← eq, PMF.map_comp]
  rfl
end QromOT.BatchOTq.Compact.ReceiverHost
