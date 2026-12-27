import QromOT.Grouped.EightNative
import QromOT.Global.Authenticated.Absorb
import QromOT.Global.Receiver.BasisRead
import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-! # Closing each network activation against the live global setup

The scratch register belongs to the protocol. All calls leave the arbitrary
joint state on caller and reference wires intact. The interpreter's counter
is proof state and is erased before comparing physical executions. -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open QromOT.BatchOT.Grouped.Eight.Ring
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open Cslib.Crypto.Protocols.UC.GlobalPort (outside Caller Stamped)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (controller_private)
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State held)
open QromOT.BatchOT.Global QromOT.BatchOT.Global.AuthenticatedAbsorb
open ReceiverBasisRead
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1000000

variable {S : Suite} {Sid : Type} {W Ref α : Type}
  (E : S.Encoding Sid) (sid : Sid) (g : State Sid S.Value)

def localTable (x : S.Address) : S.Value x := g.lookup (sid,x)

theorem preserved [DecidableEq Sid] (C : Finset (Fin 2)) (c : Caller (Position Sid 2))
    (hc : c ∈ outside (held sid 2) Position.party C) (w : Writes S.Value) :
    localTable sid (g.program c w).2 = localTable sid g := by
  rcases c with _|_|⟨t,_|i⟩
  · rfl
  · rfl
  · have h : sid ≠ t := by rintro rfl; exact (controller_private sid C).2 hc
    funext x
    simp [localTable,State.lookup_program,h]
  · rfl

/-- Finite encodings suffice for the information-theoretic statements.
No efficiency claim for this enumeration (or its decoder) is required. -/
def finite (S : Suite) (Sid : Type) [Fintype Sid] :
    S.Encoding Sid where
  address := BitCode.rank _
  width := (BitCode.rank (Σ x, S.Value x)).width
  answer x := (⟨fun v => ⟨x,v⟩, by intro v w e; simpa using e⟩ :
    S.Value x ↪ Σ x, S.Value x).trans (BitCode.rank _).enc
  decode x := Function.invFun ((⟨fun v => ⟨x,v⟩, by intro v w e; simpa using e⟩ :
    S.Value x ↪ Σ x, S.Value x).trans (BitCode.rank _).enc)
  decode_answer x := Function.leftInverse_invFun (Function.Embedding.injective _)

abbrev RealW := E.Scratch ⊕ Empty

def load (W : Type) (x : S.Address) : ProbOracleComp
    (WriteExecution.ClosedPorts (W ⊕ E.RealW)) (S.Value x) :=
  E.decode x <$>
    closedRead (Function.Embedding.inl.trans Function.Embedding.inr)
      (E.address.enc (sid,x)) (g.answer E.answer E.address.dec)

theorem load_run [Wires W] [Fintype Ref] [DecidableEq Ref]
    (x : S.Address) (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (W ⊕ E.RealW)) (E.load sid g W x)
      (zeroExtend ρ E.Width) = PMF.pure (localTable sid g x,zeroExtend ρ E.Width) := by
  have hidx : ((Function.Embedding.inl.trans Function.Embedding.inr : E.Scratch ↪ W ⊕ E.RealW)
      |>.trans Wires.equiv.toEmbedding) = Fin.natAddEmb (Wires.card W) := by ext i; rfl
  unfold load
  rw [ProbOracleComp.runWith_map]
  simp only [closedRead,readWord,WriteExecution.evalOn,
    ProbOracleComp.runWith_bind]
  erw [ProbOracleComp.runWith_query,closedHandler_unitary,PMF.pure_bind,hidx,appendBasis_load]
  erw [ProbOracleComp.runWith_query,closedHandler_unitary,PMF.pure_bind,hidx,appendBasis_xor]
  erw [ProbOracleComp.runWith_query,closedHandler_measure,hidx,appendBasis_measure,PMF.pure_bind]
  erw [ProbOracleComp.runWith_query,closedHandler_unitary,PMF.pure_bind,hidx,appendBasis_clear,
    ProbOracleComp.runWith_pure]
  simp [SessionRouting.xorMap]
  rw [State.answer_some E.answer g (E.address.dec_enc (sid,x))]
  exact congrArg PMF.pure (Prod.ext (E.decode_answer x _) rfl)

variable [Fintype Sid] [DecidableEq Sid] (k : ℕ) (e : Empty ↪ W)

abbrev below := (E.setup k).below E.Scratch (Quantum.resolve e)

def mounted (i : Fin 2) (x : S.Address) :=
  ProbOracleComp.simulate (Quantum.GlobalPort.component (B := setupR S)
    (L := E.setupL k) (held sid 2)) (E.read sid i x)

theorem mount_action (i : Fin 2) (x : S.Address) :
    (E.below k e).runFrom (E.mounted sid k i x) g =
      (fun a => (a,g)) <$> E.load sid g W x := by rfl

theorem mount_code (i : Fin 2) (Y : S.Code α) :
    (E.below k e).runFrom (ProbOracleComp.simulate (E.mounted sid k i) Y) g =
    (fun a => (a,g)) <$> ProbOracleComp.simulate (E.load sid g W) Y := by
  induction Y using ProbOracleComp.induction generalizing g with
  | pure _ => rfl
  | sample_bind n next ih =>
    rw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample,ProbOracleComp.simulate_sample]
    erw [Machine.runFrom_bind,Machine.runFrom_sample,bind_map_left,map_bind]
    apply bind_congr
    intro a
    exact ih a g
  | query_bind j next ih =>
    rw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query,ProbOracleComp.simulate_query]
    erw [Machine.runFrom_bind,mount_action,bind_map_left,map_bind]
    apply bind_congr
    intro a
    exact ih a g


variable [Wires W] [Fintype Ref] [DecidableEq Ref]

omit [Fintype Sid] [DecidableEq Sid] in
theorem load_all (p : S.Code α) (x : α) {n : ℕ} (h : Runs (localTable sid g) p x n)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (W ⊕ E.RealW))
      (ProbOracleComp.simulate (E.load sid g W) p) (zeroExtend ρ E.Width) =
      PMF.pure (x,zeroExtend ρ E.Width) := by
  rw [ProbOracleComp.runWith_simulate]
  have hs := ProbOracleComp.runWith_map_state_of_invariant (lookup (localTable sid g))
    (fun q => ProbOracleComp.runWith (closedHandler (W ⊕ E.RealW)) (E.load sid g W q))
    (fun _ => zeroExtend ρ E.Width) (fun _ => True)
    (by intros; trivial)
    (by intro q t _; rw [load_run]; simp [lookup]) p 0 trivial
  rw [h 0, PMF.pure_map] at hs
  exact hs.symm

variable (enc : ProbComp Coins) (key : ProbComp S.SK) (C : Finset (Fin 2))
  (q : S.Schedule) (st : S.Memory) (e : Empty ↪ W)

abbrev backend :=
  (front (E.real sid enc key) C k).comp (E.setup k)

set_option backward.isDefEq.respectTransparency false in
omit [Wires W] in
theorem host_schedule :
    ((((E.backend sid k enc key C).host W).handle (.inr ⟨.inl (.inr (.inr q)),e⟩)).run (st,g)) =
      (fun x => (Sum.inr x.1,x.2,g)) <$>
        ProbOracleComp.simulate (E.load sid g W) (network C q st).code := by
  erw [QMachine.host_comp_handle_inr, QMachine.shareRight_handle_inl,
    QMachine.routeCorrupt_handle_inr_inr, StateT.run_map]
  change _ <$> (E.below k e).runFrom (_ <$>
    ProbOracleComp.simulate (Quantum.GlobalPort.component (B := setupR S)
      (L := E.setupL k) (held sid 2))
      (ProbOracleComp.simulate (E.read sid (active q)) (network C q st).code)) g = _
  erw [Machine.runFrom_map,ProbOracleComp.simulate_simulate,mount_code]
  rw [Functor.map_map,Functor.map_map]
  rfl

/-- The authenticated global setup has actually run every public lookup.
An entire adaptive activation leaves the shared state and the joint device intact. -/
theorem closed_schedule (ρ : DeviceState (Wires.card W) Ref Unit) :
    (E.backend sid k enc key C).closedCall W Ref (.inr ⟨.inl (.inr (.inr q)),e⟩)
      ((st,g),zeroExtend ρ E.Width) =
      PMF.pure (Sum.inr ((network C q st).step (localTable sid g)).1,
        (((network C q st).step (localTable sid g)).2,g), zeroExtend ρ E.Width) := by
  unfold QMachine.closedCall
  erw [host_schedule,ProbOracleComp.runWith_map,load_all _ _ _ _ _ ((network C q st).runs _)]
  rw [PMF.pure_map,PMF.pure_map]
  rfl


end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
