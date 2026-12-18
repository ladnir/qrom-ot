import QromOT.Grouped.Mount

/-! # Normal form for the live real backend -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State held)
open QromOT.BatchOTq QromOT.BatchOT.Global QromOT.BatchOT.Global.AuthenticatedAbsorb
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1300000

variable {P : Params} {S : Shape P} {Sid W Ref α : Type}
  (E : S.Encoding Sid) (sid : Sid) (g : State Sid S.Value)
  [∀ x, Nonempty (S.Value x)] [Wires W] [Fintype Ref] [DecidableEq Ref]

theorem load_all (p : S.Code α) (x : α) (h : Reads.Returns (localTable sid g) p x)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (W ⊕ E.RealW))
      (ProbOracleComp.simulate (E.load sid g W) p) (zeroExtend ρ E.Width) =
      PMF.pure (x,zeroExtend ρ E.Width) := by
  rw [ProbOracleComp.runWith_simulate]
  have hs := ProbOracleComp.runWith_map_state_of_invariant Reads.lookup
    (fun q => ProbOracleComp.runWith (closedHandler (W ⊕ E.RealW)) (E.load sid g W q))
    (fun _ => zeroExtend ρ E.Width) (fun t => t = localTable sid g)
    (by rintro q t rfl y u hu; simp [Reads.lookup] at hu; exact hu.2)
    (by rintro q t rfl; rw [load_run]; simp [Reads.lookup]) p _ rfl
  unfold Reads.Returns at h
  rw [h, PMF.pure_map] at hs
  exact hs.symm

variable [Fintype Sid] [DecidableEq Sid] [LocalCodec S.codec] [Nonempty S.codec.Random]
  [Nonempty P.OutSeed] [Nonempty {δ : P.L // P.π δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins) (C : Finset (Fin 2)) (k : ℕ)
  (q : S.Schedule) (st : S.Memory) (e : Empty ↪ W)

abbrev backend :=
  (front (E.real sid enc key) C k).comp (E.setup k)

set_option backward.isDefEq.respectTransparency false in
omit [Wires W] in
theorem host_schedule :
    ((((E.backend sid enc key C k).host W).handle (.inr ⟨.inl (.inr (.inr q)),e⟩)).run (st,g)) =
      (fun x => (Sum.inr x.1,x.2,g)) <$>
        ProbOracleComp.simulate (E.load sid g W) (network C q st) := by
  erw [QMachine.host_comp_handle_inr, QMachine.shareRight_handle_inl,
    QMachine.routeCorrupt_handle_inr_inr, StateT.run_map]
  change _ <$> (E.below k e).runFrom (_ <$>
    ProbOracleComp.simulate (Quantum.GlobalPort.component (B := setupR S)
      (L := E.setupL k) (held sid 2))
      (ProbOracleComp.simulate (E.read sid (active q)) (network C q st))) g = _
  erw [Machine.runFrom_map,ProbOracleComp.simulate_simulate,mount_code]
  rw [Functor.map_map,Functor.map_map]
  rfl

/-- The authenticated global setup has actually run every public lookup.
An entire adaptive activation leaves the shared state and the joint device intact. -/
theorem closed_schedule (ρ : DeviceState (Wires.card W) Ref Unit) :
    (E.backend sid enc key C k).closedCall W Ref (.inr ⟨.inl (.inr (.inr q)),e⟩)
      ((st,g),zeroExtend ρ E.Width) =
      PMF.pure (Sum.inr (networkAt (localTable sid g) C q st).1,
        ((networkAt (localTable sid g) C q st).2,g), zeroExtend ρ E.Width) := by
  unfold QMachine.closedCall
  erw [host_schedule,ProbOracleComp.runWith_map,load_all _ _ _ _ _ (network_returns ..)]
  rw [PMF.pure_map,PMF.pure_map]
  rfl

end QromOT.BatchOT.Grouped.Shape.Encoding
