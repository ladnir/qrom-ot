import QromOT.Global.Authenticated.Honest.IdealReplay

/-! # Actual closed native machine steps for foreign-write replay -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace QromOT.BatchOT.Global

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Receiver.Rows AuthReceiverReplay
open AuthenticatedReal (ReplayCommand ReplayReply)
open AuthReceiverReplayMatch

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

abbrev ReplayL (P : Params) (k : ℕ) :=
  Sum.elim (ReceiverReal.PL P k) (AuthenticatedReceiver.Lend P k)

namespace AuthenticatedReal

/-- All closed classical commands of the actual native real machine use
the replay kernel, including polls and the inert routed input interface. -/
theorem closedClassical (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (j : ReplayCommand P) (e : ReplayL P k j ↪ W)
    (u : LocalState sid encS keyS k C) (g : Bank P Sid) (ρ : DeviceState (Wires.card W) Ref Unit) :
    let r := Wires.card (ReceiverReal.StockReg P Sid)
    (stock sid encS keyS k C).closedCall W Ref (.inr ⟨.inl j,e⟩)
      ((((),u),g),zeroExtend ρ r) =
      (realNativeStep sid encS keyS k C j (u,g)).map
        (fun (v,u',g') => (v,(((),u'),g'),zeroExtend ρ r)) := by
  dsimp only
  rcases j with ⟨i,x⟩ | (⟨i,x⟩ | q)
  · erw [QMachine.closedCall_inr, handle_party, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [realNativeStep, PMF.pure_map]
  · erw [QMachine.closedCall_inr, handle_routed_input, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [realNativeStep, PMF.pure_map]
  · simp only [realNativeStep, PMF.map_comp]
    exact closedSchedule sid encS keyS k C q e u g ρ


/-- For a shared initial draw, the foreign-write compiler gives the same
caller result as the real native replay kernel. -/
theorem kernel_replay {α : Type} (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (k : ℕ) (C : Finset (Fin 2))
    (Y : ProbOracleComp (WidePorts P Sid W (ReplayL P k) (ReplayReply P)) α)
    (hY : Y.QueriesSatisfy (permitted sid C)) (s : RealState P Sid)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (ProbOracleComp.runWith (oldHandler (bankAnswer ∘ replayBank sid) (realOldStep C))
      (((machine (L := ReplayL P k) (R := ReplayReply P) sid).host W).link Y)
      (s,zeroExtend ρ (A P Sid + B P))).map Prod.fst =
    (ProbOracleComp.runWith (nativeHandler (realNativeStep sid encS keyS k C)) Y
      ((represent sid encS keyS k C s.1,replayBank sid s),ρ)).map Prod.fst :=
  run_native (realCoupling sid encS keyS k C) Y hY s
    (represent sid encS keyS k C s.1) (replayBank sid s) ρ rfl (agrees_empty _ _)

end AuthenticatedReal

namespace AuthenticatedHonest

/-- All closed classical commands of the actual native passive simulator use
the replay kernel with the original ideal OT inputs and output port. -/
theorem closedClassical (sid : Sid) (encS : ProbComp P.EncCoins) (H : RowHiding P)
    (k : ℕ) (j : ReplayCommand P) (e : ReplayL P k j ↪ W)
    (m : PassiveRuntime.Memory H) (f : BatchState P) (g : Bank P Sid)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    let r := ReceiverPhysicalTrigger.Size P Sid
    (stock sid encS H k).closedCall W Ref (.inr ⟨.inl j,e⟩)
      (((m,f),g),zeroExtend ρ r) =
      (nativeStep sid H j ((m,f),g)).map
        (fun (v,u,g') => (v,(u,g'),zeroExtend ρ r)) := by
  dsimp only
  rcases j with ⟨i,x⟩ | (⟨i,x⟩ | q)
  · erw [QMachine.closedCall_inr, handle_party, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [nativeStep, PMF.pure_map]
  · erw [QMachine.closedCall_inr, handle_routed_input, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [nativeStep, PMF.pure_map]
  · simp only [nativeStep, PMF.map_comp]
    exact closedSchedule_flat sid encS H k e q m f g ρ


omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
/-- For a shared initial draw, the foreign-write compiler gives the same
caller result as the native passive kernel with lazy transcript preparation. -/
theorem kernel_replay {α : Type} (sid : Sid) (H : RowHiding P) (k : ℕ)
    (Y : ProbOracleComp (WidePorts P Sid W (ReplayL P k) (ReplayReply P)) α)
    (hY : Y.QueriesSatisfy (permitted sid ∅))
    (s : Compact.PassiveCoins H × (Sid → FixedTables.Tables P))
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (ProbOracleComp.runWith (oldHandler (bankAnswer ∘ passiveBank) oldStep)
      (((machine (L := ReplayL P k) (R := ReplayReply P) sid).host W).link Y)
      (oldInitial sid H s,zeroExtend ρ (A P Sid + B P))).map Prod.fst =
    (ProbOracleComp.runWith (nativeHandler (nativeStep sid H)) Y
      (((PassiveRuntime.Memory.fresh s.1,{}),passiveBank (oldInitial sid H s)),ρ)).map Prod.fst :=
  run_native (idealCoupling sid H) Y hY (oldInitial sid H s)
    (PassiveRuntime.Memory.fresh s.1,{}) (passiveBank (oldInitial sid H s)) ρ
    (initial_invariant sid H s) (agrees_empty _ _)

end AuthenticatedHonest
end QromOT.BatchOT.Global
