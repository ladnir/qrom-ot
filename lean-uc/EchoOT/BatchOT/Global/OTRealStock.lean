import EchoOT.BatchOT.Global.OTRealSteps
import EchoOT.BatchOT.Global.ReceiverRealRun

noncomputable section
namespace EchoOT.BatchOT.Global.OTReal

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Programmable SessionRouting GlobalLayout
open ReceiverReal ReceiverRealReads
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable [Nonempty P.OutSeed] [Nonempty P.Table] [Nonempty P.Seed]
variable [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

def fullProtocol (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) :
    QGlobalProtocol 2 (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P))
      (ReceiverReal.SetupL P Sid) PublicSpec (fun _ => ReceiverReal.Reg P Sid)
      (ReceiverReal.PL P) (ReceiverReal.NL P) :=
  fun _ C => {
    State := Local P
    init := do
      let r ← recvCoinsS P keyS
      let s ← sendCoinsS P encS
      return {sender := ⟨s,none,none,false,none,none⟩,r}
    handle
      | .inl (i,x) => fun st => pure (inputs C i x st)
      | .inr q => fun st => ProbOracleComp.simulate (ReceiverReal.interpret sid)
          (network C (Classical.choice ‹Nonempty P.Table›) q st) }

omit [DecidableEq Sid] in
theorem protocol_other (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (κ : ℕ) (C : Finset (Fin 2)) (h : C ≠ {1}) :
    OTReal.protocol sid encS keyS κ C = fullProtocol sid encS keyS κ C := by
  unfold OTReal.protocol
  rw [ite_eq_right h]
  rfl

abbrev fullStock (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (κ : ℕ) (C : Finset (Fin 2)) :=
  qgExecMachine (ReceiverReal.setup (P := P) (Sid := Sid)) (fullProtocol sid encS keyS)
    ReceiverReal.adversary κ C

private def mount : Reg P Sid ⊕ Empty ↪ (Empty ⊕ Reg P Sid) ⊕ Empty :=
  innerWires (Function.Embedding.refl _) (Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Empty)

private abbrev below {W : Type} (κ : ℕ) (e : Empty ↪ W) :=
  (setup (P := P) (Sid := Sid) κ).below (Empty ⊕ Reg P Sid) (resolve e)

private def shiftedAction (W : Type) (sid : Sid) (bank : Sid → FixedTables.Tables P)
    (j : ReceiverPhysicalTrigger.Action P) :=
  ProbOracleComp.simulate (wireMap (stockWires (W := W)).toEmbedding) (closedAction sid bank j)

private def localAction (sid : Sid) (j : ReceiverPhysicalTrigger.Action P) :=
  ProbOracleComp.simulate (wireMap mount) (interpret (Lend := Empty) sid j)

set_option maxHeartbeats 1000000 in
omit [Nonempty P.OutSeed] [DecidableEq Sid] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem mount_action {W : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (bank : Sid → FixedTables.Tables P) (j : ReceiverPhysicalTrigger.Action P) :
    (below κ e).runFrom (localAction sid j) bank =
      (fun a => (a,bank)) <$> shiftedAction W sid bank j := by
  rcases j with ⟨h,x⟩ | req
  · rfl
  · rfl

set_option maxHeartbeats 1000000 in
omit [Nonempty P.OutSeed] [DecidableEq Sid] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem mount_code {W α : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (bank : Sid → FixedTables.Tables P) (Y : ReceiverHonestProgram.Code P α) :
    (below κ e).runFrom (ProbOracleComp.simulate (localAction sid) Y) bank =
      (fun a => (a,bank)) <$> ProbOracleComp.simulate (shiftedAction W sid bank) Y := by
  induction Y using ProbOracleComp.induction generalizing bank with
  | pure v => rfl
  | sample_bind n next ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample, ProbOracleComp.simulate_sample]
    erw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, map_bind]
    apply bind_congr
    intro a
    exact ih a bank
  | query_bind j next ih =>
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_query]
    erw [Machine.runFrom_bind, mount_action, bind_map_left, map_bind]
    apply bind_congr
    intro a
    exact ih a bank
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
omit [DecidableEq Sid] in
theorem stock_host_schedule {W : Type} (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ) (C : Finset (Fin 2))
    (q : Schedule P) (e : Empty ↪ W) (st : Local P) (bank : Sid → FixedTables.Tables P) :
    ((((fullStock sid encS keyS κ C).host W).handle (.inr ⟨.inl (.inr q),e⟩)).run (((),st),bank)) =
      (fun (x,s) => (x,(((),s),bank))) <$>
        ProbOracleComp.simulate (wireMap stockWires.toEmbedding)
          (ProbOracleComp.simulate (closedAction sid bank)
            (network C (Classical.choice ‹Nonempty P.Table›) q st)) := by
  erw [qgExecMachine_host_adv, QMachine.gLiftAdversary_handle_adv]
  simp only [adversary, StateT.run]
  simp only [bind_pure_comp, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
    liftNetImportsWithG]
  repeat' erw [Machine.runFrom_map]
  erw [Machine.runFrom_query, QMachine.below_handle_inr,
    QMachine.shareRight_handle_inl, QMachine.routeCorrupt_handle_inr_inr]
  erw [StateT.run_map, ProbOracleComp.simulate_map, Machine.runFrom_map]
  have mm {A B C : Type} (f : A → B) (g : B → C)
      (p : ProbOracleComp (ClosedPorts (W ⊕ StockReg P Sid)) A) :
      g <$> (f <$> p) = (fun x => g (f x)) <$> p := Functor.map_map _ _ _
  repeat' erw [mm]
  have ha :
      (((fullProtocol sid encS keyS κ C).handle (.inr q)).run st) =
        ProbOracleComp.simulate (interpret (Lend := Empty) sid)
          (network C (Classical.choice ‹Nonempty P.Table›) q st) := by
    rfl
  erw [ha]
  erw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  erw [mount_code]
  repeat' erw [mm]
  rfl
private def registeredBank (bank : Sid → FixedTables.Tables P) : State P Sid :=
  { tables := bank, registered := fun _ => some .receiver }

omit [Nonempty P.OutSeed] [Session Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem algebraic_readonly (sid : Sid) (bank : Sid → FixedTables.Tables P)
    (j : ReceiverPhysicalTrigger.Action P) :
    ReceiverPhysicalTrigger.algebraic sid j (registeredBank bank) =
      (realAlgebraic sid bank j ()).map (fun (v,_) => (v,registeredBank bank)) := by
  rcases j with ⟨h,x⟩ | req
  · rw [realAlgebraic, ReceiverPhysicalTrigger.algebraic, PMF.pure_map]
    rfl
  · rw [realAlgebraic, ReceiverPhysicalTrigger.algebraic, PMF.pure_map,
      installFresh_duplicate _ _ _ (by rfl)]

omit [Nonempty P.OutSeed] [Session Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem program_readonly {α : Type} (sid : Sid) (bank : Sid → FixedTables.Tables P)
    (Y : ReceiverHonestProgram.Code P α) :
    ProbOracleComp.runWith (ReceiverPhysicalTrigger.algebraic sid) Y (registeredBank bank) =
      (ProbOracleComp.runWith (realAlgebraic sid bank) Y ()).map
        (fun (v,_) => (v,registeredBank bank)) := by
  induction Y using ProbOracleComp.induction with
  | pure v => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
  | sample_bind n next ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.map_bind]
    exact congrArg (PMF.bind (ProbComp.unifFin n).eval) (funext ih)
  | query_bind j next ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, algebraic_readonly sid bank j,
      PMF.bind_map, PMF.map_bind]
    exact congrArg (PMF.bind (realAlgebraic sid bank j ())) (funext fun ⟨v,⟨⟩⟩ => ih v)


omit [Session Sid] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem run_network_algebraic (sid : Sid) (bank : Sid → FixedTables.Tables P)
    (C : Finset (Fin 2)) (q : Schedule P) (s : FS.State P) (hs : uses sid (registeredBank bank) s) :
    ProbOracleComp.runWith (realAlgebraic sid bank)
      (network C (Classical.choice ‹Nonempty P.Table›) q (Local.ofFS s)) () =
      PMF.pure ((Prod.map id Local.ofFS (localStep C q s)),()) := by
  have h := network_eval sid (registeredBank bank) C (Classical.choice ‹Nonempty P.Table›) q s hs
  rw [program_readonly] at h
  have h' := congrArg (PMF.map (fun x : (Option (FS.Message P) × Local P) × State P Sid =>
    (x.1, ()))) h
  have hid : (fun x : (Option (FS.Message P) × Local P) × Unit => (x.1, ())) = id := by
    funext x
    rcases x with ⟨v,⟨⟩⟩
    rfl
  simpa only [PMF.map_comp, PMF.pure_map, Function.comp_def, hid, PMF.map_id] using h'

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem closedCall_network {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (C : Finset (Fin 2)) (q : Schedule P) (e : Empty ↪ W)
    (bank : Sid → FixedTables.Tables P) (st : FS.State P)
    (hs : uses sid (registeredBank bank) st)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (fullStock sid encS keyS κ C).closedCall W Ref (.inr ⟨.inl (.inr q),e⟩)
      ((((),Local.ofFS st),bank),zeroExtend ρ (Wires.card (StockReg P Sid))) =
      PMF.pure ((localStep C q st).1,
        (((),Local.ofFS (localStep C q st).2),bank),
        zeroExtend ρ (Wires.card (StockReg P Sid))) := by
  unfold QMachine.closedCall
  erw [stock_host_schedule, ProbOracleComp.runWith_map,
    run_closedProgram_stockWires, run_network_algebraic sid bank C q st hs]
  simp only [PMF.pure_map]
  rfl

end EchoOT.BatchOT.Global.OTReal
