import EchoOT.BatchOT.Global.M6ReadOrder
import EchoOT.BatchOT.Global.SenderRuntimeHybrid
import EchoOT.BatchOT.Global.ReceiverIdeal
import EchoOT.BatchOT.Global.ReceiverPhysicalTrigger

/-! # Hosted interpreter of the stock corrupt-sender endpoint -/

noncomputable section
namespace EchoOT.BatchOT.Global.SenderIdealHost

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Programmable GlobalLayout SessionRouting
open SenderRuntime SenderRuntimeHybrid
open ReceiverRuntime (Schedule)
open ReceiverBasisRead

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable [Nonempty P.Table] [Nonempty P.Seed]

def idealStep (q : Receiver.Sim.FQ P) (s : BatchState P) : Receiver.Sim.FRep P × BatchState P :=
  match q with
  | .inl (i,x) =>
    if i ∈ ({0} : Finset (Fin 2)) then
      let r := inputStep i x s
      (.inl r.1,r.2)
    else (.inl none,s)
  | .inr b =>
    let r := backdoorStep b s
    (.inr r.1,r.2)

private abbrev belowProtocol (sid : Sid) (κ : ℕ) :=
  (((OTEndpoint.endpoint (P := P) (addressBits P Sid) (answerBits P) sid κ {0}).routeCorrupt {0}).shareRight).below
    (Fin (addressBits P Sid + answerBits P))
    (Function.Embedding.refl ((Fin (addressBits P Sid + answerBits P) ⊕ Empty) ⊕ Empty))

private abbrev belowSetup {W : Type} (κ : ℕ) (e : Empty ↪ W) :=
  (canonicalSetup P Sid κ).below (Fin (addressBits P Sid + answerBits P) ⊕ Empty)
    (resolve (O := StockReg P Sid) e)

private def liftRuntime (q : QOp (ReceiverRuntime.W P Sid) ⊕ (Σ g,
    Sum.elim (NetworkL P) (PublicLend (addressBits P Sid) (answerBits P)) g ↪ ReceiverRuntime.W P Sid)) :=
  ProbOracleComp.simulate (liftNetImportsWithG (n := 2) (In := BatchInput P)
    (Out := OTOutput P.Output) (LP := LP P)
    (NetR := RoutedNetR (OTOutput P.Output) OTEndpoint.Reply)
    (GSpec := Spec P Sid))
    (SetupPorts.includePublic (ControlL := ControlLend P Sid) (ControlSpec := ControlSpec P Sid)
      (OtherSpec := NetworkSpec P) (PublicSpec := PublicSpec) q)

/-- The stock placement and routing for any program issued on the
receiver's runtime interface. The OT and setup states are shared. -/
def hostRuntime {W α : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (Y : Runtime P Sid α) (ot : BatchState P) (g : State P Sid) :
    ProbOracleComp (ClosedPorts (W ⊕ StockReg P Sid)) (α × (BatchState P × State P Sid)) :=
  ((belowProtocol sid κ).comp (belowSetup (P := P) (Sid := Sid) κ e)).runFrom
    (ProbOracleComp.simulate liftRuntime Y) (ot,g)

theorem hostRuntime_pure {W α : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (x : α) (ot : BatchState P) (g : State P Sid) :
    hostRuntime sid κ e (pure x) ot g = pure (x,ot,g) := by
  erw [hostRuntime,ProbOracleComp.simulate_pure,Machine.runFrom_pure]
  rfl

theorem hostRuntime_sample {W α : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (p : ProbComp α) (ot : BatchState P) (g : State P Sid) :
    hostRuntime sid κ e (ProbOracleComp.sample p) ot g =
      (fun x => (x,ot,g)) <$> ProbOracleComp.sample p := by
  erw [hostRuntime,ProbOracleComp.simulate_sample,Machine.runFrom_sample]
  rfl

theorem hostRuntime_bind {W α β : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (Y : Runtime P Sid α) (next : α → Runtime P Sid β) (ot : BatchState P) (g : State P Sid) :
    hostRuntime sid κ e (Y >>= next) ot g =
      (hostRuntime sid κ e Y ot g >>= fun (x,ot',g') => hostRuntime sid κ e (next x) ot' g') := by
  erw [hostRuntime, ProbOracleComp.simulate_bind, Machine.runFrom_bind]
  rfl

theorem hostRuntime_map {W α β : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (f : α → β) (Y : Runtime P Sid α) (ot : BatchState P) (g : State P Sid) :
    hostRuntime sid κ e (f <$> Y) ot g =
      (fun (x,ot',g') => (f x,ot',g')) <$> hostRuntime sid κ e Y ot g := by
  erw [hostRuntime, ProbOracleComp.simulate_map, Machine.runFrom_map]
  rfl

theorem hostRuntime_read {W : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (h : HashPort) (x : Word (h.inputBits P)) (ot : BatchState P) (g : State P Sid) :
    hostRuntime sid κ e (readNative sid h x) ot g =
      (fun v => (nativeWord (Sid := Sid) h v,ot,g)) <$>
        closedRead (ReceiverPhysicalTrigger.scratch (P := P) (Sid := Sid))
          (encode sid h x) (answer (layout P Sid) g) := by
  rfl

theorem hostRuntime_install {W : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (req : P.Flight1 × (P.Row → ZMod 2 → P.Pad) × (P.Row → ZMod 2 → P.Key)) (ot : BatchState P) (g : State P Sid) :
    hostRuntime sid κ e (install (.sender req.1 req.2.1 req.2.2)) ot g =
      let r := installFresh g sid (.sender req.1 req.2.1 req.2.2)
      pure (r.1,ot,r.2) := rfl

theorem hostRuntime_ideal {W : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (q : Receiver.Sim.FQ P) (ot : BatchState P) (g : State P Sid) :
    hostRuntime sid κ e (callIdeal (Sid := Sid) q) ot g =
      let r := idealStep q ot
      pure (r.1,r.2,g) := by
  rcases q with ⟨i,x⟩ | q
  · rcases fin_two_cases i with rfl | rfl <;> cases x <;> rfl
  · cases q <;> rfl

section Network
variable [Nonempty P.OutSeed]

/-- Every stock network activation runs its real runtime program through the
same hosted interpreter, without specializing the schedule or initial state. -/
theorem stock_host {W : Type} (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : CorruptSender.SimConfig P) (κ : ℕ)
    (q : Schedule P) (e : Empty ↪ W) (m : Memory P) (ot : BatchState P) (g : State P Sid) :
    ((((stock sid keyS cfg κ).host W).handle (.inr ⟨.inl (.inr q),e⟩)).run ((m,ot),g)) =
      (fun ((v,m'),ot',g') => (v,((m',ot'),g'))) <$>
        hostRuntime sid κ e (step sid cfg q m) ot g := by
  erw [qgExecMachine_host_adv, QMachine.gLiftAdversary_handle_adv]
  simp only [SetupPorts.liftAdversary, simulator, StateT.run, ProbOracleComp.simulate_simulate]
  unfold hostRuntime
  erw [Machine.runFrom_comp]
  repeat' erw [Machine.runFrom_map]
  have mm {A B C : Type} (f : A → B) (g : B → C)
      (p : ProbOracleComp (ClosedPorts (W ⊕ StockReg P Sid)) A) :
      g <$> (f <$> p) = (fun x => g (f x)) <$> p := Functor.map_map _ _ _
  repeat' erw [mm]
  rfl


end Network

section Closed
variable {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

abbrev Device (P : Params) (Sid W Ref : Type) [Session Sid] [Wires W] [Fintype Ref] [DecidableEq Ref] :=
  DeviceState (Wires.card (W ⊕ StockReg P Sid)) Ref Unit

abbrev OuterDevice (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] :=
  DeviceState (Wires.card W) Ref Unit

def evalRuntime {α : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (Y : Runtime P Sid α)
    (ot : BatchState P) (g : State P Sid) (d : Device P Sid W Ref) :
    PMF ((α × BatchState P × State P Sid) × Device P Sid W Ref) :=
  ProbOracleComp.runWith (closedHandler (W ⊕ StockReg P Sid)) (hostRuntime sid κ e Y ot g) d

theorem evalRuntime_pure {α : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (x : α)
    (ot : BatchState P) (g : State P Sid) (d : Device P Sid W Ref) :
    evalRuntime sid κ e (pure x) ot g d = PMF.pure ((x,ot,g),d) := by
  rw [evalRuntime,hostRuntime_pure,ProbOracleComp.runWith_pure]

theorem evalRuntime_sample {α : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (p : ProbComp α)
    (ot : BatchState P) (g : State P Sid) (d : Device P Sid W Ref) :
    evalRuntime sid κ e (ProbOracleComp.sample p) ot g d = p.eval.map (fun x => ((x,ot,g),d)) := by
  rw [evalRuntime,hostRuntime_sample,ProbOracleComp.runWith_map,ProbOracleComp.runWith_sample,PMF.map_comp]
  rfl

theorem evalRuntime_bind {α β : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (Y : Runtime P Sid α) (next : α → Runtime P Sid β)
    (ot : BatchState P) (g : State P Sid) (d : Device P Sid W Ref) :
    evalRuntime sid κ e (Y >>= next) ot g d =
      (evalRuntime sid κ e Y ot g d).bind (fun ((x,ot',g'),d') => evalRuntime sid κ e (next x) ot' g' d') := by
  simp only [evalRuntime,hostRuntime_bind,ProbOracleComp.runWith_bind]

theorem evalRuntime_map {α β : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (f : α → β) (Y : Runtime P Sid α) (ot : BatchState P) (g : State P Sid) (d : Device P Sid W Ref) :
    evalRuntime sid κ e (f <$> Y) ot g d =
      (evalRuntime sid κ e Y ot g d).map (fun ((x,ot',g'),d') => ((f x,ot',g'),d')) := by
  simp only [evalRuntime,hostRuntime_map,ProbOracleComp.runWith_map]
  rfl

theorem evalRuntime_read (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (h : HashPort)
    (x : Word (h.inputBits P)) (ot : BatchState P) (g : State P Sid) (ρ : OuterDevice W Ref) :
    evalRuntime sid κ e (readNative sid h x) ot g (zeroExtend ρ (addressBits P Sid + answerBits P)) =
      PMF.pure ((portAnswer (g.tables sid) h x,ot,g),zeroExtend ρ (addressBits P Sid + answerBits P)) := by
  rw [evalRuntime,hostRuntime_read,ProbOracleComp.runWith_map,ReceiverPhysicalTrigger.run_closedRead_stock,
    PMF.pure_map]
  change PMF.pure ((nativeWord (Sid := Sid) h (answer (layout P Sid) g (encode sid h x)),ot,g),_) = _
  rw [nativeWord_answer]
  rfl

theorem evalRuntime_install (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (req : P.Flight1 × (P.Row → ZMod 2 → P.Pad) × (P.Row → ZMod 2 → P.Key))
    (ot : BatchState P) (g : State P Sid) (d : Device P Sid W Ref) :
    evalRuntime sid κ e (install (.sender req.1 req.2.1 req.2.2)) ot g d =
      let r := installFresh g sid (.sender req.1 req.2.1 req.2.2)
      PMF.pure ((r.1,ot,r.2),d) := by
  rw [evalRuntime,hostRuntime_install,ProbOracleComp.runWith_pure]

theorem evalRuntime_ideal (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (q : Receiver.Sim.FQ P)
    (ot : BatchState P) (g : State P Sid) (d : Device P Sid W Ref) :
    evalRuntime sid κ e (callIdeal (Sid := Sid) q) ot g d =
      let r := idealStep q ot
      PMF.pure ((r.1,r.2,g),d) := by
  rw [evalRuntime,hostRuntime_ideal,ProbOracleComp.runWith_pure]

variable [Nonempty P.OutSeed]

/-- Closed network calls of the actual runtime, before any simplification of
the protocol logic. -/
theorem stock_closed (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : CorruptSender.SimConfig P) (κ : ℕ) (q : Schedule P)
    (e : Empty ↪ W) (m : Memory P) (ot : BatchState P) (g : State P Sid) (d : Device P Sid W Ref) :
    QMachine.closedCall (stock sid keyS cfg κ) W Ref (.inr ⟨.inl (.inr q),e⟩) (((m,ot),g),d) =
      (evalRuntime sid κ e (step sid cfg q m) ot g d).map
        (fun (((v,m'),ot',g'),d') => (v,((m',ot'),g'),d')) := by
  erw [QMachine.closedCall_inr (stock sid keyS cfg κ) (.inl (.inr q)) e (((m,ot),g),d)]
  change (ProbOracleComp.runWith (closedHandler _) ((((stock sid keyS cfg κ).host W).handle
    (.inr ⟨.inl (.inr q),e⟩)).run ((m,ot),g)) d).map _ = _
  erw [stock_host sid keyS cfg κ q e m ot g, ProbOracleComp.runWith_map, PMF.map_comp]
  rfl

end Closed


section Read
variable {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]


local notation "size" => addressBits P Sid + answerBits P


theorem evalRuntime_main (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (x : P.Addr) (ot : BatchState P) (g : State P Sid) (ρ : OuterDevice W Ref) :
    evalRuntime sid κ e (SenderRuntime.readMain sid x) ot g (zeroExtend ρ size) =
      PMF.pure (((g.tables sid).main x,ot,g),zeroExtend ρ size) := by
  unfold SenderRuntime.readMain
  erw [evalRuntime_bind,evalRuntime_read sid κ e .main (code P.Addr x) ot g ρ,PMF.pure_bind]
  dsimp only
  rw [evalRuntime_pure,portAnswer_main_decode]
  rfl


theorem evalRuntime_first (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (x : P.Flight1) (ot : BatchState P) (g : State P Sid) (ρ : OuterDevice W Ref) :
    evalRuntime sid κ e (readFirst sid x) ot g (zeroExtend ρ size) =
      PMF.pure (((g.tables sid).first x,ot,g),zeroExtend ρ size) := by
  unfold readFirst
  erw [evalRuntime_map,evalRuntime_read sid κ e .first (code P.Flight1 x) ot g ρ,PMF.pure_map]
  dsimp only
  rw [portAnswer_first_decode]


theorem evalRuntime_challenge (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (x : FS.Digests P) (ot : BatchState P) (g : State P Sid) (ρ : OuterDevice W Ref) :
    evalRuntime sid κ e (readChallenge sid x) ot g (zeroExtend ρ size) =
      PMF.pure (((g.tables sid).challenge x,ot,g),zeroExtend ρ size) := by
  unfold readChallenge
  erw [evalRuntime_bind,evalRuntime_read sid κ e .challenge (code (FS.Digests P) x) ot g ρ,PMF.pure_bind]
  dsimp only
  rw [evalRuntime_pure,portAnswer_challenge_decode]
  rfl

def runReads {α : Type} (sid : Sid) (Y : ProbOracleComp (ROPorts P Empty) α) : Runtime P Sid α :=
  ProbOracleComp.simulate (interpret sid) (ProbOracleComp.simulate (FS.KeyMemory.core (fun _ => none)) Y)

omit [DecidableEq Sid] in
private theorem runReads_main (sid : Sid) (x : P.Addr) :
    runReads sid (EchoOT.BatchOTq.readMain x) = SenderRuntime.readMain sid x := by
  unfold runReads EchoOT.BatchOTq.readMain
  erw [ProbOracleComp.simulate_query]
  change ProbOracleComp.simulate (interpret (P := P) sid)
    (ProbOracleComp.query (spec := FS.KeyMemory.FourPorts P Empty)
      (.inr ⟨.inl (.inl (.read x)),(Function.Embedding.ofIsEmpty : Empty ↪ Empty)⟩)) = _
  erw [ProbOracleComp.simulate_query]
  rfl


theorem runReads_list (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (l : List P.Addr) (T₀ : P.Table) (ot : BatchState P) (g : State P Sid) (ρ : OuterDevice W Ref) :
    evalRuntime sid κ e (runReads sid (readList l T₀)) ot g (zeroExtend ρ size) =
      PMF.pure ((overlay l (g.tables sid).main T₀,ot,g),zeroExtend ρ size) := by
  induction l generalizing T₀ with
  | nil =>
    simp only [runReads,readList,ProbOracleComp.simulate_pure,evalRuntime_pure]
    have h : overlay [] (g.tables sid).main T₀ = T₀ := by funext a; simp [overlay]
    rw [h]
  | cons a l ih =>
    have h : runReads sid (readList (a :: l) T₀) = (do
      let v ← runReads sid (EchoOT.BatchOTq.readMain a)
      runReads sid (readList l (Function.update T₀ a v))) := by
      simp only [runReads,readList,ProbOracleComp.simulate_bind]
    rw [h,evalRuntime_bind,runReads_main,evalRuntime_main,PMF.pure_bind]
    dsimp only
    rw [ih]
    have hh : overlay l (g.tables sid).main (Function.update T₀ a ((g.tables sid).main a)) =
        overlay (a :: l) (g.tables sid).main T₀ := by
      funext b
      by_cases hb : b ∈ l
      · simp [overlay,hb]
      · by_cases hba : b = a
        · subst b
          simp [overlay,hb]
        · simp [overlay,hb,hba]
    rw [hh]


theorem runReads_two {α : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (T₀ : P.Table) (S₁ : Finset P.Addr) (S₂ : P.Table → Finset P.Addr) (f : P.Table → α)
    (ot : BatchState P) (g : State P Sid) (ρ : OuterDevice W Ref) :
    let T₁ := overlay S₁.toList (g.tables sid).main T₀
    let T₂ := overlay (S₂ T₁).toList (g.tables sid).main T₁
    evalRuntime sid κ e (runReads sid (readEval T₀ S₁ S₂ f)) ot g (zeroExtend ρ size) =
      PMF.pure ((f T₂,ot,g),zeroExtend ρ size) := by
  dsimp only
  have h : runReads sid (readEval T₀ S₁ S₂ f) = (do
      let T₁ ← runReads sid (readList (readOrder S₁) T₀)
      let T₂ ← runReads sid (readList (readOrder (S₂ T₁)) T₁)
      pure (f T₂)) := by
    simp only [runReads,readEval,readSet,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_pure]
  rw [h,evalRuntime_bind,runReads_list,PMF.pure_bind,overlay_readOrder]
  dsimp only
  rw [evalRuntime_bind,runReads_list,PMF.pure_bind,overlay_readOrder]
  dsimp only
  rw [evalRuntime_pure]

end Read

end EchoOT.BatchOT.Global.SenderIdealHost
