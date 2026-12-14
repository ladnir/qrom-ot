import EchoOT.BatchOT.Global.ReceiverPhysicalActions

/-! # Physical receiver reads in a stock global activation -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverPhysicalTrigger

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Programmable GlobalLayout SessionRouting
open ReceiverBasisRead

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable [Nonempty P.Table] [Nonempty P.Seed]

/-- The width and wires are exactly the simulator register of the stock system. -/
def scratch {W : Type} : Fin (Size P Sid) ↪ W ⊕ StockReg P Sid :=
  (Function.Embedding.inl.trans Function.Embedding.inl).trans Function.Embedding.inr

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] in
theorem scratch_numbered {W : Type} [Wires W] :
    (scratch (P := P) (Sid := Sid) (W := W)).trans Wires.equiv.toEmbedding =
      Fin.natAddEmb (Wires.card W) := by
  ext i
  rfl

/-- A stock adversary activation which uses the actual runtime's public read
code. Running it through qgExec exposes how the closure places its scratch. -/
def reader (sid : Sid) (h : HashPort) :
    QGlobalExecAdversary 2 (BatchInput P) (OTOutput P.Output)
      (ReceiverWrite.Back P) ReceiverWrite.Reply (Word (h.inputBits P)) (Word (h.outputBits P))
      (fun _ => PublicLend (addressBits P Sid) (answerBits P)) PublicSpec (fun _ => LP P)
      (ReceiverWrite.ClassicalL (ReceiverWrite.Back P)) (ReceiverWrite.ClassicalL (Word (h.inputBits P))) where
  Reg _ := Fin (Size P Sid)
  machine _ _ := {
    State := Unit
    init := pure ()
    handle := fun addr _ => do
      let v ← ReceiverRuntime.readNative sid h addr
      pure (v,()) }

abbrev stockReader (sid : Sid) (h : HashPort) (κ : ℕ) :=
  qgExecMachine (canonicalSetup P Sid) (ReceiverWrite.endpoint (addressBits P Sid) (answerBits P) sid)
    (SetupPorts.liftAdversary (ControlL := fun _ => ControlLend P Sid) (ControlSpec := ControlSpec P Sid)
      (reader sid h)) κ ({1} : Finset (Fin 2))

theorem host_reader {W : Type} (sid : Sid) (h : HashPort) (addr : Word (h.inputBits P))
    (κ : ℕ) (e : Empty ↪ W) (ot : BatchState P) (g : State P Sid) :
    ((((stockReader sid h κ).host W).handle (.inr ⟨.inl (.inr addr),e⟩)).run (((),ot),g)) = (do
      let v ← closedRead (scratch (P := P) (Sid := Sid)) (encode sid h addr) (answer (layout P Sid) g)
      pure (nativeWord (Sid := Sid) h v,(((),ot),g))) := by
  erw [qgExecMachine_host_adv]
  rfl

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] in
theorem run_closedRead_stock {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (ρ : DeviceState (Wires.card W) Ref Unit) (addr : Word (addressBits P Sid))
    (f : Word (addressBits P Sid) → Word (answerBits P)) :
    ProbOracleComp.runWith (closedHandler (W ⊕ StockReg P Sid))
      (closedRead (scratch (P := P) (Sid := Sid)) addr f) (zeroExtend ρ (Size P Sid)) =
      PMF.pure (f addr,zeroExtend ρ (Size P Sid)) := by
  unfold closedRead readWord
  simp only [WriteExecution.evalOn, ProbOracleComp.runWith_bind]
  erw [ProbOracleComp.runWith_query, closedHandler_unitary, PMF.pure_bind]
  rw [scratch_numbered]
  erw [appendBasis_load]
  erw [ProbOracleComp.runWith_query, closedHandler_unitary, PMF.pure_bind]
  rw [scratch_numbered]
  erw [appendBasis_xor]
  erw [ProbOracleComp.runWith_query, closedHandler_measure]
  rw [scratch_numbered]
  erw [appendBasis_measure, PMF.pure_bind]
  erw [ProbOracleComp.runWith_query, closedHandler_unitary, PMF.pure_bind]
  rw [scratch_numbered]
  erw [appendBasis_clear, ProbOracleComp.runWith_pure]
  simp [xorMap]

/-- One literal stock receiver activation returns the typed port encoding and
restores private scratch, preserving the environment's arbitrary spectator
state and every bit of setup and ideal functionality state. -/
theorem closedCall_reader {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (h : HashPort) (addr : Word (h.inputBits P)) (κ : ℕ) (e : Empty ↪ W)
    (ot : BatchState P) (g : State P Sid) (ρ : DeviceState (Wires.card W) Ref Unit) :
    QMachine.closedCall (stockReader sid h κ) W Ref (.inr ⟨.inl (.inr addr),e⟩)
      ((((),ot),g),zeroExtend ρ (Size P Sid)) =
        PMF.pure (portAnswer (g.tables sid) h addr,(((),ot),g),zeroExtend ρ (Size P Sid)) := by
  erw [QMachine.closedCall_inr (stockReader sid h κ) (.inl (.inr addr)) e
    ((((),ot),g),zeroExtend ρ (Size P Sid))]
  change (ProbOracleComp.runWith (closedHandler _) ((((stockReader sid h κ).host W).handle
    (.inr ⟨.inl (.inr addr),e⟩)).run (((),ot),g)) (zeroExtend ρ (Size P Sid))).map _ = _
  erw [host_reader sid h addr κ e ot g]
  erw [ProbOracleComp.runWith_bind, run_closedRead_stock]
  simp only [ProbOracleComp.runWith_pure]
  erw [PMF.pure_bind, PMF.pure_map]
  exact congrArg (fun out => PMF.pure (out,(((),ot),g),zeroExtend ρ (Size P Sid)))
    (nativeWord_answer g sid h addr)

private def hostProgram {W α : Type} (sid : Sid) (Y : ProbOracleComp (ActionSpec P) α)
    (κ : ℕ) (e : Empty ↪ W) (s : StockState P Sid) :
    ProbOracleComp (ClosedPorts (W ⊕ StockReg P Sid)) (α × StockState P Sid) :=
  ((((stockProgram sid (pure ()) (fun _ _ : Unit => Y) κ).host W).handle (.inr ⟨.inl (.inr ()),e⟩)).run s)

private theorem hostProgram_pure {W α : Type} (sid : Sid) (v : α)
    (κ : ℕ) (e : Empty ↪ W) (s : StockState P Sid) :
    hostProgram sid (pure v) κ e s = pure (v,s) := by
  rcases s with ⟨⟨⟨⟩,ot⟩,g⟩
  unfold hostProgram
  erw [qgExecMachine_host_adv]
  rfl

private theorem hostProgram_read {W : Type} (sid : Sid) (h : HashPort) (addr : Word (h.inputBits P))
    (κ : ℕ) (e : Empty ↪ W) (ot : BatchState P) (g : State P Sid) :
    hostProgram sid (ProbOracleComp.query (spec := ActionSpec P) (.inl ⟨h,addr⟩)) κ e (((),ot),g) = (do
      let v ← closedRead (scratch (P := P) (Sid := Sid)) (encode sid h addr) (answer (layout P Sid) g)
      pure (nativeWord (Sid := Sid) h v,(((),ot),g))) := by
  unfold hostProgram
  erw [qgExecMachine_host_adv]
  rfl

private theorem hostProgram_install {W : Type} (sid : Sid) (req : ReceiverWrite.RequestWrite P)
    (κ : ℕ) (e : Empty ↪ W) (ot : BatchState P) (g : State P Sid) :
    hostProgram sid (ProbOracleComp.query (spec := ActionSpec P) (.inr req)) κ e (((),ot),g) =
      let r := installFresh g sid (.receiver req.1 req.2)
      pure (r.1,(((),ot),r.2)) := by
  unfold hostProgram
  erw [qgExecMachine_host_adv]
  rfl

private abbrev belowProtocol (sid : Sid) (κ : ℕ) :=
  (((ReceiverWrite.endpoint (P := P) (addressBits P Sid) (answerBits P) sid κ {1}).routeCorrupt {1}).shareRight).below
    (Fin (Size P Sid)) (Function.Embedding.refl ((Fin (Size P Sid) ⊕ Empty) ⊕ Empty))

private abbrev belowSetup {W : Type} (κ : ℕ) (e : Empty ↪ W) :=
  (canonicalSetup P Sid κ).below (Fin (Size P Sid) ⊕ Empty)
    (resolve (O := StockReg P Sid) e)

private def liftAction (sid : Sid) (q : Action P) :=
  ProbOracleComp.simulate (fun p =>
    ProbOracleComp.simulate (liftNetImportsWithG (n := 2) (In := BatchInput P) (Out := OTOutput P.Output) (LP := LP P))
      (SetupPorts.includePublic (ControlL := ControlLend P Sid) (ControlSpec := ControlSpec P Sid) p))
    (physical sid q)

private theorem hostTape_link {W Tape K α : Type} (sid : Sid) (init : ProbComp Tape)
    (Y : Tape → K → ProbOracleComp (ActionSpec P) α) (κ : ℕ) (t : Tape) (k : K)
    (e : Empty ↪ W) (ot : BatchState P) (g : State P Sid) :
    ((((stockProgram sid init Y κ).host W).handle (.inr ⟨.inl (.inr k),e⟩)).run ((t,ot),g)) =
      (fun (v,ot',g') => (v,((t,ot'),g'))) <$>
        ((belowProtocol sid κ).comp (belowSetup (P := P) (Sid := Sid) κ e)).runFrom
          (ProbOracleComp.simulate (liftAction sid) (Y t k)) (ot,g) := by
  erw [qgExecMachine_host_adv, QMachine.gLiftAdversary_handle_adv, Machine.runFrom_comp]
  simp only [SetupPorts.liftAdversary, programReader, StateT.run, bind_pure_comp,
    ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_simulate]
  repeat' erw [Machine.runFrom_map]
  have mm {A B C : Type} (f : A → B) (g : B → C)
      (p : ProbOracleComp (ClosedPorts (W ⊕ StockReg P Sid)) A) :
      g <$> (f <$> p) = (fun x => g (f x)) <$> p := Functor.map_map _ _ _
  repeat' erw [mm]
  let out := (belowSetup (P := P) (Sid := Sid) κ e).runFrom
    ((belowProtocol sid κ).runFrom (ProbOracleComp.simulate (liftAction sid) (Y t k)) ot) g
  exact congrArg (fun f : ((α × BatchState P) × State P Sid) → α × ((Tape × BatchState P) × State P Sid) =>
    f <$> out)
    (funext fun ⟨⟨_,_⟩,_⟩ => rfl)

private theorem hostProgram_link {W α : Type} (sid : Sid) (Y : ProbOracleComp (ActionSpec P) α)
    (κ : ℕ) (e : Empty ↪ W) (ot : BatchState P) (g : State P Sid) :
    hostProgram sid Y κ e (((),ot),g) =
      (fun (v,ot',g') => (v,(((),ot'),g'))) <$>
        ((belowProtocol sid κ).comp (belowSetup (P := P) (Sid := Sid) κ e)).runFrom
          (ProbOracleComp.simulate (liftAction sid) Y) (ot,g) :=
  hostTape_link sid (pure ()) (fun _ _ : Unit => Y) κ () () e ot g

private theorem hostProgram_sample {W α : Type} (sid : Sid) (p : ProbComp α)
    (κ : ℕ) (e : Empty ↪ W) (s : StockState P Sid) :
    hostProgram sid (ProbOracleComp.sample p) κ e s =
      ((fun x => (x,s)) <$> ProbOracleComp.sample p) := by
  rcases s with ⟨⟨⟨⟩,ot⟩,g⟩
  erw [hostProgram_link, ProbOracleComp.simulate_sample, Machine.runFrom_sample, Functor.map_map]

private theorem hostProgram_bind {W α β : Type} (sid : Sid) (Y : ProbOracleComp (ActionSpec P) α)
    (next : α → ProbOracleComp (ActionSpec P) β) (κ : ℕ) (e : Empty ↪ W) (s : StockState P Sid) :
    hostProgram sid (Y >>= next) κ e s =
      (hostProgram sid Y κ e s >>= fun (x,t) => hostProgram sid (next x) κ e t) := by
  rcases s with ⟨⟨⟨⟩,ot⟩,g⟩
  simp only [hostProgram_link, ProbOracleComp.simulate_bind, bind_map_left]
  erw [Machine.runFrom_bind, map_bind]
  apply bind_congr
  rintro ⟨x,ot',g'⟩
  exact (hostProgram_link sid (next x) κ e ot' g').symm

private theorem run_hostProgram_query {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (q : Action P) (κ : ℕ) (e : Empty ↪ W)
    (ot : BatchState P) (g : State P Sid) (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (W ⊕ StockReg P Sid))
      (hostProgram sid (ProbOracleComp.query (spec := ActionSpec P) q) κ e (((),ot),g))
      (zeroExtend ρ (Size P Sid)) =
      (algebraic sid q g).map (fun (v,g') => ((v,(((),ot),g')),zeroExtend ρ (Size P Sid))) := by
  rcases q with ⟨h,addr⟩ | req
  · erw [hostProgram_read sid h addr κ e ot g, ProbOracleComp.runWith_bind, run_closedRead_stock,
      PMF.pure_bind, ProbOracleComp.runWith_pure]
    simp only [algebraic, PMF.pure_map, nativeWord_answer]
  · erw [hostProgram_install sid req κ e ot g, ProbOracleComp.runWith_pure]
    simp only [algebraic, PMF.pure_map]

set_option maxHeartbeats 1500000 in
private theorem run_hostProgram {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (Y : ProbOracleComp (ActionSpec P) α) (κ : ℕ) (e : Empty ↪ W)
    (ot : BatchState P) (g : State P Sid) (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (W ⊕ StockReg P Sid))
      (hostProgram sid Y κ e (((),ot),g)) (zeroExtend ρ (Size P Sid)) =
      (ProbOracleComp.runWith (algebraic sid) Y g).map
        (fun (v,g') => ((v,(((),ot),g')),zeroExtend ρ (Size P Sid))) := by
  induction Y using ProbOracleComp.induction generalizing g with
  | pure v =>
    rw [hostProgram_pure, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_pure, PMF.pure_map]
  | sample_bind n cont ih =>
    rw [hostProgram_bind, hostProgram_sample, bind_map_left]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.map_bind]
    exact congrArg (PMF.bind (ProbComp.unifFin n).eval) (funext fun x => ih x g)
  | query_bind q cont ih =>
    rw [hostProgram_bind, ProbOracleComp.runWith_bind, run_hostProgram_query]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_map, PMF.map_bind]
    exact congrArg (PMF.bind (algebraic sid q g)) (funext fun x => ih x.1 x.2)

private theorem hostTape_program {W Tape K α : Type} (sid : Sid) (init : ProbComp Tape)
    (Y : Tape → K → ProbOracleComp (ActionSpec P) α) (κ : ℕ) (t : Tape) (k : K)
    (e : Empty ↪ W) (ot : BatchState P) (g : State P Sid) :
    ((((stockProgram sid init Y κ).host W).handle (.inr ⟨.inl (.inr k),e⟩)).run ((t,ot),g)) =
      (fun (v,(_,ot'),g') => (v,((t,ot'),g'))) <$> hostProgram sid (Y t k) κ e (((),ot),g) := by
  erw [hostTape_link sid init Y κ t k e ot g,hostProgram_link]
  rw [Functor.map_map]
  rfl

/-- One full activation of the stock physical controller is equivalent to
running its arbitrary adaptive finite read/install program against the same
bank algebraically. Scratch is restored before every continuation. -/
theorem closedCall_programReader {W Ref Tape K α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (init : ProbComp Tape) (Y : Tape → K → ProbOracleComp (ActionSpec P) α)
    (κ : ℕ) (t : Tape) (k : K) (e : Empty ↪ W)
    (ot : BatchState P) (g : State P Sid) (ρ : DeviceState (Wires.card W) Ref Unit) :
    QMachine.closedCall (stockProgram sid init Y κ) W Ref (.inr ⟨.inl (.inr k),e⟩)
      (((t,ot),g),zeroExtend ρ (Size P Sid)) =
      (ProbOracleComp.runWith (algebraic sid) (Y t k) g).map
        (fun (v,g') => (v,((t,ot),g'),zeroExtend ρ (Size P Sid))) := by
  erw [QMachine.closedCall_inr (stockProgram sid init Y κ) (.inl (.inr k)) e
    (((t,ot),g),zeroExtend ρ (Size P Sid))]
  change (ProbOracleComp.runWith (closedHandler _) ((((stockProgram sid init Y κ).host W).handle
    (.inr ⟨.inl (.inr k),e⟩)).run ((t,ot),g)) (zeroExtend ρ (Size P Sid))).map _ = _
  erw [hostTape_program sid init Y κ t k e ot g, ProbOracleComp.runWith_map, run_hostProgram]
  erw [PMF.map_comp,PMF.map_comp]
  exact congrArg (fun f : α × State P Sid → α × ((Tape × BatchState P) × State P Sid) ×
    DeviceState (Wires.card (W ⊕ StockReg P Sid)) Ref Unit =>
      (ProbOracleComp.runWith (algebraic sid) (Y t k) g).map f) (funext fun ⟨_,_⟩ => rfl)

end EchoOT.BatchOT.Global.ReceiverPhysicalTrigger
