import EchoOT.BatchOT.Global.ReceiverRealReads
import EchoOT.BatchOT.Global.ReceiverFSFaithful

/-! A stock global execution of the real sender against a corrupted receiver. -/
noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverReal

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Programmable SessionRouting GlobalLayout
open ReceiverRealReads
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable [Nonempty P.Table] [Nonempty P.Seed]

abbrev Reg (P : Params) (Sid : Type) [Session Sid] :=
  Fin (addressBits P Sid + answerBits P)
abbrev SetupL (P : Params) (Sid : Type) [Session Sid] (_ : ℕ) :=
  PublicLend (addressBits P Sid) (answerBits P)
abbrev PL (P : Params) (_ : ℕ) := LP P
abbrev NL (P : Params) := ReceiverWrite.ClassicalL (Schedule P)

/-- A global resource exporting only the public XOR call. -/
def setup : QGlobalSetup (SetupL P Sid) PublicSpec := fun _ => {
  State := Sid → FixedTables.Tables P
  init := independentTables P Sid
  handle := fun .eval bank => do
    let _ ← ProbOracleComp.query (.inl ⟨addressBits P Sid + answerBits P,
      Function.Embedding.inr, .unitary (xorGate (answer (layout P Sid) {tables := bank}))⟩)
    pure ((),bank) }

def physicalRead {Lend : Type} (sid : Sid) (h : HashPort) (x : Word (h.inputBits P)) :
    ProbOracleComp (QPorts (Reg P Sid ⊕ Lend) (SetupL P Sid 0) PublicSpec) (Word (h.outputBits P)) :=
  ReceiverBasisRead.nativeWord (Sid := Sid) h <$>
    ReceiverBasisRead.readWord Function.Embedding.inl (encode sid h x)
      (fun op => ProbOracleComp.query (spec := QPorts (Reg P Sid ⊕ Lend) (SetupL P Sid 0) PublicSpec) (.inl op))
      (ProbOracleComp.query (spec := QPorts (Reg P Sid ⊕ Lend) (SetupL P Sid 0) PublicSpec) (.inr ⟨.eval,Function.Embedding.inl⟩))

def interpret {Lend : Type} (sid : Sid) :
    (q : ReceiverPhysicalTrigger.Action P) →
      ProbOracleComp (QPorts (Reg P Sid ⊕ Lend) (SetupL P Sid 0) PublicSpec)
        (ReceiverPhysicalTrigger.ActionSpec P q)
  | .inl ⟨h,x⟩ => physicalRead sid h x
  | .inr _ => pure false

def schedule (dflt : P.Table) (q : Schedule P) (st : Memory P) :
    ReceiverHonestProgram.Code P (Option (FS.Message P) × Memory P) :=
  match q with
  | .deliver i => if i = 0 then senderStep dflt st else pure (none,st)
  | .read i => pure ((if i = 0 then st.fromSender else st.fromReceiver),st)
  | .inject i m =>
    if i = 1 then senderStep dflt {st with fromReceiver := some m} else pure (none,st)

variable [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Only genuine public setup reads are available to the real endpoint.
The sender tape and evolving mailboxes belong to the protocol. -/
def protocol (sid : Sid) (encS : ProbComp P.EncCoins) :
    QGlobalProtocol 2 (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P))
      (SetupL P Sid) PublicSpec (fun _ => Reg P Sid) (PL P) (NL P) :=
  fun _ C => {
    State := Memory P
    init := (fun coins => { coins := coins }) <$> sendCoinsS P encS
    handle
      | .inl (i,x) => fun st => pure (if i ∈ C then (none,st) else party i x st)
      | .inr q => fun st =>
        if C = {1} then ProbOracleComp.simulate (interpret sid)
          (schedule (Classical.choice ‹Nonempty P.Table›) q st)
        else pure (none,st) }

abbrev RelaySpec (P : Params) (Sid : Type) [Session Sid] :=
  QPorts (Empty ⊕ Empty) (Sum.elim (Sum.elim (LP P) (fun _ : Schedule P => Empty)) (SetupL P Sid 0))
    (netSpec (RoutedNetQ 2 (BatchInput P) (Schedule P))
      (RoutedNetR (OTOutput P.Output) (Option (FS.Message P))) ⊕ₒ PublicSpec)

def adversary : QGlobalExecAdversary 2 (BatchInput P) (OTOutput P.Output)
    (Schedule P) (Option (FS.Message P)) (Schedule P) (Option (FS.Message P))
    (SetupL P Sid) PublicSpec (PL P) (NL P) (NL P) where
  Reg _ := Empty
  machine _ _ := {
    State := Unit
    init := pure ()
    handle := fun q _ => do
      let out : RoutedNetR (OTOutput P.Output) (Option (FS.Message P)) ← ProbOracleComp.query (spec := RelaySpec P Sid) (.inr ⟨.inl (.inr q), (Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Empty)⟩)
      return ((match out with | .inr msg => msg | .inl _ => none),()) }

def execution (sid : Sid) (encS : ProbComp P.EncCoins)
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output)
      (Schedule P) (Option (FS.Message P)) (SetupL P Sid) PublicSpec (PL P) (NL P))
    (κ : ℕ) (z : List Bool) : PMF Bool :=
  qgExec (setup (P := P) (Sid := Sid)) (protocol sid encS) adversary {1} Z κ z

def toClassical : Schedule P → ReceiverFSContext.ClassicalQuery P
  | .deliver i => .deliver i
  | .read i => .read i
  | .inject i m => .inject i m

omit [Session Sid] [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem schedule_eval (sid : Sid) (g : State P Sid) (dflt : P.Table) (q : Schedule P)
    (st : FS.State P) (hm : st.T = (g.tables sid).main) (hb : st.bind = (g.tables sid).bind)
    (hh : st.H = ⟨(g.tables sid).first,(g.tables sid).challenge⟩) :
    ProbOracleComp.runWith (ReceiverPhysicalTrigger.algebraic sid)
      (schedule dflt q (Memory.ofFS st)) g =
      PMF.pure (((ReceiverFSFaithful.classical (toClassical q) st).1,
        Memory.ofFS (ReceiverFSFaithful.classical (toClassical q) st).2),g) := by
  cases q with
  | deliver i =>
    fin_cases i
    · exact senderStep_eval sid g dflt st hm hb hh
    · rfl
  | read i => rfl
  | inject i m =>
    fin_cases i
    · rfl
    · exact senderStep_eval sid g dflt {st with fromReceiver := some m} hm hb hh

abbrev stock (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ) :=
  qgExecMachine (setup (P := P) (Sid := Sid)) (protocol sid encS) adversary κ {1}

omit [DecidableEq Sid] in
theorem stock_init_eval (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ) :
    (stock sid encS κ).init.eval =
      (independentTables P Sid).eval.bind fun bank =>
        (sendCoinsS P encS).eval.bind fun c => PMF.pure (((), {coins := c}),bank) := by
  rw [qgExecMachine_init]
  simp [setup, protocol, adversary]
  change ((independentTables P Sid >>= fun bank =>
    (fun c => (((), ({coins := c} : Memory P)),bank)) <$> sendCoinsS P encS).eval) = _
  rw [ProbComp.eval_bind]
  congr 1
  funext bank
  rw [ProbComp.eval_map, PMF.map]
  rfl

omit [DecidableEq Sid] in
theorem stock_party {W : Type} (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ)
    (i : Fin 2) (x : BatchInput P) (e : LP P (i,x) ↪ W)
    (st : Memory P) (bank : Sid → FixedTables.Tables P) :
    ((((stock sid encS κ).host W).handle (.inr ⟨.inl (.inl (i,x)),e⟩)).run (((),st),bank)) =
      pure ((party i x st).1, (((), (party i x st).2),bank)) := by
  fin_cases i
  · erw [qgExecMachine_host_party_of_notMem (hi := by decide)]
    simp only [protocol, Finset.mem_singleton]
    generalize party (0 : Fin 2) x st = y
    rcases y with ⟨out, st'⟩
    rfl
  · erw [qgExecMachine_host_party_of_mem (hi := by decide)]
    cases x <;> rfl

omit [DecidableEq Sid] in
theorem stock_public (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ)
    (st : Memory P) (bank : Sid → FixedTables.Tables P) :
    (((stock sid encS κ).handle (.inr .eval)).run (((),st),bank)) = (do
      WriteExecution.evalOn Function.Embedding.inr
        (xorGate (answer (layout P Sid) {tables := bank}))
      pure ((),(((),st),bank))) := by
  rfl

abbrev StockReg (P : Params) (Sid : Type) [Session Sid] := (Empty ⊕ Reg P Sid) ⊕ Empty

def scratch {W : Type} : Reg P Sid ↪ W ⊕ Reg P Sid :=
  Function.Embedding.inr

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem scratch_numbered {W : Type} [Wires W] :
    (scratch (P := P) (Sid := Sid) (W := W)).trans Wires.equiv.toEmbedding =
      Fin.natAddEmb (Wires.card W) := by
  ext i
  rfl

def closedAction {W : Type} (sid : Sid) (bank : Sid → FixedTables.Tables P) :
    (q : ReceiverPhysicalTrigger.Action P) →
      ProbOracleComp (ClosedPorts (W ⊕ Reg P Sid)) (ReceiverPhysicalTrigger.ActionSpec P q)
  | .inl ⟨h,x⟩ =>
    ReceiverBasisRead.nativeWord (Sid := Sid) h <$>
      ReceiverBasisRead.closedRead scratch (encode sid h x) (answer (layout P Sid) {tables := bank})
  | .inr _ => pure false

def realAlgebraic (sid : Sid) (bank : Sid → FixedTables.Tables P) :
    (q : ReceiverPhysicalTrigger.Action P) → Unit → PMF (ReceiverPhysicalTrigger.ActionSpec P q × Unit)
  | .inl ⟨h,x⟩, _ => PMF.pure (portAnswer (bank sid) h x,())
  | .inr _, _ => PMF.pure (false,())

open ReceiverBasisRead in
omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem run_closedAction {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (bank : Sid → FixedTables.Tables P)
    (q : ReceiverPhysicalTrigger.Action P) (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (W ⊕ Reg P Sid)) (closedAction sid bank q)
      (zeroExtend ρ (ReceiverPhysicalTrigger.Size P Sid)) =
      (realAlgebraic sid bank q ()).map (fun (v,_) => (v,zeroExtend ρ (ReceiverPhysicalTrigger.Size P Sid))) := by
  rcases q with ⟨h,x⟩ | req
  · unfold closedAction
    rw [ProbOracleComp.runWith_map]
    have hr :
        ProbOracleComp.runWith (closedHandler (W ⊕ Reg P Sid))
          (closedRead scratch (encode sid h x) (answer (layout P Sid) {tables := bank}))
          (zeroExtend ρ (ReceiverPhysicalTrigger.Size P Sid)) =
        PMF.pure (answer (layout P Sid) {tables := bank} (encode sid h x),
          zeroExtend ρ (ReceiverPhysicalTrigger.Size P Sid)) := by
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
    rw [hr]
    simp only [PMF.pure_map, Prod.map_apply, nativeWord_answer, realAlgebraic, id_eq]
  · rw [closedAction, ProbOracleComp.runWith_pure, realAlgebraic, PMF.pure_map]

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem run_closedProgram {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (bank : Sid → FixedTables.Tables P) (Y : ReceiverHonestProgram.Code P α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (W ⊕ Reg P Sid))
      (ProbOracleComp.simulate (closedAction sid bank) Y)
      (zeroExtend ρ (ReceiverPhysicalTrigger.Size P Sid)) =
      (ProbOracleComp.runWith (realAlgebraic sid bank) Y ()).map
        (fun (v,_) => (v,zeroExtend ρ (ReceiverPhysicalTrigger.Size P Sid))) := by
  induction Y using ProbOracleComp.induction with
  | pure v => rw [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map]
  | sample_bind n next ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.map_bind]
    exact congrArg (PMF.bind (ProbComp.unifFin n).eval) (funext ih)
  | query_bind q next ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      run_closedAction sid bank q, PMF.bind_map, PMF.map_bind]
    exact congrArg (PMF.bind (realAlgebraic sid bank q ())) (funext fun x => by
      rcases x with ⟨v,⟨⟩⟩
      exact ih v)

def stockWires {W : Type} : (W ⊕ Reg P Sid) ≃ (W ⊕ StockReg P Sid) :=
  Equiv.sumCongr (Equiv.refl W)
    ((Equiv.emptySum Empty (Reg P Sid)).symm.trans (Equiv.sumEmpty (Empty ⊕ Reg P Sid) Empty).symm)

set_option maxHeartbeats 1500000 in
open QMachine in
omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem run_closedProgram_stockWires {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (bank : Sid → FixedTables.Tables P) (Y : ReceiverHonestProgram.Code P α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (W ⊕ StockReg P Sid))
      (ProbOracleComp.simulate (wireMap stockWires.toEmbedding)
        (ProbOracleComp.simulate (closedAction sid bank) Y))
      (zeroExtend ρ (Wires.card (StockReg P Sid))) =
      (ProbOracleComp.runWith (realAlgebraic sid bank) Y ()).map
        (fun (v,_) => (v,zeroExtend ρ (Wires.card (StockReg P Sid)))) := by
  have h := runWith_closedHandler_wireMap (stockWires (P := P) (Sid := Sid) (W := W))
    (ProbOracleComp.simulate (closedAction sid bank) Y)
    (zeroExtend ρ (Wires.card (Reg P Sid)))
  rw [relabelState_zeroExtend _ (fun _ => rfl) ρ] at h
  erw [run_closedProgram sid bank Y ρ] at h
  rw [← h, PMF.map_comp]
  exact congrArg (fun s : DeviceState (Wires.card (W ⊕ StockReg P Sid)) Ref Unit =>
    (ProbOracleComp.runWith (realAlgebraic sid bank) Y ()).map (fun x => (x.1,s)))
    (relabelState_zeroExtend (stockWires (P := P) (Sid := Sid)) (fun _ => rfl) ρ)

end EchoOT.BatchOT.Global.ReceiverReal
