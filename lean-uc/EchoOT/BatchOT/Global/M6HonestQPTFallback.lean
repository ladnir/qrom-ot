import EchoOT.BatchOT.Global.M6HonestQPTInit
import EchoOT.BatchOT.Global.M6HonestQPTInstall
import EchoOT.BatchOT.Global.AuthHonestLocal

/-! # Explicit default tables for the real authenticated protocol -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace EchoOT.BatchOT.Global.M6HonestQPTFallback

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open EchoOT.BatchOT EchoOT.BatchOTq AuthenticatedLayout ReceiverRuntime
open M6HonestQPTInstall M6HonestQPTState

variable {P : Params} {Sid : Type} [Session Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

private abbrev M (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) := (OTReal.protocol sid encS keyS k C)

private theorem state_sender (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (h : C = {1}) :
    (M sid encS keyS k C).State = ReceiverRealReads.Memory P :=
  (state_eq P sid encS keyS k C).trans (ite_eq_left h)

private theorem state_both (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (h : C ≠ {1}) :
    (M sid encS keyS k C).State = OTReal.Local P :=
  (state_eq P sid encS keyS k C).trans (ite_eq_right h)

def scheduleCode (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (dflt : P.Table) (q : Schedule P) (s : (M sid encS keyS k C).State) :
    ReceiverHonestProgram.Code P (Option (FS.Message P) × (M sid encS keyS k C).State) :=
  if h : C = {1} then
    Prod.map id (cast (state_sender sid encS keyS k C h).symm) <$>
      ReceiverReal.schedule dflt q (cast (state_sender sid encS keyS k C h) s)
  else
    Prod.map id (cast (state_both sid encS keyS k C h).symm) <$>
      OTReal.network C dflt q (cast (state_both sid encS keyS k C h) s)

/-- Replace only the table used to decode malformed oracle responses. Under
well-formed native basis replies the same real flight formulas are applied. -/
def rawProtocol (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (dflt : P.Table) :
    QGlobalProtocol 2 (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P))
      (fun k => Inside (held sid 2) (SetupL P Sid k)) (Inside (held sid 2) (SetupR P))
      (fun _ => ReceiverReal.Reg P Sid) (ReceiverReal.PL P) (ReceiverReal.NL P) :=
  fun k C => {
    State := (M sid encS keyS k C).State
    init := (M sid encS keyS k C).init
    handle q s :=
      match q with
      | .inl j => ProbOracleComp.simulate (route sid j.1 k) (((M sid encS keyS k C).handle (.inl j)).run s)
      | .inr j => ProbOracleComp.simulate (route sid (activeParty (.inr j)) k)
          (ProbOracleComp.simulate (ReceiverReal.interpret sid) (scheduleCode sid encS keyS k C dflt j s))
  }

abbrev protocol (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (dflt : P.Table) :=
  M6RealExec.lowerProtocol (rawProtocol sid encS keyS dflt)

/-- The explicit-default schedule has the same source-to-stamped compiler law. -/
theorem activation (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (dflt : P.Table)
    (k : ℕ) (C : Finset (Fin 2)) (q : Schedule P) (s : (protocol sid encS keyS dflt k C).State) :
    (((Quantum.GlobalPort.bindTarget (protocol sid encS keyS dflt)) k C).handle (.inr q)).run s =
      ProbOracleComp.simulate (fun a => ProbOracleComp.simulate (M6SimLower.replace BasisGates.load)
        (installedInterpret sid (activeParty (.inr q)) a)) (scheduleCode sid encS keyS k C dflt q s) :=
  installed_source sid (activeParty (.inr q)) k _



/-- The parameterized protocol specializes to the stock real protocol at
its previous fallback. -/
theorem raw_original (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) :
    rawProtocol sid encS keyS (Classical.choice ‹Nonempty P.Table›) =
      AuthenticatedReal.protocol sid encS keyS := by
  funext k C
  apply congrArg (QMachine.mk (M sid encS keyS k C).State (M sid encS keyS k C).init)
  funext q s
  rcases q with ⟨i,x⟩ | q
  · change ProbOracleComp.simulate _ _ = ProbOracleComp.simulate _ _
    congr 1
    funext a
    rcases a with _ | ⟨_ | _,_⟩ <;> rfl
  · have allCases : ∀ C : Finset (Fin 2), C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ := by decide
    rcases allCases C with rfl | rfl | rfl | rfl
    all_goals
      change ProbOracleComp.simulate _ (ProbOracleComp.simulate _ _) =
        ProbOracleComp.simulate _ (ProbOracleComp.simulate _ _)
      congr 1
      · funext a
        cases q <;> rcases a with _ | ⟨_ | _,_⟩ <;> rfl
      · congr 1
        change id <$> _ = _
        rw [id_map]
        rfl


open Programmable ReceiverPhysicalTrigger
variable [DecidableEq Sid]

private def registeredBank (bank : Sid → FixedTables.Tables P) : State P Sid :=
  { tables := bank, registered := fun _ => some .receiver }

omit [Session Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem registered_readonly (sid : Sid) (bank : Sid → FixedTables.Tables P)
    (j : Action P) :
    algebraic sid j (registeredBank bank) =
      (ReceiverReal.realAlgebraic sid bank j ()).map (fun (v,_) => (v,registeredBank bank)) := by
  rcases j with ⟨h,x⟩ | req
  · rw [ReceiverReal.realAlgebraic, algebraic, PMF.pure_map]
    rfl
  · rw [ReceiverReal.realAlgebraic, algebraic, PMF.pure_map,
      installFresh_duplicate _ _ _ (by rfl)]

omit [Session Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem run_registered {α : Type} (sid : Sid) (bank : Sid → FixedTables.Tables P)
    (Y : ReceiverHonestProgram.Code P α) :
    ProbOracleComp.runWith (algebraic sid) Y (registeredBank bank) =
      (ProbOracleComp.runWith (ReceiverReal.realAlgebraic sid bank) Y ()).map
        (fun (v,_) => (v,registeredBank bank)) := by
  induction Y using ProbOracleComp.induction with
  | pure v => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
  | sample_bind n next ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.map_bind]
    exact congrArg (PMF.bind (ProbComp.unifFin n).eval) (funext ih)
  | query_bind j next ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, registered_readonly sid bank j,
      PMF.bind_map, PMF.map_bind]
    exact congrArg (PMF.bind (ReceiverReal.realAlgebraic sid bank j ())) (funext fun ⟨v,⟨⟩⟩ => ih v)

omit [Session Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem of_registered {α : Type} (sid : Sid) (bank : Sid → FixedTables.Tables P)
    (Y Z : ReceiverHonestProgram.Code P α)
    (h : ProbOracleComp.runWith (algebraic sid) Y (registeredBank bank) =
      ProbOracleComp.runWith (algebraic sid) Z (registeredBank bank)) :
    ProbOracleComp.runWith (ReceiverReal.realAlgebraic sid bank) Y () =
      ProbOracleComp.runWith (ReceiverReal.realAlgebraic sid bank) Z () := by
  rw [run_registered, run_registered] at h
  have h' := congrArg (PMF.map (fun z : α × State P Sid => (z.1, ()))) h
  have he : (fun z : α × Unit => (z.1, ())) = id := funext fun ⟨_,⟨⟩⟩ => rfl
  simpa only [PMF.map_comp, Function.comp_def, he, PMF.map_id] using h'

/-- Reconstruct the reference state from the current real state and the live
tables. This is a proof representation and is not stored in the machine. -/
private def asFS (t : FixedTables.Tables P) (s : OTReal.Local P) : FS.State P :=
  ⟨t.main,t.bind,⟨t.first,t.challenge⟩,s.r,s.sender.coins,s.choice,s.sender.pairs,s.receiver,
    s.sender.sender,s.sender.sentPayload,s.sender.fromSender,s.sender.fromReceiver⟩

omit [Session Sid] [Nonempty P.Table] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem full_fallback_irrel (sid : Sid) (bank : Sid → FixedTables.Tables P)
    (C : Finset (Fin 2)) (q : Schedule P) (s : OTReal.Local P) (d d' : P.Table) :
    ProbOracleComp.runWith (ReceiverReal.realAlgebraic sid bank) (OTReal.network C d q s) () =
      ProbOracleComp.runWith (ReceiverReal.realAlgebraic sid bank) (OTReal.network C d' q s) () := by
  apply of_registered
  let fs := asFS (bank sid) s
  exact (OTReal.network_eval sid (registeredBank bank) C d q fs ⟨rfl,rfl,rfl⟩).trans
    (OTReal.network_eval sid (registeredBank bank) C d' q fs ⟨rfl,rfl,rfl⟩).symm

omit [Session Sid] [Nonempty P.Table] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem sender_fallback_irrel (sid : Sid) (bank : Sid → FixedTables.Tables P)
    (q : Schedule P) (s : ReceiverRealReads.Memory P) (r : RecvCoins P) (d d' : P.Table) :
    ProbOracleComp.runWith (ReceiverReal.realAlgebraic sid bank) (ReceiverReal.schedule d q s) () =
      ProbOracleComp.runWith (ReceiverReal.realAlgebraic sid bank) (ReceiverReal.schedule d' q s) () := by
  apply of_registered
  let fs := asFS (bank sid) { sender := s, r := r }
  exact (ReceiverReal.schedule_eval sid (registeredBank bank) d q fs rfl rfl rfl).trans
    (ReceiverReal.schedule_eval sid (registeredBank bank) d' q fs rfl rfl rfl).symm

/-- A valid basis read returns the typed table value. Consequently both
default tables induce exactly the same schedule law on every local state. -/
theorem schedule_fallback_irrel (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (q : Schedule P) (s : (M sid encS keyS k C).State)
    (bank : Sid → FixedTables.Tables P) (r : RecvCoins P) (d d' : P.Table) :
    ProbOracleComp.runWith (ReceiverReal.realAlgebraic sid bank) (scheduleCode sid encS keyS k C d q s) () =
      ProbOracleComp.runWith (ReceiverReal.realAlgebraic sid bank) (scheduleCode sid encS keyS k C d' q s) () := by
  unfold scheduleCode
  by_cases h : C = {1}
  · rw [dite_eq_left h, dite_eq_left h, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
      sender_fallback_irrel sid bank q _ r d d']
  · rw [dite_eq_right h, dite_eq_right h, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
      full_fallback_irrel sid bank C q _ d d']



/-- Exact law of the physical basis code, with the private scratch initialized
to zero and restored after the activation. The ambient reference is arbitrary. -/
theorem closed_basis_fallback_irrel {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (q : Schedule P) (s : (M sid encS keyS k C).State)
    (bank : Sid → FixedTables.Tables P) (r : RecvCoins P) (d d' : P.Table)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (W ⊕ ReceiverReal.StockReg P Sid))
      (ProbOracleComp.simulate (wireMap (ReceiverReal.stockWires (W := W)).toEmbedding)
        (ProbOracleComp.simulate (ReceiverReal.closedAction sid bank)
          (scheduleCode sid encS keyS k C d q s)))
      (zeroExtend ρ (Wires.card (ReceiverReal.StockReg P Sid))) =
    ProbOracleComp.runWith (closedHandler (W ⊕ ReceiverReal.StockReg P Sid))
      (ProbOracleComp.simulate (wireMap (ReceiverReal.stockWires (W := W)).toEmbedding)
        (ProbOracleComp.simulate (ReceiverReal.closedAction sid bank)
          (scheduleCode sid encS keyS k C d' q s)))
      (zeroExtend ρ (Wires.card (ReceiverReal.StockReg P Sid))) := by
  rw [ReceiverReal.run_closedProgram_stockWires, ReceiverReal.run_closedProgram_stockWires,
    schedule_fallback_irrel sid encS keyS k C q s bank r d d']


end EchoOT.BatchOT.Global.M6HonestQPTFallback
