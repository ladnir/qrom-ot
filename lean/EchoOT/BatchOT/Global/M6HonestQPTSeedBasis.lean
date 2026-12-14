import EchoOT.BatchOT.Global.M6HonestQPTSeed

/-! The explicit challenge default preserves the complete basis execution
against the typed live bank, with arbitrary external reference state. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTSeed

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq AuthenticatedLayout ReceiverRuntime Programmable ReceiverPhysicalTrigger
open M6HonestQPTState M6HonestQPTInstall

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

private abbrev M (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) := OTReal.protocol sid encS keyS k C

omit [DecidableEq Sid] in
private theorem senderState (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (h : C = {1}) :
    (M sid encS keyS k C).State = ReceiverRealReads.Memory P :=
  (state_eq P sid encS keyS k C).trans (ite_eq_left h)

omit [DecidableEq Sid] in
private theorem localState (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (h : C ≠ {1}) :
    (M sid encS keyS k C).State = OTReal.Local P :=
  (state_eq P sid encS keyS k C).trans (ite_eq_right h)

def scheduleCode (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (seed : P.Seed) (d : P.Table) (q : Schedule P)
    (s : (M sid encS keyS k C).State) :
    ReceiverHonestProgram.Code P (Option (FS.Message P) × (M sid encS keyS k C).State) :=
  if h : C = {1} then
    Prod.map id (cast (senderState sid encS keyS k C h).symm) <$>
      schedule seed d q (cast (senderState sid encS keyS k C h) s)
  else
    Prod.map id (cast (localState sid encS keyS k C h).symm) <$>
      network C seed d q (cast (localState sid encS keyS k C h) s)

omit [Session Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem realAlgebraic_congr {α : Type} (sid : Sid) (bank : Sid → FixedTables.Tables P)
    (Y Z : ReceiverHonestProgram.Code P α)
    (h : ProbOracleComp.runWith (algebraic sid) Y {tables := bank, registered := fun _ => some .receiver} =
      ProbOracleComp.runWith (algebraic sid) Z {tables := bank, registered := fun _ => some .receiver}) :
    ProbOracleComp.runWith (ReceiverReal.realAlgebraic sid bank) Y () =
      ProbOracleComp.runWith (ReceiverReal.realAlgebraic sid bank) Z () := by
  let g : State P Sid := {tables := bank, registered := fun _ => some .receiver}
  have hj (j : Action P) : algebraic sid j g =
      (ReceiverReal.realAlgebraic sid bank j ()).map (fun (v,_) => (v,g)) := by
    rcases j with ⟨p,x⟩ | req
    · rw [ReceiverReal.realAlgebraic,algebraic,PMF.pure_map]
    · rw [ReceiverReal.realAlgebraic,algebraic,PMF.pure_map,installFresh_duplicate _ _ _ (by rfl)]
  have hr (K : ReceiverHonestProgram.Code P α) :
      ProbOracleComp.runWith (algebraic sid) K g =
        (ProbOracleComp.runWith (ReceiverReal.realAlgebraic sid bank) K ()).map
          (fun (v,_) => (v,g)) := by
    induction K using ProbOracleComp.induction with
    | pure v => simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    | sample_bind n next ih =>
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.map_bind]
      exact congrArg (PMF.bind (ProbComp.unifFin n).eval) (funext ih)
    | query_bind j next ih =>
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hj j, PMF.bind_map, PMF.map_bind]
      exact congrArg (PMF.bind (ReceiverReal.realAlgebraic sid bank j ())) (funext fun ⟨v,⟨⟩⟩ => ih v)
  change ProbOracleComp.runWith (algebraic sid) Y g = ProbOracleComp.runWith (algebraic sid) Z g at h
  rw [hr Y, hr Z] at h
  have hp := congrArg (PMF.map (fun v : α × State P Sid => (v.1, ()))) h
  have he : (fun v : α × Unit => (v.1, ())) = id := funext fun ⟨_,⟨⟩⟩ => rfl
  simpa only [PMF.map_comp,Function.comp_def,he,PMF.map_id] using hp

theorem scheduleCode_eval (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (q : Schedule P) (s : (M sid encS keyS k C).State)
    (seed : P.Seed) (d : P.Table) (bank : Sid → FixedTables.Tables P) :
    ProbOracleComp.runWith (ReceiverReal.realAlgebraic sid bank) (scheduleCode sid encS keyS k C seed d q s) () =
      ProbOracleComp.runWith (ReceiverReal.realAlgebraic sid bank)
        (M6HonestQPTFallback.scheduleCode sid encS keyS k C d q s) () := by
  apply realAlgebraic_congr
  unfold scheduleCode M6HonestQPTFallback.scheduleCode
  by_cases h : C = {1}
  · rw [dite_eq_left h,dite_eq_left h,ProbOracleComp.runWith_map,ProbOracleComp.runWith_map,
      schedule_eval]
  · rw [dite_eq_right h,dite_eq_right h,ProbOracleComp.runWith_map,ProbOracleComp.runWith_map,
      network_eval]

theorem closed_basis {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (q : Schedule P) (s : (M sid encS keyS k C).State)
    (seed : P.Seed) (d : P.Table) (bank : Sid → FixedTables.Tables P)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (W ⊕ ReceiverReal.StockReg P Sid))
      (ProbOracleComp.simulate (wireMap (ReceiverReal.stockWires (W := W)).toEmbedding)
        (ProbOracleComp.simulate (ReceiverReal.closedAction sid bank)
          (scheduleCode sid encS keyS k C seed d q s)))
      (zeroExtend ρ (Wires.card (ReceiverReal.StockReg P Sid))) =
    ProbOracleComp.runWith (closedHandler (W ⊕ ReceiverReal.StockReg P Sid))
      (ProbOracleComp.simulate (wireMap (ReceiverReal.stockWires (W := W)).toEmbedding)
        (ProbOracleComp.simulate (ReceiverReal.closedAction sid bank)
          (M6HonestQPTFallback.scheduleCode sid encS keyS k C d q s)))
      (zeroExtend ρ (Wires.card (ReceiverReal.StockReg P Sid))) := by
  rw [ReceiverReal.run_closedProgram_stockWires,ReceiverReal.run_closedProgram_stockWires,scheduleCode_eval]

end EchoOT.BatchOT.Global.M6HonestQPTSeed
