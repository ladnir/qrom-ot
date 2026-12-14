import EchoOT.BatchOT.Global.ReceiverIdealExchange

/-! # Interpreting the receiver controller's native finite reads at fixed tables -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.ReceiverIdealLocal
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq EchoOT.BatchOTq.Receiver Compact FixedTables

variable {P : Params} {α : Type}

/-- Deterministic semantics of the empty-register classical fragment.
ReceiverCore's two typed read instructions keep the OT state and get exactly
one cell. Party calls thread the OT state. -/
def step (T : Tables P) :
    (q : QOp Empty ⊕ (Σ g, ReceiverCore.Lend P g ↪ Empty)) →
    BatchState P → ReceiverCore.Ports P Empty q × BatchState P
  | .inl ⟨_,_,.unitary _⟩,s => ((),s)
  | .inl ⟨_,_,.measure⟩,s => (0,s)
  | .inr ⟨.inl q,_⟩,s => ReceiverIdeal.idealStep q s
  | .inr ⟨.inr (.inl (.read x)),_⟩,s => (T.main x,s)
  | .inr ⟨.inr (.inr (.read x)),_⟩,s => (T.bind x,s)
  | .inr ⟨.inr (.inl (.query _)),_⟩,s => ((),s)
  | .inr ⟨.inr (.inr (.query _)),_⟩,s => ((),s)

def plain (T : Tables P) : Machine OracleSpec.empty (ReceiverCore.Ports P Empty) where
  State := BatchState P
  init := pure {}
  handle q s := pure (step T q s)

private theorem algebraic_pure (T : Tables P) (q) (s : BatchState P) :
    ReceiverIdeal.algebraic T q s = PMF.pure (step T q s) := by
  rcases q with ⟨_,_,a⟩ | ⟨(i | q | q),e⟩
  · cases a <;> rfl
  · rfl
  · cases q <;> rfl
  · cases q <;> rfl

theorem eval_plain (T : Tables P) (Y : ProbOracleComp (ReceiverCore.Ports P Empty) α) (s : BatchState P) :
    (ProbOracleComp.runWith (fun (e : Empty) (_ : Unit) => nomatch e) ((plain T).runFrom Y s) ()).map Prod.fst =
      ProbOracleComp.runWith (ReceiverIdeal.algebraic T) Y s := by
  induction Y using ProbOracleComp.induction generalizing s with
  | pure => simp [Machine.runFrom_pure,ProbOracleComp.runWith_pure]
  | sample_bind n next ih =>
    rw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,PMF.bind_map,
      Function.comp_apply,PMF.map_bind,ih]
    rfl
  | query_bind q next ih =>
    simp only [Machine.runFrom_bind, Machine.runFrom_query, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, algebraic_pure, PMF.pure_bind]
    change PMF.map Prod.fst (((ProbOracleComp.runWith _ (pure (step T q s)) ()).bind _)) = _
    rw [ProbOracleComp.runWith_pure,PMF.pure_bind]
    exact ih (step T q s).1 (step T q s).2

theorem answers (T : Tables P) (ot : BatchState P) :
    AnswersReads (ReceiverCore.throughOracle (plain T)) T.main T.bind ot :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The two passes of the real core compute exactly the packet and chosen
tag vector in the audited F4 transition. -/
theorem f4 [Nonempty P.Table] [Nonempty P.Offset] (encS : ProbComp P.EncCoins)
    (T : Tables P) (ot : BatchState P) (r : P.Row → P.L) (η : P.Salt)
    (ξ : Glue.RCoin P) (K : P.Flight1) (ρ : P.Seed) (o : P.Check → ZMod 2) :
    ProbOracleComp.runWith (ReceiverIdeal.algebraic T)
      (ProbOracleComp.simulate ReceiverCore.oracle (readReceiverF4 encS r η ξ K ρ o)) ot =
      PMF.pure (((Glue.rowsPart P encS).pkt T.main r η ξ K ρ, HiddenSpike.tagsO r η T.main o ρ),ot) := by
  rw [← eval_plain, ReceiverCore.runFrom_throughOracle, runFrom_readReceiverF4 (answers T ot)]
  simp only [ProbOracleComp.runWith_pure,PMF.pure_map]

/-- The actual finite F6 read program uses precisely the output cells of the
selected string, including after a late offer becomes available. -/
theorem f6 [Nonempty P.Table] (T : Tables P) (ot : BatchState P) (r : P.Row → P.L)
    (ζ : P.OutSalt) (u : P.Flight5) (oM : Fin P.n → P.M) (v : P.Output) :
    ProbOracleComp.runWith (ReceiverIdeal.algebraic T)
      (ProbOracleComp.simulate ReceiverCore.oracle (readReceiverF6 r ζ u oM v)) ot =
      PMF.pure ((ζ, Sim.simF6 r ζ T.main u oM v),ot) := by
  rw [← eval_plain, ReceiverCore.runFrom_throughOracle, runFrom_readReceiverF6 (answers T ot)]
  simp only [ProbOracleComp.runWith_pure,PMF.pure_map]

end EchoOT.BatchOT.Global.ReceiverIdealLocal
