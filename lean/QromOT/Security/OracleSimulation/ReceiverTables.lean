module

public import QromOT.Security.OracleSimulation.ReceiverCore
public import QromOT.Security.OracleSimulation.ReceiverCoin

/-! # Receiver-controller activations with the routed table backends -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.ReceiverCore

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Compact
  QromOT.BatchOTq.Receiver.Glue QromOT.BatchOTq.Receiver.HiddenSpike QromOT.BatchOTq.Receiver.Sim
  Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params} {V : Type}

section Interpret

variable {ι : Type} {I : ι → Type} (M : Machine I (Ports P V))

/-- The same backend accepting protocol read programs through the routed-port translation. -/
def throughOracle : Machine I (ROPorts P V) where
  State := M.State
  init := M.init
  handle q s := M.runFrom (oracle q) s

theorem runFrom_throughOracle {α : Type} (p : ProbOracleComp (ROPorts P V) α) (s : M.State) :
    M.runFrom (ProbOracleComp.simulate oracle p) s = (throughOracle M).runFrom p s := by
  induction p using ProbOracleComp.induction generalizing s with
  | pure => rfl
  | sample_bind k cont ih =>
    erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      Machine.runFrom_bind M, Machine.runFrom_bind (throughOracle M)]
    simp only [Machine.runFrom_sample, ih]
    rfl
  | query_bind q cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, Machine.runFrom_bind, ih]
    rfl

end Interpret

variable [Nonempty P.Table] [Nonempty P.Offset]

/-- Both concrete table handlers, passing ideal calls to the next machine. -/
noncomputable abbrev tables (P : Params) [Nonempty P.Table] :=
  Parallel.keepRight (Parallel.pair (tableMain P) (tableBind P)) (FLend P) (FSpec P)

variable {O L U : Type} (e : (O ⊕ (Empty ⊕ Empty)) ⊕ L ↪ U)

omit [Nonempty P.Offset] in
/-- Reads issued by the actual controller translation consult the corresponding backend
table and leave the two tables unchanged. -/
theorem tables_answers (T : P.Table) (Hb : P.BindTable) :
    AnswersReads (throughOracle ((tables P).below O e)) T Hb (T, Hb) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

omit [Nonempty P.Offset] in
theorem tables_ideal (g : FQ P) (T : P.Table) (Hb : P.BindTable) :
    ((tables P).below O e).runFrom (ideal g) (T, Hb) =
      (fun v => (v, T, Hb)) <$> callF (V := U) g := by
  erw [ideal, Machine.runFrom_query, QMachine.below_handle_inr]
  change ProbOracleComp.simulate (wireMap _) ((fun v => (v, T, Hb)) <$>
    ProbOracleComp.query (spec := QPorts _ (FLend P) (FSpec P)) (.inr ⟨g, Function.Embedding.inr⟩)) = _
  erw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, wireMap_inr]
  congr 3
  apply congrArg (fun l : FLend P g ↪ U => (⟨g,l⟩ : Σ q, FLend P q ↪ U))
  cases g <;> apply Subsingleton.elim

variable (encS : ProbComp P.EncCoins)

/-- The complete fourth-flight transition on the actual routed table machines. -/
theorem tables_send_f3 (s : Memory P) (f1 : P.Flight1) (ρ : P.Seed)
    (hs : s.phase = .wait3 f1) (T : P.Table) (Hb : P.BindTable) :
    ((tables P).below O e).runFrom (send encS s (.f3 ρ)) (T, Hb) =
      (do
        let o ← ProbOracleComp.sample (ProbComp.uniform (P.Check → ZMod 2))
        let f4 : P.Flight4 := ((rowsPart P encS).pkt T s.r s.η s.ξ f1 ρ, tagsO s.r s.η T o ρ)
        return ((some (.f4 f4), {s with
          phase := .wait5, out := some (.f4 f4), programmed := some f4.1}), T, Hb)) := by
  simp only [send, hs]
  erw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]
  congr 1
  funext o
  erw [Machine.runFrom_bind, runFrom_throughOracle, runFrom_readReceiverF4 (tables_answers e T Hb),
    pure_bind]
  rfl

/-- Interpret the compact state for comparison at fixed tables and a fixed audit witness
`W`. The binding table exposed by the older simulator includes the pending overwrite. -/
def withTables (s : Memory P) (T : P.Table) (Hb : P.BindTable) (W : WTab P) :
    SimState P (rowsPart P encS) :=
  ⟨T, s.r, s.η, s.ξ, s.ζ, (W, s.oM), s.phase, s.out,
    s.programmed.elim Hb (fun p => Function.update Hb p s.h), s.h, s.rOut⟩

/-- Averaging the audited flight-four transition over the private table produces exactly
the table-backed controller's transition, including the programmed digest, outgoing frame,
and device state. Both replies erase the spent private table. -/
theorem tables_send_f3_audited {τ : Type} (dev : (q : _) → StateT τ PMF (QPorts U (FLend P)
    (FSpec P) q)) (t : τ) (s : Memory P) (f1 : P.Flight1) (ρ : P.Seed)
    (hs : s.phase = .wait3 f1) (hp : s.programmed = none) (T : P.Table) (Hb : P.BindTable) :
    (ProbOracleComp.runWith dev (((tables P).below O e).runFrom (send encS s (.f3 ρ)) (T, Hb)) t).map
      (fun (x,t') => ((x.1.1, withTables encS x.1.2 x.2.1 x.2.2 (fun _ => 0)), t')) =
    (Probability.PMF.uniformOfFintype (WTab P)).bind fun W =>
      (ProbOracleComp.runWith dev (simSend (withTables encS s T Hb W) (.f3 ρ)) t).map
        (fun ((v,s'),t') => ((v, setOpposite (fun _ => 0) s'), t')) := by
  rw [tables_send_f3 e encS s f1 ρ hs]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_uniform,
    ProbOracleComp.runWith_pure, PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_apply]
  rw [← oppositeTags_uniform s.η ρ, PMF.bind_map]
  congr 1
  funext W
  simp only [Function.comp_apply, simSend, withTables, hs, hp, ProbOracleComp.runWith_pure,
    PMF.pure_map]
  rfl
/-- On flight five the table-served controller has exactly the audited interaction with
the ideal functionality, including its stall branch and each undelivered reply. -/
theorem tables_send_f5 (s : Memory P) (f5 : P.Flight5) (hs : s.phase = .wait5)
    (T : P.Table) (Hb : P.BindTable) (W : WTab P) :
    (fun z => (z.1.1, withTables encS z.1.2 z.2.1 z.2.2 W)) <$>
        ((tables P).below O e).runFrom (send encS s (.f5 f5)) (T, Hb) =
      simF5 (V := U) (withTables encS s T Hb W) f5 := by
  simp only [send, hs, simF5]
  erw [Machine.runFrom_bind, tables_ideal, bind_map_left, map_bind]
  congr 1
  funext st
  split
  · erw [Machine.runFrom_bind, tables_ideal, bind_map_left, map_bind]
    congr 1
    funext _
    erw [Machine.runFrom_bind, tables_ideal, bind_map_left, map_bind]
    congr 1
    funext _
    erw [Machine.runFrom_bind, tables_ideal, bind_map_left, map_bind]
    congr 1
    funext o
    dsimp only [Prod.fst, Prod.snd]
    split
    · erw [Machine.runFrom_bind, runFrom_throughOracle,
        runFrom_readReceiverF6 (tables_answers e T Hb), pure_bind]
      rfl
    · split
      · exact False.elim (by solve_by_elim)
      · rfl
  · rfl

/-- Every sender submission outside the unique third-flight transition agrees with the
audited machine before averaging over private coins. This includes all malformed and repeated
messages and the entire ideal interaction on a valid fifth flight. -/
theorem tables_send_other (s : Memory P) (m : Flight P)
    (hn : ∀ f1 ρ, s.phase = .wait3 f1 → m = .f3 ρ → False)
    (T : P.Table) (Hb : P.BindTable) (W : WTab P) :
    (fun z => (z.1.1, withTables encS z.1.2 z.2.1 z.2.2 W)) <$>
        ((tables P).below O e).runFrom (send encS s m) (T, Hb) =
      simSend (V := U) (withTables encS s T Hb W) m := by
  obtain ⟨r,η,ξ,ζ,h,oM,ph,out,rOut,pg⟩ := s
  cases ph <;> cases m <;> first
    | exact (hn _ _ rfl rfl).elim
    | exact tables_send_f5 e encS _ _ rfl T Hb W
    | rfl

end QromOT.BatchOTq.Compact.ReceiverCore
