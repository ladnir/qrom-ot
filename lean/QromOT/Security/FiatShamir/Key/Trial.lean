import QromOT.Security.FiatShamir.Sender.Routed

/-! # The single challenge read in the native four-round sender reduction -/
noncomputable section
namespace QromOT.BatchOT.FS
open QromOT.BatchOTq Cslib Cslib.Quantum CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
variable {P : Params}

abbrev KeyPorts (P : Params) (W : Type) := QPorts W (fun _ : Sender.KeyQ => Empty) (Sender.KeySpec P)

private def deviceOnly {W : Type} : (q : QOp (W ⊕ Empty) ⊕ (Σ _ : Empty, Empty ↪ W ⊕ Empty)) →
    ProbOracleComp (KeyPorts P W) (ClosedPorts (W ⊕ Empty) q)
  | .inl op => ProbOracleComp.query (spec := KeyPorts P W) (.inl (op.map (Equiv.sumEmpty W Empty).toEmbedding))
  | .inr ⟨e,_⟩ => e.elim

private theorem deviceStep {W : Type} (law : ProbComp (Lattice.Challenge P)) (κ : ℕ)
    (q) (ch : Lattice.Challenge P) :
    (((Sender.keyWorld P law κ).host W).runFrom (deviceOnly q) ch) =
      (fun x => (x,ch)) <$> ProbOracleComp.query (spec := ClosedPorts (W ⊕ Empty)) q := by
  rcases q with op | ⟨e,_⟩
  · erw [Machine.runFrom_query,QMachine.host_handle_inl]
    have emb : (Equiv.sumEmpty W Empty).toEmbedding.trans Function.Embedding.inl =
        Function.Embedding.refl (W ⊕ Empty) := by
      ext x
      cases x with
      | inl x => rfl
      | inr x => exact x.elim
    cases op with
    | mk n w g =>
      congr 2
      have wEq : (w.trans (Equiv.sumEmpty W Empty).toEmbedding).trans Function.Embedding.inl = w := by
        change w.trans ((Equiv.sumEmpty W Empty).toEmbedding.trans Function.Embedding.inl) = w
        rw [emb]
        rfl
      exact congrArg (fun v => Sum.inl (QOp.mk n v g)) wEq
  · exact e.elim

private theorem deviceRun {W α : Type} (law : ProbComp (Lattice.Challenge P)) (κ : ℕ)
    (Z : ProbOracleComp (ClosedPorts (W ⊕ Empty)) α) (ch : Lattice.Challenge P) :
    (((Sender.keyWorld P law κ).host W).runFrom (ProbOracleComp.simulate deviceOnly Z) ch) =
      (fun x => (x,ch)) <$> Z := by
  induction Z using ProbOracleComp.induction with
  | pure a => simp only [ProbOracleComp.simulate_pure,map_pure]; rfl
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample,map_bind]
    erw [Machine.runFrom_bind,Machine.runFrom_sample,bind_map_left]
    exact congrArg _ (funext ih)
  | query_bind q cont ih =>
    simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,map_bind]
    erw [Machine.runFrom_bind,deviceStep,bind_map_left]
    exact congrArg _ (funext ih)

private theorem keyRead {W : Type} (law : ProbComp (Lattice.Challenge P)) (κ : ℕ) (ch : Lattice.Challenge P) :
    (((Sender.keyWorld P law κ).host W).runFrom (liftC Sender.KeyQ.challenge) ch) = pure (ch,ch) := by
  erw [Machine.runFrom_query,QMachine.host_handle_inr]
  rfl

private def trialCharge {W : Type} : QOp W ⊕ (Σ _ : Sender.KeyQ, Empty ↪ W) → ℕ
  | .inl _ => 0
  | .inr _ => 1

private theorem freeDevice {W X : Type} (Z : ProbOracleComp (ClosedPorts (W ⊕ Empty)) X) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) trialCharge)
      (ProbOracleComp.simulate (deviceOnly (P := P)) Z) 0 := by
  apply ProbOracleComp.isCostBounded_simulate (cost := fun _ => 0)
  · rintro (op | ⟨e,_⟩)
    · exact OracleComp.IsCostBounded.query _
    · exact e.elim
  · exact OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun x => by cases x <;> rfl) Z



section ReadOnce
/-- Read the key challenge once and continue on the caller's own quantum
register. The underlying key world contributes an empty private register. -/
def readChallenge {V α : Type} (k : Lattice.Challenge P → ProbOracleComp (ClosedPorts V) α) :
    ProbOracleComp (KeyPorts P V) α := do
  let ch ← liftC Sender.KeyQ.challenge
  ProbOracleComp.simulate deviceOnly (ProbOracleComp.simulate
    (wireMap (Equiv.sumEmpty V Empty).symm.toEmbedding) (k ch))

theorem readChallenge_once {V α : Type} (k : Lattice.Challenge P → ProbOracleComp (ClosedPorts V) α) :
    OracleComp.IsCostBounded (portCost (fun _ : Sender.KeyQ => 1)) (readChallenge k) 1 := by
  have eqCost : portCost (LE := fun _ : Sender.KeyQ => Empty) (WZ := V) (fun _ => 1) =
      Sum.elim (fun _ => 0) trialCharge := by funext x; rcases x with _ | _ | _ <;> rfl
  rw [eqCost]
  exact (OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => freeDevice _

theorem readChallenge_runFrom {V α : Type} (law : ProbComp (Lattice.Challenge P)) (κ : ℕ)
    (k : Lattice.Challenge P → ProbOracleComp (ClosedPorts V) α) (ch : Lattice.Challenge P) :
    Prod.fst <$> (((Sender.keyWorld P law κ).host V).runFrom (readChallenge k) ch) =
      ProbOracleComp.simulate (wireMap (Equiv.sumEmpty V Empty).symm.toEmbedding) (k ch) := by
  unfold readChallenge
  erw [Machine.runFrom_bind,keyRead,pure_bind,deviceRun,Functor.map_map]
  exact id_map _

/-- Running a closed continuation after appending an empty key-world register
preserves an arbitrary joint state on the caller and its fresh workspace. -/
theorem emptyWorkspace {W O Ref α : Type} [Wires W] [Wires O] [Fintype Ref] [DecidableEq Ref]
    (ψ : DeviceState (Wires.card W) Ref Unit) (p : ProbOracleComp (ClosedPorts (W ⊕ O)) α) :
    (ProbOracleComp.runWith (closedHandler ((W ⊕ O) ⊕ Empty))
      (ProbOracleComp.simulate (wireMap (Equiv.sumEmpty (W ⊕ O) Empty).symm.toEmbedding) p)
      (zeroExtend (zeroExtend ψ (Wires.card O)) (Wires.card Empty))).map Prod.fst =
      (ProbOracleComp.runWith (closedHandler (W ⊕ O)) p (zeroExtend ψ (Wires.card O))).map Prod.fst := by
  let a := Equiv.sumAssoc W O Empty
  let b := Equiv.sumCongr (Equiv.refl W) (Equiv.sumEmpty O Empty).symm
  let i := (Equiv.sumEmpty (W ⊕ O) Empty).symm
  have h : i.toEmbedding.trans a.toEmbedding = b.toEmbedding := by
    ext x; cases x <;> rfl
  rw [← runWith_closedHandler_wireMap_fst a,simulate_wireMap_wireMap,h,
    relabelState_sumAssoc_zeroExtend,← relabelState_zeroExtend b (fun _ => rfl) ψ,
    runWith_closedHandler_wireMap_fst]

theorem readChallenge_run {W O Ref α : Type} [Wires W] [Wires O] [Fintype Ref] [DecidableEq Ref]
    (law : ProbComp (Lattice.Challenge P)) (κ : ℕ) (ψ : DeviceState (Wires.card W) Ref Unit)
    (k : Lattice.Challenge P → ProbOracleComp (ClosedPorts (W ⊕ O)) α) :
    (Sender.keyWorld P law κ).run (readChallenge k) (zeroExtend ψ (Wires.card O)) =
      law.eval.bind fun ch => (ProbOracleComp.runWith (closedHandler (W ⊕ O)) (k ch)
        (zeroExtend ψ (Wires.card O))).map Prod.fst := by
  rw [QMachine.run_eq_bind]
  apply congrArg (PMF.bind _)
  funext ch
  erw [readChallenge_runFrom]
  exact emptyWorkspace ψ _
end ReadOnce

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Read the vector challenge once and perform the four-round experiment locally
with that challenge, including the caller's device operations. -/
def keyProgram {W : Type} (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool) : ProbOracleComp (KeyPorts P W) Bool := do
  let ch ← liftC Sender.KeyQ.challenge
  let st ← ProbOracleComp.sample (challengeSampler encS keyS ch)
  ProbOracleComp.simulate deviceOnly (Prod.fst <$> ((protocol P encS keyS κ {0}).host W).runFrom Y st)

private theorem keyRunFrom {W : Type} (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (law : ProbComp (Lattice.Challenge P)) (ch : Lattice.Challenge P)
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool) :
    Prod.fst <$> (((Sender.keyWorld P law κ).host W).runFrom (keyProgram encS keyS κ Y) ch) =
      (do let st ← ProbOracleComp.sample (challengeSampler encS keyS ch)
          Prod.fst <$> ((protocol P encS keyS κ {0}).host W).runFrom Y st) := by
  unfold keyProgram
  erw [Machine.runFrom_bind,keyRead,pure_bind,Machine.runFrom_bind,Machine.runFrom_sample,bind_map_left,map_bind]
  congr 1
  funext st
  erw [deviceRun,Functor.map_map,Functor.map_map]

/-- CSLib's vector key world run on the single-challenge program has exactly the
acceptance probability used by the corrupt-sender inequality. -/
theorem nativeKeyTrial {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (ψ : DeviceState (Wires.card W) Ref Unit) (law : ProbComp (Lattice.Challenge P)) :
    ((((Sender.keyWorld P law κ).run (keyProgram encS keyS κ Y) ψ) true).toReal) =
      keyTrial encS keyS κ Y ψ law := by
  unfold keyTrial
  rw [QMachine.run_eq_bind]
  apply congrArg (fun μ : PMF Bool => (μ true).toReal)
  apply congrArg (fun k : Lattice.Challenge P → PMF Bool => law.eval.bind k)
  funext ch
  erw [keyRunFrom encS keyS κ law ch Y,ProbOracleComp.runWith_sample_bind,PMF.map_bind,QMachine.run_eq_bind (challengeMachine encS keyS κ ch)]
  rfl

/-- All calls after the first challenge read act on the reduction's own device. -/
theorem keyProgram_oneRead {W : Type} (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool) :
    OracleComp.IsCostBounded (portCost (fun _ : Sender.KeyQ => 1)) (keyProgram encS keyS κ Y) 1 := by
  have eqCost : portCost (LE := fun _ : Sender.KeyQ => Empty) (WZ := W) (fun _ => 1) =
      Sum.elim (fun _ => 0) trialCharge := by funext x; rcases x with _ | _ | _ <;> rfl
  rw [eqCost]
  unfold keyProgram
  refine (OracleComp.IsCostBounded.query _).bind (m := 0) fun ch => ?_
  exact (ProbOracleComp.isCostBounded_sample trialCharge (challengeSampler encS keyS ch)).bind
    (m := 0) fun _ => freeDevice _

end QromOT.BatchOT.FS
