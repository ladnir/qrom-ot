module

public import QromOT.Security.OracleSimulation.KeyView
public import QromOT.Security.OracleSimulation.PassiveTables
public import QromOT.Security.OracleSimulation.Writes

/-!
# Finite overwrites on the protocol's two independent oracle backends

A read at a locally written address returns its replacement. A coherent query lends the same
wires to a routed backend and applies one local XOR for the written addresses. The two gates
implement the overwritten table by `write_gate`. The reduction can therefore read its eager
setup fields from two unchanged backends and a challenge-dependent partial write.
-/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOTq.Passive
  QromOT.BatchOTq.Receiver.Rows Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

variable {P : Params}

/-- An activation counts at most one routed query and one local device operation. -/
noncomputable def patchProtocol (wm : (x : P.Addr) → Option (P.Val x))
    (wb : P.Packet → Option (BitVec P.wb)) :
    QMachine Empty (RoutedLend P) (RoutedReply P) (RO.lend P) (RO.reply P) where
  State := Unit
  init := pure ()
  handle
    | .mainRead a => match wm a with
      | some v => pure v
      | none => StateT.lift (ProbOracleComp.query (spec := QPorts _ (RoutedLend P) (RoutedReply P))
          (.inr ⟨.inl (.read a), Function.Embedding.inr⟩))
    | .bindRead p => match wb p with
      | some v => pure v
      | none => StateT.lift (ProbOracleComp.query (spec := QPorts _ (RoutedLend P) (RoutedReply P))
          (.inr ⟨.inr (.read p), Function.Embedding.inr⟩))
    | .mainQuery => StateT.lift do
      let _ ← ProbOracleComp.query (spec := QPorts _ (RoutedLend P) (RoutedReply P))
        (.inr ⟨.inl (.query (fun x => (wm x).isSome)), Function.Embedding.inr⟩)
      ProbOracleComp.query (spec := QPorts _ (RoutedLend P) (RoutedReply P))
        (.inl ⟨_, Function.Embedding.inr, .unitary (xorGate (writeAnswer (mainEnc P)
          (decode P.Addr) wm))⟩)
    | .bindQuery => StateT.lift do
      let _ ← ProbOracleComp.query (spec := QPorts _ (RoutedLend P) (RoutedReply P))
        (.inr ⟨.inr (.query (fun p => (wb p).isSome)), Function.Embedding.inr⟩)
      ProbOracleComp.query (spec := QPorts _ (RoutedLend P) (RoutedReply P))
        (.inl ⟨_, Function.Embedding.inr, .unitary (xorGate (writeAnswer (bindEnc P)
          (decode P.Packet) wb))⟩)

private theorem two_queries {ι α : Type} {E : ι → Type} (q r : ι) (g : E r → α) :
    OracleComp.IsQueryBounded (((ProbOracleComp.query (spec := E) q >>= fun _ =>
      ProbOracleComp.query r) >>= fun x => pure (g x))) 2 := by
  have hq : OracleComp.IsQueryBounded (ProbOracleComp.query (spec := E) q) 1 :=
    OracleComp.IsCostBounded.query _
  have hr : OracleComp.IsQueryBounded (ProbOracleComp.query (spec := E) r) 1 :=
    OracleComp.IsCostBounded.query _
  exact (hq.bind fun _ => hr).bind (m := 0) fun _ => .pure _ 0

theorem patchProtocol_isBounded (wm : (x : P.Addr) → Option (P.Val x))
    (wb : P.Packet → Option (BitVec P.wb)) : (patchProtocol wm wb).IsBounded 2 := by
  refine ⟨.pure _ _, ?_⟩
  intro q s
  cases q with
  | mainRead a =>
    simp only [patchProtocol]
    cases wm a with
    | some => exact .pure _ _
    | none => exact ((OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0).mono (by decide)
  | bindRead p =>
    simp only [patchProtocol]
    cases wb p with
    | some => exact .pure _ _
    | none => exact ((OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0).mono (by decide)
  | mainQuery | bindQuery =>
    exact two_queries _ _ _

variable [Nonempty P.Table]

noncomputable abbrev patchedTables (wm : (x : P.Addr) → Option (P.Val x))
    (wb : P.Packet → Option (BitVec P.wb)) :=
  (patchProtocol wm wb).comp (Parallel.pair (tableMain P) (tableBind P))

/-- The independent tables retain their original states even when the protocol sees new values. -/
theorem patchedTables_answers (wm : (x : P.Addr) → Option (P.Val x))
    (wb : P.Packet → Option (BitVec P.wb)) (O : Type) {L V : Type}
    (e : (O ⊕ (Empty ⊕ Empty ⊕ Empty)) ⊕ L ↪ V) (T : P.Table) (Hb : P.BindTable) :
    AnswersReads ((patchedTables wm wb).below O e)
      (fun a => (wm a).getD (T a)) (fun p => (wb p).getD (Hb p)) ((), T, Hb) := by
  constructor
  · intro a i
    erw [QMachine.below_handle_inr, QMachine.comp_handle_run_below]
    cases h : wm a <;> simp only [patchProtocol, h] <;> rfl
  · intro p i
    erw [QMachine.below_handle_inr, QMachine.comp_handle_run_below]
    cases h : wb p <;> simp only [patchProtocol, h] <;> rfl

/-- A caller can replace both table backends by compressed oracles under the write adapter. -/
theorem patchedCompressed_run (wm : (x : P.Addr) → Option (P.Val x))
    (wb : P.Packet → Option (BitVec P.wb)) :
    RunEq ((patchProtocol wm wb).comp (Parallel.pair (compressedMain P) (compressedBind P)))
      (patchedTables wm wb) :=
  RunEq.comp (Parallel.congr (main_runEq P) (bind_runEq P)) _

/-- The passive reduction programs its challenge key on its selected branch and its private
random key on the other. Both writes are evaluated directly from the protocol data. -/
def passiveWrite (n : FirstNonce P) (b : P.Row → ZMod 2) (K : P.Row → ZMod 2 → P.Key)
    (ch : Lattice.Challenge P) (a : P.Addr) : Option (P.Val a) :=
  (firstWrite (firstFlight n) (firstPads n) (Key.selKeys b (fun i => (ch i).2) K) a).or
    (setupWrite (fun i => (ch i).1) a)

omit [Nonempty P.Table] in
theorem passiveBuild_table (H : RowHiding P) (d : Draws P H) (ch : Lattice.Challenge P) :
    (Key.buildD d ch).table (PCfg.h2 P) = fun x => (passiveWrite d.n d.b d.K ch x).getD (d.T₀ x) := by
  change programFirst (withSetup d.T₀ (fun i => (ch i).1)) (firstFlight d.n) (firstPads d.n)
    (Key.selKeys d.b (fun i => (ch i).2) d.K) = _
  rw [programFirst_eq_patch, withSetup_eq_patch]
  funext x
  dsimp only [passiveWrite]
  cases firstWrite (firstFlight d.n) (firstPads d.n) _ x <;> rfl

/-- Starting the actual pair of typed machines in its original, unmodified tables, the
challenge patch and the finite read schedule reconstruct the reduction's eager state. -/
theorem readKeyView_patchedTables (H : RowHiding P) (d : Draws P H) (ch : Lattice.Challenge P)
    (dflt : P.Table) (O : Type) {L V : Type} (e : (O ⊕ (Empty ⊕ Empty ⊕ Empty)) ⊕ L ↪ V) :
    (fun x : KeyView P × _ => (x.1.state ((Key.buildD d ch).table (PCfg.h2 P)) d.Hb, x.2))
      <$> ((patchedTables (passiveWrite d.n d.b d.K ch) (fun _ => none)).below O e).runFrom
        (readKeyView dflt H d.n d.b d.sc d.ρ d.ab d.tl) ((), d.T₀, d.Hb) =
    pure (Key.build H d ch, ((), d.T₀, d.Hb)) := by
  apply runFrom_readKeyView
  rw [passiveBuild_table]
  exact patchedTables_answers _ (fun _ => none) O e _ _

end QromOT.BatchOTq.Compact
