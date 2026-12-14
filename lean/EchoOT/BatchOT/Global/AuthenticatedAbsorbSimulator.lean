module

public import EchoOT.BatchOT.Global.AuthenticatedAbsorbScope
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-! # Attaching an authenticated simulator to its adversary -/

@[expose] public noncomputable section
namespace EchoOT.BatchOT.Global.AuthenticatedAbsorb

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort

section Lift

variable {I Q N BQ NReply BReply In Out E ER V OA OS : Type} {n : ℕ}
  {P : Set (Caller I)} {LG G : Q → Type}
  {LP : Fin n × In → Type} {LN : N → Type} {LB : BQ → Type} {LE : E → Type}

private abbrev raw (V : Type) (LN : N → Type) (NReply : Type) (P : Set (Caller I))
    (LG G : Q → Type) :=
  QPorts V (Sum.elim LN (Inside P LG)) (netSpec N NReply ⊕ₒ Inside P G)

private abbrev lifted (V : Type) (LP : Fin n × In → Type) (LN : N → Type) (Out NReply : Type)
    (LG G : Q → Type) :=
  QPorts V (Sum.elim (Sum.elim LP LN) (Stamped I LG))
    (protocolSpec n In Out N NReply ⊕ₒ Stamped I G)

/-- Install the global origin and lift the local network call past the party interface. -/
private def liftStamp : (q : QOp V ⊕ (Σ j, Sum.elim LN (Inside P LG) j ↪ V)) →
    ProbOracleComp (lifted (I := I) V LP LN Out NReply LG G) (raw V LN NReply P LG G q)
  | .inl op => ProbOracleComp.query (spec := lifted (I := I) V LP LN Out NReply LG G) (.inl op)
  | .inr ⟨.inl j, e⟩ =>
    ProbOracleComp.query (spec := lifted (I := I) V LP LN Out NReply LG G) (.inr ⟨.inl (.inr j), e⟩)
  | .inr ⟨.inr r, e⟩ =>
    ProbOracleComp.query (spec := lifted (I := I) V LP LN Out NReply LG G) (.inr ⟨.inr (install P r), e⟩)

private abbrev stampMachine (S : QMachine OS (Sum.elim LB (Inside P LG))
    (netSpec BQ BReply ⊕ₒ Inside P G) LN (netSpec N NReply)) :
    QMachine OS (Sum.elim LB (Stamped I LG)) (netSpec BQ BReply ⊕ₒ Stamped I G)
      LN (netSpec N NReply) where
  State := S.State
  init := S.init
  handle q s := ProbOracleComp.simulate (Quantum.GlobalPort.stamp P) ((S.handle q).run s)

/-- Export a simulator's setup port as well as its control port. Setup calls bypass its handler. -/
def passSetup (S : QMachine OS (Sum.elim LB (Inside P LG))
    (netSpec BQ BReply ⊕ₒ Inside P G) LN (netSpec N NReply)) :
    QMachine OS (Sum.elim LB (Inside P LG)) (netSpec BQ BReply ⊕ₒ Inside P G)
      (Sum.elim LN (Inside P LG)) (netSpec N NReply ⊕ₒ Inside P G) where
  State := S.State
  init := S.init
  handle
    | .inl q => S.handle q
    | .inr g => StateT.lift (ProbOracleComp.query (spec := QPorts (OS ⊕ Inside P LG g)
        (Sum.elim LB (Inside P LG)) (netSpec BQ BReply ⊕ₒ Inside P G))
        (.inr ⟨.inr g, Function.Embedding.inr⟩))

private theorem passSetup_handle (S : QMachine OS (Sum.elim LB (Inside P LG))
    (netSpec BQ BReply ⊕ₒ Inside P G) LN (netSpec N NReply)) (g : P × Q) (s : S.State) :
    ((passSetup S).handle (.inr g)).run s = (fun a => (a, s)) <$>
      ProbOracleComp.query (spec := raw (OS ⊕ Inside P LG g) LB BReply P LG G)
        (.inr ⟨.inr g, Function.Embedding.inr⟩) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

private theorem liftStamp_handle
    (S : QMachine OS (Sum.elim LB (Inside P LG)) (netSpec BQ BReply ⊕ₒ Inside P G) LN (netSpec N NReply))
    (q : N) (s : S.State) :
    (((stampMachine S).gLiftAdversary (LP := LP) (Out := Out)).handle (.inl (.inr q))).run s =
      ProbOracleComp.simulate liftStamp ((S.handle q).run s) := by
  erw [QMachine.gLiftAdversary_handle_adv]
  change ProbOracleComp.simulate _ (ProbOracleComp.simulate _ ((S.handle q).run s)) = _
  rw [ProbOracleComp.simulate_simulate]
  apply congrArg (fun f => ProbOracleComp.simulate f ((S.handle q).run s))
  funext r
  rcases r with op | ⟨j | g, e⟩ <;> exact ProbOracleComp.simulate_query _ _

private theorem liftStamp_wireMap {V' α : Type} (e : V ↪ V')
    (prog : ProbOracleComp (raw V LN NReply P LG G) α) :
    ProbOracleComp.simulate (wireMap e) (ProbOracleComp.simulate (liftStamp (LP := LP) (Out := Out)) prog) =
      ProbOracleComp.simulate liftStamp (ProbOracleComp.simulate (wireMap e) prog) := by
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  apply congrArg (fun f => ProbOracleComp.simulate f prog)
  funext r
  rcases r with op | ⟨j | g, e'⟩ <;>
    exact (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm

private theorem below_liftStamp (S : QMachine OS (Sum.elim LB (Inside P LG))
    (netSpec BQ BReply ⊕ₒ Inside P G) LN (netSpec N NReply)) {L α : Type}
    (f : (OA ⊕ OS) ⊕ L ↪ V) (prog : ProbOracleComp (raw (OA ⊕ L) LN NReply P LG G) α) (s : S.State) :
    (((stampMachine S).gLiftAdversary (LP := LP) (Out := Out)).below OA f).runFrom
      (ProbOracleComp.simulate liftStamp prog) s =
      ProbOracleComp.simulate liftStamp (((passSetup S).below OA f).runFrom prog s) := by
  let S' := (stampMachine S).gLiftAdversary (LP := LP) (Out := Out)
  have map_id {β σ : Type} {F : Type → Type} [Functor F] [LawfulFunctor F] (x : F (β × σ)) :
      Prod.map id id <$> x = x := by simp
  refine (Machine.runFrom_simulate_left (S'.below OA f) ((passSetup S).below OA f) id
    liftStamp liftStamp (fun q st => ?_) prog s).trans (map_id _)
  rcases q with op | ⟨j | g, e⟩
  · erw [map_id, Machine.runFrom_query, QMachine.below_handle_inl, QMachine.below_handle_inl,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    rfl
  · erw [map_id, Machine.runFrom_query, QMachine.below_handle_inr, QMachine.below_handle_inr,
      liftStamp_handle]
    exact liftStamp_wireMap _ _
  · erw [map_id, Machine.runFrom_query, QMachine.below_handle_inr, QMachine.below_handle_inr,
      QMachine.gLiftAdversary_handle_setup, passSetup_handle, ProbOracleComp.simulate_map]

private theorem fusion
    (A : QMachine OA (Sum.elim LN (Inside P LG)) (netSpec N NReply ⊕ₒ Inside P G) LE (netSpec E ER))
    (S : QMachine OS (Sum.elim LB (Inside P LG)) (netSpec BQ BReply ⊕ₒ Inside P G) LN (netSpec N NReply)) :
    (stampMachine (A.comp (passSetup S))).gLiftAdversary (LP := LP) (Out := Out) =
      ((stampMachine A).gLiftAdversary (LP := LP) (Out := Out)).comp
        ((stampMachine S).gLiftAdversary (LP := LP) (Out := Out)) := by
  have step : ∀ q (s : A.State × S.State),
      (((stampMachine (A.comp (passSetup S))).gLiftAdversary (LP := LP) (Out := Out)).handle q).run s =
      ((((stampMachine A).gLiftAdversary (LP := LP) (Out := Out)).comp
        ((stampMachine S).gLiftAdversary (LP := LP) (Out := Out))).handle q).run s := by
    rintro ((p | a) | g) s
    · erw [QMachine.gLiftAdversary_handle_party]
    · erw [liftStamp_handle, QMachine.comp_handle_run_below, QMachine.comp_handle_run_below,
        liftStamp_handle, ProbOracleComp.simulate_map, below_liftStamp]
      rfl
    · erw [QMachine.gLiftAdversary_handle_setup]
  exact congrArg (QMachine.mk (A.State × S.State) (A.comp (passSetup S)).init)
    (funext fun q => funext (step q))

end Lift

section Attach

variable {I Q : Type} {B : Q → Type} {n : ℕ} {D : Set I} {owner : I → Option (Fin n)}
  {In Out NQ NR AQ AR IQ IR : Type} {LG : ℕ → Q → Type} {O : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type} {LI : ℕ → IQ → Type}

variable (A : Quantum.GlobalPort.ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)
  (S : Quantum.GlobalPort.ScopedAdv n D owner In Out IQ IR (RoutedNetQ n In NQ)
    (RoutedNetR Out NR) LG B LP LI (fun κ => Sum.elim (LP κ) (LN κ)))

/-- Attach the adversary to the simulator's outer control port. The adversary's authenticated
setup calls go directly to the setup, alongside requests made by the simulator. -/
def compSim : Quantum.GlobalPort.ScopedAdv n D owner In Out IQ IR AQ AR LG B LP LI LA where
  Reg κ := A.Reg κ ⊕ S.Reg κ
  machine κ C := (A.machine κ C).comp (passSetup (S.machine κ C))

/-- Running the attached simulator natively gives the core simulator's native experiment against
the same scoped joint caller used by the real execution. -/
theorem exec_compSim [∀ κ, Wires (O κ)]
    (G : QGlobalSetup (fun κ => Stamped I (LG κ)) (Stamped I B))
    (φ : QGlobalProtocol n In Out IQ IR (fun κ => Inside D (LG κ)) (Inside D B) O LP LI)
    (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR (fun κ => Inside (outside D owner C) (LG κ))
      (Inside (outside D owner C) B) LP LA) (κ : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec G φ (compSim A S) C Z κ z =
      Quantum.GlobalPort.exec G φ S C (scopedJoint A C Z) κ z := by
  unfold Quantum.GlobalPort.exec qgExec qgExecMachine
  let Y := Quantum.GlobalPort.bindEnv (LG := LG) (B := B) (outside D owner C) Z
  let J := (front φ C κ).comp (G κ)
  change (((outer (compSim A S) C κ).comp (front φ C κ)).comp (G κ)).run (Y κ z) (Y.init κ z) = _
  have hf : outer (compSim A S) C κ = (outer A C κ).comp (outer S C κ) :=
    fusion (A.machine κ C) (S.machine κ C)
  rw [hf]
  calc
    _ = (((outer A C κ).comp (outer S C κ)).comp J).run (Y κ z) (Y.init κ z) :=
      QMachine.run_comp_assoc _ _ _ _ _
    _ = ((outer A C κ).comp ((outer S C κ).comp J)).run (Y κ z) (Y.init κ z) :=
      QMachine.run_comp_assoc _ _ _ _ _
    _ = ((outer S C κ).comp J).run (joint A C Z κ z) ((joint A C Z).init κ z) :=
      QMachine.run_comp _ _ _ _
    _ = (((outer S C κ).comp (front φ C κ)).comp (G κ)).run
        (joint A C Z κ z) ((joint A C Z).init κ z) :=
      (QMachine.run_comp_assoc _ _ _ _ _).symm
    _ = _ := by
      rw [bindEnv_scopedJoint A C Z]
      rfl

end Attach

end EchoOT.BatchOT.Global.AuthenticatedAbsorb
