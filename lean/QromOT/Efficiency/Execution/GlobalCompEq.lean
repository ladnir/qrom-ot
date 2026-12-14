import QromOT.Global.Authenticated.AbsorbSimulator

/-! # Stamping commutes with simulator attachment -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace QromOT.BatchOT.Global.CertifiedGlobalCompEq

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort

section Pass

variable {G Q K R E ER O : Type} {LG GS : G → Type} {LK : K → Type} {LE : E → Type}

/-- An open simulator with its shared setup port also exported. -/
def pass (S : QMachine O (Sum.elim LK LG) (netSpec K R ⊕ₒ GS) LE (netSpec E ER)) :
    QMachine O (Sum.elim LK LG) (netSpec K R ⊕ₒ GS) (Sum.elim LE LG) (netSpec E ER ⊕ₒ GS) where
  State := S.State
  init := S.init
  handle
  | .inl q => S.handle q
  | .inr g => StateT.lift (ProbOracleComp.query
      (spec := QPorts (O ⊕ LG g) (Sum.elim LK LG) (netSpec K R ⊕ₒ GS))
      (.inr ⟨.inr g, Function.Embedding.inr⟩))

@[simp] theorem pass_inl (S : QMachine O (Sum.elim LK LG) (netSpec K R ⊕ₒ GS) LE (netSpec E ER))
    (q : E) : (pass S).handle (.inl q) = S.handle q := rfl

theorem pass_inr (S : QMachine O (Sum.elim LK LG) (netSpec K R ⊕ₒ GS) LE (netSpec E ER))
    (q : G) (s : S.State) : ((pass S).handle (.inr q)).run s =
      (fun a => (a,s)) <$> ProbOracleComp.query
      (spec := QPorts (O ⊕ LG q) (Sum.elim LK LG) (netSpec K R ⊕ₒ GS))
      (.inr ⟨.inr q, Function.Embedding.inr⟩) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

end Pass

section Stamp

variable {I Q N BQ NReply BReply E ER V OA OS : Type}
  {P : Set (Caller I)} {LG G : Q → Type}
  {LN : N → Type} {LB : BQ → Type} {LE : E → Type}

private abbrev stampMachine (S : QMachine OS (Sum.elim LB (Inside P LG))
    (netSpec BQ BReply ⊕ₒ Inside P G) LN (netSpec N NReply)) :
    QMachine OS (Sum.elim LB (Stamped I LG)) (netSpec BQ BReply ⊕ₒ Stamped I G)
      LN (netSpec N NReply) where
  State := S.State
  init := S.init
  handle q s := ProbOracleComp.simulate (Quantum.GlobalPort.stamp P) ((S.handle q).run s)

private theorem stamp_wireMap {V' α : Type} (e : V ↪ V')
    (prog : ProbOracleComp (QPorts V (Sum.elim LB (Inside P LG)) (netSpec BQ BReply ⊕ₒ Inside P G)) α) :
    ProbOracleComp.simulate (wireMap e) (ProbOracleComp.simulate (Quantum.GlobalPort.stamp P) prog) =
      ProbOracleComp.simulate (Quantum.GlobalPort.stamp P) (ProbOracleComp.simulate (wireMap e) prog) := by
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  apply congrArg (fun f => ProbOracleComp.simulate f prog)
  funext r
  rcases r with op | ⟨j | g, e'⟩ <;>
    exact (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm

private theorem below_stamp (S : QMachine OS (Sum.elim LB (Inside P LG))
    (netSpec BQ BReply ⊕ₒ Inside P G) LN (netSpec N NReply)) {L α : Type}
    (f : (OA ⊕ OS) ⊕ L ↪ V)
    (prog : ProbOracleComp (QPorts (OA ⊕ L) (Sum.elim LN (Inside P LG)) (netSpec N NReply ⊕ₒ Inside P G)) α)
    (s : S.State) :
    ((pass (stampMachine S)).below OA f).runFrom
      (ProbOracleComp.simulate (Quantum.GlobalPort.stamp P) prog) s =
    ProbOracleComp.simulate (Quantum.GlobalPort.stamp P) (((pass S).below OA f).runFrom prog s) := by
  have map_id {β σ : Type} {F : Type → Type} [Functor F] [LawfulFunctor F] (x : F (β × σ)) :
      Prod.map id id <$> x = x := by simp
  refine (Machine.runFrom_simulate_left ((pass (stampMachine S)).below OA f) ((pass S).below OA f) id
    (Quantum.GlobalPort.stamp P) (Quantum.GlobalPort.stamp P) (fun q st => ?_) prog s).trans (map_id _)
  rcases q with op | ⟨j | g,e⟩
  · erw [map_id, Machine.runFrom_query, QMachine.below_handle_inl, QMachine.below_handle_inl,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    rfl
  · erw [map_id, Machine.runFrom_query, QMachine.below_handle_inr, QMachine.below_handle_inr]
    exact stamp_wireMap _ _
  · erw [map_id, Machine.runFrom_query, QMachine.below_handle_inr, QMachine.below_handle_inr,
      pass_inr, pass_inr, ProbOracleComp.simulate_map]

private theorem fusion
    (A : QMachine OA (Sum.elim LN (Inside P LG)) (netSpec N NReply ⊕ₒ Inside P G) LE (netSpec E ER))
    (S : QMachine OS (Sum.elim LB (Inside P LG)) (netSpec BQ BReply ⊕ₒ Inside P G) LN (netSpec N NReply)) :
    stampMachine (A.comp (pass S)) = (stampMachine A).comp (pass (stampMachine S)) := by
  have step : ∀ q (s : A.State × S.State),
      ((stampMachine (A.comp (pass S))).handle q).run s =
      (((stampMachine A).comp (pass (stampMachine S))).handle q).run s := by
    intro q s
    change ProbOracleComp.simulate (Quantum.GlobalPort.stamp P) (((A.comp (pass S)).handle q).run s) = _
    erw [QMachine.comp_handle_run_below, QMachine.comp_handle_run_below,
      ProbOracleComp.simulate_map, below_stamp]
    rfl
  exact congrArg (QMachine.mk (A.State × S.State) (A.comp (pass S)).init)
    (funext fun q => funext (step q))

end Stamp

variable {I Q : Type} {B : Q → Type} {n : ℕ} {D : Set I} {owner : I → Option (Fin n)}
  {In Out NQ NR AQ AR IQ IR : Type} {LG : ℕ → Q → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type} {LI : ℕ → IQ → Type}
  (A : Quantum.GlobalPort.ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA)
  (S : Quantum.GlobalPort.ScopedAdv n D owner In Out IQ IR (RoutedNetQ n In NQ)
    (RoutedNetR Out NR) LG B LP LI (fun k => Sum.elim (LP k) (LN k)))

/-- Exact machine equality, including initial state and every scoped setup
request. Setup forwarding keeps the stamp installed by the caller. -/
theorem routeAccess_compSim (k : ℕ) (C : Finset (Fin n)) :
    (Quantum.GlobalPort.routeAccess (AuthenticatedAbsorb.compSim A S)) k C =
      ((Quantum.GlobalPort.routeAccess A) k C).comp (pass ((Quantum.GlobalPort.routeAccess S) k C)) :=
  by
    unfold Quantum.GlobalPort.routeAccess AuthenticatedAbsorb.compSim
    have hp : AuthenticatedAbsorb.passSetup (S.machine k C) = pass (S.machine k C) := by
      apply congrArg (QMachine.mk (S.machine k C).State (S.machine k C).init)
      funext q st
      cases q <;> rfl
    change stampMachine ((A.machine k C).comp (AuthenticatedAbsorb.passSetup (S.machine k C))) =
      (stampMachine (A.machine k C)).comp (pass (stampMachine (S.machine k C)))
    rw [hp]
    exact fusion (A.machine k C) (S.machine k C)

end QromOT.BatchOT.Global.CertifiedGlobalCompEq
