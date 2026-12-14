import EchoOT.BatchOT.Global.ReceiverConditional
import EchoOT.BatchOT.Global.ReceiverFSContext
import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-! # The receiver programming comparison under the complete FS schedule -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverScheduledProgramming

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq FourPort Programmable FixedTables ReceiverFSContext

variable {P : Params} {Sid : Type} {a b : ℕ} [DecidableEq Sid] [Nonempty P.Salt]

abbrev Environment (P : Params) (a b : ℕ) :=
  ReceiverHybridBridge.PublicEnvironment P (ClassicalQuery P) (Option (FS.Message P)) a b

/-- The original environment keeps its full scheduling interface. The context
records its sender state and passes the first eligible key message to the
underlying global experiment. -/
def compile (initial : ProbComp (FS.State P)) (Z : Environment P a b) :
    ReceiverProgramming.Environment P a b where
  Reg κ := Z.Reg κ ⊕ Empty
  init κ z := zeroExtend (Z.init κ z) (Wires.card Empty)
  prog κ z := ((context initial).host (Z.Reg κ)).link (Z κ z)

omit [Nonempty P.Salt] in
/-- Compiling the stored native schedule preserves the source public-query
budget. Classical requests and the internal key activation are free. -/
theorem compile_budget (initial : ProbComp (FS.State P)) (Z : Environment P a b)
    (κ : ℕ) (z : List Bool) {Q : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (ReceiverFSContext.publicCost (P := P))) (Z κ z) Q) :
    OracleComp.IsCostBounded (portCost (ReceiverShadow.publicCost (P := P) (K := P.Flight1)))
      ((compile initial Z) κ z) Q :=
  linked_public_cost initial (Z κ z) hQ

open ReceiverProgramming (Draw source release)

/-- Directly compose the full native scheduling context with the conditioned
public scheduler of the global oracle. -/
def scheduledGame (prog : Bool) (L : Layout P Sid a b) (sid : Sid) (base : Sid → Tables P)
    (c : SendCoins P) (initial : ProbComp (FS.State P)) (Z : Environment P a b) (κ : ℕ) (z : List Bool) :
    PMF Bool :=
  (ReceiverConditional.tapes base sid c).eval.bind fun d =>
    ((ProbComp.uniform P.Salt).eval).bind fun n =>
      ((context initial).comp
        (ReceiverHybridReply.publicScheduler L (pure d.bank) sid (source prog sid d n)
          (release prog sid d n) id)).run (Z κ z) (Z.init κ z)

/-- The full native scheduling experiment has the same output law as the
corresponding stock global execution with the compiled environment. -/
theorem scheduledGame_eq (prog : Bool) (L : Layout P Sid a b) (sid : Sid) (base : Sid → Tables P)
    (c : SendCoins P) (initial : ProbComp (FS.State P)) (Z : Environment P a b) (κ : ℕ) (z : List Bool) :
    scheduledGame prog L sid base c initial Z κ z =
      ReceiverConditional.game prog L sid base c (compile initial Z) κ z := by
  unfold scheduledGame ReceiverConditional.game ReceiverHybridBridge.stockMixture
  apply congrArg (PMF.bind _)
  funext d
  apply congrArg (PMF.bind _)
  funext n
  rw [ReceiverFSContext.run_comp, ReceiverHybridReply.qgExec_public_scheduler]
  rfl

/-- The opening-to-programming comparison under arbitrary native FS scheduling.
The bound charges only the original environment's wide public calls. -/
theorem read_program_distance (L : Layout P Sid a b) (sid : Sid) (base : Sid → Tables P)
    (c : SendCoins P) (initial : ProbComp (FS.State P)) (Z : Environment P a b) (κ : ℕ) (z : List Bool)
    {Q : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (ReceiverFSContext.publicCost (P := P))) (Z κ z) Q)
    (E : Set Bool) :
    |((scheduledGame false L sid base c initial Z κ z).toOuterMeasure E).toReal -
     ((scheduledGame true L sid base c initial Z κ z).toOuterMeasure E).toReal| ≤
      4 * Q / √(Fintype.card P.Salt) := by
  rw [scheduledGame_eq,scheduledGame_eq]
  exact ReceiverConditional.read_program_distance L sid base c (compile initial Z) κ z
    (compile_budget initial Z κ z hQ) E

/-- Average the conditional full-schedule comparison over any common outer
draw. The schedule may depend on the outer draw, while the target binding
table and salt remain drawn inside each conditioned experiment. -/
theorem read_program_distance_average {Ξ : Type} (μ : PMF Ξ)
    (L : Layout P Sid a b) (sid : Sid) (base : Ξ → Sid → Tables P) (c : Ξ → SendCoins P)
    (initial : Ξ → ProbComp (FS.State P)) (Z : Ξ → Environment P a b) (κ : ℕ) (z : List Bool)
    {Q : ℕ}
    (hQ : ∀ x ∈ μ.support, OracleComp.IsCostBounded (portCost (ReceiverFSContext.publicCost (P := P)))
      (Z x κ z) Q) (E : Set Bool) :
    |(((μ.bind fun x => scheduledGame false L sid (base x) (c x) (initial x) (Z x) κ z).toOuterMeasure E)).toReal -
     (((μ.bind fun x => scheduledGame true L sid (base x) (c x) (initial x) (Z x) κ z).toOuterMeasure E)).toReal| ≤
      4 * Q / √(Fintype.card P.Salt) := by
  let ε : ℝ := 4 * Q / √(Fintype.card P.Salt)
  have he : 0 ≤ ε := by dsimp [ε]; positivity
  apply Cslib.Probability.CloseTo.abs_toReal_sub_le he _ E
  apply Cslib.Probability.CloseTo.bind_right μ
  intro x hx E'
  let p := scheduledGame false L sid (base x) (c x) (initial x) (Z x) κ z
  let q := scheduledGame true L sid (base x) (c x) (initial x) (Z x) κ z
  change p.toOuterMeasure E' ≤ q.toOuterMeasure E' + ENNReal.ofReal ε
  apply (ENNReal.toReal_le_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top p _)
    (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top q _, ENNReal.ofReal_ne_top⟩)).mp
  rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top q _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal he]
  have h := read_program_distance L sid (base x) (c x) (initial x) (Z x) κ z (hQ x hx) E'
  change |(p.toOuterMeasure E').toReal - (q.toOuterMeasure E').toReal| ≤ ε at h
  have hx := (le_abs_self ((p.toOuterMeasure E').toReal - (q.toOuterMeasure E').toReal)).trans h
  linarith

end EchoOT.BatchOT.Global.ReceiverScheduledProgramming
