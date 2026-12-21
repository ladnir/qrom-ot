import QromOT.Efficiency.Simulator.Link.Budget

/-! # Initialization and total instruction counts of the authenticated simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedSimInitialization

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact AuthenticatedReceiver AuthenticatedAbsorb CertifiedSimBudget
open OracleComp (IsCostBounded IsQueryBounded)

variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]

def initBudget (P : Params) (e seed : ℕ) (C : Finset (Fin 2)) : ℕ :=
  if C = ∅ then Fintype.card P.Row * e + 11
  else if C = {0} then Fintype.card (P.Row × ZMod 2) * seed + 1
  else if C = {1} then max (Fintype.card P.Row * e + 7) (CertifiedSimReceiver.coreBudget P)
  else 0

/-- Count each private sample as one instruction, preserving the separate
initialization allowances of the two caller-supplied samplers. -/
theorem controller_init_bound (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P)
    (k : ℕ) (C : Finset (Fin 2)) {e seed : ℕ}
    (he : IsQueryBounded encS e) (hk : IsQueryBounded keyS seed) :
    IsQueryBounded ((controller sid encS keyS cfg H).machine k C).init (initBudget P e seed C) := by
  by_cases h₀ : C = ∅
  · rw [show (controller sid encS keyS cfg H).machine k C =
        (AuthenticatedHonest.simulator sid encS H).machine k C by simp [controller,h₀]]
    simp only [initBudget, h₀, ite_true]
    apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
    let u := uniform_isQueryBounded
    exact ((u _).bind fun _ => (u _).bind fun _ => (u _).bind fun _ =>
      (sendCoinsS_isQueryBounded he).bind fun _ => (u _).bind fun _ => (u _).bind
        (m := 0) fun _ => IsCostBounded.pure _ 0).mono (by omega)
  by_cases hs : C = {0}
  · rw [show (controller sid encS keyS cfg H).machine k C =
        (AuthSender.core sid keyS cfg).machine k C by simp [controller,hs]]
    subst C
    simp only [initBudget, h₀, ite_false, ite_true]
    exact ((uniform_isQueryBounded _).bind fun _ =>
      (samplePi_isQueryBounded hk).bind (m := 0) fun _ => IsCostBounded.pure _ 0).mono (by omega)
  by_cases hr : C = {1}
  · rw [show (controller sid encS keyS cfg H).machine k C =
        (AuthenticatedReceiver.core sid encS).machine k C by simp [controller,hr]]
    simp only [initBudget, hr, ite_true]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ReceiverCore.controller_isBounded he).1
  · rw [show (controller sid encS keyS cfg H).machine k C =
        (AuthenticatedBoth.relay sid).machine k C by simp [controller,h₀,hs,hr]]
    simp only [initBudget, h₀, hs, hr, ite_false]
    exact .pure _ _

/-- Bound the number of simulator instructions, counting samples and device
operations as well as calls. Each instruction can still have nonconstant
encoded size or compilation cost. -/
theorem controller_isBounded (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P)
    (k : ℕ) (C : Finset (Fin 2)) {e seed : ℕ}
    (he : IsQueryBounded encS e) (hk : IsQueryBounded keyS seed) :
    ((controller sid encS keyS cfg H).machine k C).IsBounded
      (max (initBudget P e seed C) (branchCalls P C)) := by
  refine ⟨(controller_init_bound sid encS keyS cfg H k C he hk).mono (Nat.le_max_left _ _), ?_⟩
  intro q st
  refine (controller_allCalls sid encS keyS cfg H k C q st).mono ?_
  rcases q with _ | _
  · exact Nat.zero_le _
  · exact Nat.le_max_right _ _

/-- Instruction-count closure for the actual attached simulator. Import
counts and write words have their separate sharper bounds. -/
theorem simulator_isBounded (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P)
    (A : RealAdv P sid AQ AR LA) (k : ℕ) (C : Finset (Fin 2)) {e seed hA : ℕ}
    (he : IsQueryBounded encS e) (hk : IsQueryBounded keyS seed) (ha : (A.machine k C).IsBounded hA) :
    let b := max (max (initBudget P e seed C) (branchCalls P C)) 1
    ((AuthenticatedOT.simulator sid encS keyS cfg H A).machine k C).IsBounded (hA * (b + 1) + b) := by
  let t := max (initBudget P e seed C) (branchCalls P C)
  let S := (controller sid encS keyS cfg H).machine k C
  have hs : S.IsBounded t := controller_isBounded sid encS keyS cfg H k C he hk
  have hpass : (QMachine.passRight S).IsBounded (max t 1) := by
    refine ⟨hs.1.mono (Nat.le_max_left _ _), ?_⟩
    rintro (q | r) s
    · exact (hs.2 q s).mono (Nat.le_max_left _ _)
    · unfold QMachine.passRight
      rw [StateT.run_lift, bind_pure_comp]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr ((IsCostBounded.query _).mono (Nat.le_max_right _ _))
  rw [simulator_eq]
  exact ha.comp hpass
end QromOT.BatchOT.Global.CertifiedSimInitialization
