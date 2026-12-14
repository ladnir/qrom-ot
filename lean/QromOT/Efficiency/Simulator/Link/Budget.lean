import QromOT.Efficiency.Simulator.Link.Composition
import QromOT.Efficiency.Simulator.Link.Sender
import QromOT.Efficiency.Simulator.Link.Honest
import QromOT.Global.Authenticated.Simulator

/-! # Per-activation budgets of the actual four-case authenticated simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedSimBudget

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact AuthenticatedLayout AuthenticatedAbsorb AuthenticatedReceiver
open AuthReceiverReplayCaller CertifiedSimComposition
open ReceiverRuntime (Schedule W)
open OracleComp (IsCostBounded IsQueryBounded)
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside)

variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}

inductive Charge
  | imports
  | evaluations
  | entries

def localPrice (c : Charge) : RoutedNetQ 2 (BatchInput P) (AuthenticatedForward.Back P) → ℕ
  | q => match c with
    | .imports => 1
    | .evaluations => 0
    | .entries => match q with
      | .inr (.inr w) => w.length
      | _ => 0

def globalPrice {X : Type} (c : Charge) :
    X × Quantum.ProgrammableRO.Request (Value (P := P)) → ℕ
  | (_,q) => match c with
    | .imports => 1
    | .evaluations => evalCost q
    | .entries => writeCost q

def branchCalls (P : Params) (C : Finset (Fin 2)) : ℕ :=
  if C = ∅ then CertifiedSimHonest.activationBudget P
  else if C = {0} then CertifiedSimSender.activationBudget P
  else if C = {1} then CertifiedSimReceiver.activationBudget P
  else 0

def branchEntries (P : Params) (C : Finset (Fin 2)) : ℕ :=
  if C = {0} then 4 * Fintype.card P.Row else if C = {1} then 1 else 0

def branchBudget (P : Params) (C : Finset (Fin 2)) : Charge → ℕ
  | .imports | .evaluations => branchCalls P C
  | .entries => branchEntries P C

private def permitted {C : Finset (Fin 2)} {s : Sid} :
    (QOp (W P Sid) ⊕ (Σ j, Sum.elim (AuthenticatedForward.NetworkL P)
      (Inside (AuthenticatedForward.Access s C) (AuthenticatedForward.LocalL P Sid)) j ↪ W P Sid)) → Prop
  | .inr ⟨.inr (_, .program _),_⟩ => False
  | _ => True

omit [DecidableEq Sid] in
private theorem sender_redirected_bound {α : Type} (sid : Sid) (C : Finset (Fin 2))
    (Y : SenderRuntime.Runtime P Sid α) {b : ℕ} (h : IsQueryBounded Y b) :
    IsQueryBounded (ProbOracleComp.simulate (AuthSender.redirect sid C) Y) b := by
  apply ProbOracleComp.isQueryBounded_simulate_withSamples _ h
  rintro (op | ⟨(q | b | req) | ⟨⟩,e⟩)
  · exact .query _
  · exact .query _
  · exact .query _
  · by_cases hC : C = {OTEndpoint.principal req.role}
    · simp only [AuthSender.redirect, hC, ite_true]
      exact .query _
    · simp only [AuthSender.redirect, hC, ite_false]
      exact .pure _ _
  · exact .query _

omit [DecidableEq Sid] in
private theorem receiver_redirected_bound {α : Type} (sid : Sid) (C : Finset (Fin 2))
    (Y : ReceiverRuntime.Runtime P Sid α) {b : ℕ} (h : IsQueryBounded Y b) :
    IsQueryBounded (ProbOracleComp.simulate (AuthenticatedForward.redirect sid C) Y) b := by
  apply ProbOracleComp.isQueryBounded_simulate_withSamples _ h
  rintro (op | ⟨(q | b | req) | ⟨⟩,e⟩)
  · exact .query _
  · exact .query _
  · exact .query _
  · unfold AuthenticatedForward.redirect
    split <;> first | exact .query _ | exact .pure _ _
  · exact .query _

omit [DecidableEq Sid] in
private theorem sender_redirected_permitted {α : Type} (sid : Sid) (C : Finset (Fin 2))
    (Y : SenderRuntime.Runtime P Sid α) :
    (ProbOracleComp.simulate (AuthSender.redirect sid C) Y).QueriesSatisfy
      (permitted (P := P) (s := sid) (C := C)) := by
  apply ProbOracleComp.queriesSatisfy_simulate _ Y
  rintro (op | ⟨(q | b | req) | ⟨⟩,e⟩)
  · exact .query trivial
  · exact .query trivial
  · exact .query trivial
  · by_cases hC : C = {OTEndpoint.principal req.role}
    · simp only [AuthSender.redirect, hC, ite_true]
      exact .query trivial
    · simp only [AuthSender.redirect, hC, ite_false]
      exact .pure _
  · exact .query trivial

omit [DecidableEq Sid] in
private theorem receiver_entries {α : Type} (sid : Sid) (Y : ReceiverRuntime.Runtime P Sid α)
    {b : ℕ} (h : IsCostBounded (ReceiverRuntimeCosts.cost .install) Y b) :
    IsCostBounded (portCost (price (localPrice (P := P) .entries) (globalPrice .entries)))
      (ProbOracleComp.simulate (AuthenticatedForward.redirect sid {1}) Y) b := by
  let c : QOp (W P Sid) ⊕ (Σ j, Sum.elim (AuthenticatedForward.NetworkL P)
      (Inside (AuthenticatedForward.Access sid {1}) (AuthenticatedForward.LocalL P Sid)) j ↪ W P Sid) → ℕ
    | .inl _ => 0
    | .inr ⟨j,_⟩ => price (localPrice .entries) (globalPrice .entries) j
  have hr := ProbOracleComp.isCostBounded_simulate (cost := ReceiverRuntimeCosts.callCost .install)
    (cost' := c) (handler := AuthenticatedForward.redirect sid {1}) (program := Y) ?_ h
  · exact hr.of_le (by rintro (_ | _ | ⟨_,_⟩) <;> exact le_rfl)
  · rintro (op | ⟨(q | b | req) | ⟨⟩,e⟩)
    · exact .query _
    · exact .query _
    · exact .query _
    · simp only [AuthenticatedForward.redirect, ite_true]
      exact .query _
    · exact .query _

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]

omit [DecidableEq Sid] in
private theorem honest_entries (sid : Sid) (encS : ProbComp P.EncCoins) (H : Receiver.Rows.RowHiding P)
    (k : ℕ) (C : Finset (Fin 2)) (q : Schedule P) (m : ((AuthenticatedHonest.simulator sid encS H).machine k C).State) :
    IsCostBounded (portCost (price (localPrice (P := P) .entries) (globalPrice .entries)))
      ((((AuthenticatedHonest.simulator sid encS H).machine k C).handle (.inr q)).run m) 0 := by
  apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
  let c : QOp (W P Sid) ⊕ (Σ j, Sum.elim (AuthenticatedForward.NetworkL P)
      (Inside (AuthenticatedForward.Access sid C) (AuthenticatedForward.LocalL P Sid)) j ↪ W P Sid) → ℕ
    | .inl _ => 0
    | .inr ⟨j,_⟩ => price (localPrice .entries) (globalPrice .entries) j
  have hr : IsCostBounded (Sum.elim (fun _ => 0) c)
    (ProbOracleComp.simulate (AuthenticatedHonest.physical sid C) (PassiveRuntime.step H q m)) 0 := by
    apply ProbOracleComp.isCostBounded_simulate (cost := fun _ => 0) (cost' := c)
    · rintro (⟨g,x⟩ | b)
      · unfold AuthenticatedHonest.physical ReceiverBasisRead.readWord
        apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
        refine IsCostBounded.bind (n := 0) (m := 0) ?_ ?_
        · exact .query _
        intro _
        refine IsCostBounded.bind (n := 0) (m := 0) ?_ ?_
        · exact .query _
        intro _
        refine IsCostBounded.bind (n := 0) (m := 0) ?_ ?_
        · exact .query _
        intro _
        refine IsCostBounded.bind (n := 0) (m := 0) ?_ ?_
        · exact .query _
        · exact fun _ => .pure _ 0
      · simp only [AuthenticatedHonest.physical]
        refine IsCostBounded.bind (n := 0) (m := 0) ?_ ?_
        · exact .query _
        · exact fun _ => .pure _ 0
    · exact IsCostBounded.of_forall_cost_eq_zero (fun q => by cases q <;> rfl) _
  exact hr.of_le (by rintro (_ | _ | ⟨_,_⟩) <;> exact le_rfl)

omit [DecidableEq Sid] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Offset]
  [Nonempty P.Salt] [Nonempty P.OutSalt] in
private theorem sender_entries (sid : Sid) (cfg : CorruptSender.SimConfig P)
    (m : SenderRuntime.Memory P) (q : Schedule P) :
    IsCostBounded (portCost (price (localPrice (P := P) .entries) (globalPrice .entries)))
      (ProbOracleComp.simulate (AuthSender.redirect sid {0}) (SenderRuntime.step sid cfg q m))
      (4 * Fintype.card P.Row) := by
  have hr := (AuthSender.redirected_cost sid cfg m q).mul_of_le_of_queriesSatisfy (c := 1)
    (sender_redirected_permitted sid {0} _)
    (cost' := portCost (price (localPrice (P := P) .entries) (globalPrice .entries))) ?_
  · apply hr.mono
    have h : AuthSender.requests m q ≤ 1 := by
      unfold AuthSender.requests
      split <;> decide
    simpa only [Nat.mul_one, Nat.one_mul] using Nat.mul_le_mul_right (4 * Fintype.card P.Row) h
  · rintro (_ | _ | ⟨(_ | _ | _) | ⟨_, _ | _⟩,_⟩) hr <;>
      simp_all [portCost, price, localPrice, globalPrice, permitted, writeCost, AuthSender.entries]

/-- The exact private controller underlying the actual simulator. -/
def controller (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) :
    IdealAdv P sid (Control P) (Return P) (Lend P) where
  Reg _ := ReceiverRuntime.Reg P Sid
  machine k C :=
    if C = ∅ then (AuthenticatedHonest.simulator sid encS H).machine k C
    else if C = {0} then (AuthSender.core sid keyS cfg).machine k C
    else if C = {1} then (AuthenticatedReceiver.core sid encS).machine k C
    else (AuthenticatedBoth.relay sid).machine k C

theorem simulator_eq (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) (A : RealAdv P sid AQ AR LA) :
    AuthenticatedOT.simulator sid encS keyS cfg H A = AuthenticatedAbsorb.compSim A (controller sid encS keyS cfg H) := by
  unfold AuthenticatedOT.simulator AuthenticatedAbsorb.compSim
  congr 1
  funext k C
  by_cases h₀ : C = ∅
  · simp [controller, h₀]; rfl
  by_cases hs : C = {0}
  · simp [controller, hs, AuthSender.simulator, AuthenticatedAbsorb.compSim]; rfl
  by_cases hr : C = {1}
  · simp [controller, hr, AuthenticatedReceiver.simulator, AuthenticatedAbsorb.compSim]; rfl
  · simp [controller, h₀, hs, hr]; rfl

/-- Routed party calls are answered locally. Each actual schedule command
pays for one activation in the selected corruption case. -/
def activationPrice (P : Params) (C : Finset (Fin 2)) (c : Charge) : Control P → ℕ
  | .inl _ => 0
  | .inr _ => branchBudget P C c

theorem controller_allCalls (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P)
    (k : ℕ) (C : Finset (Fin 2)) (q : Control P)
    (st : ((controller sid encS keyS cfg H).machine k C).State) :
    IsQueryBounded ((((controller sid encS keyS cfg H).machine k C).handle q).run st)
      (match q with | .inl _ => 0 | .inr _ => branchCalls P C) := by
  revert st
  by_cases h₀ : C = ∅
  · rw [show (controller sid encS keyS cfg H).machine k C =
        (AuthenticatedHonest.simulator sid encS H).machine k C by simp [controller,h₀]]
    intro st
    rcases q with j | j
    · exact .pure _ 0
    · simp only [branchCalls, h₀, ite_true]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (CertifiedSimHonest.redirected_bound sid C H j st)
  by_cases hs : C = {0}
  · rw [show (controller sid encS keyS cfg H).machine k C =
        (AuthSender.core sid keyS cfg).machine k C by simp [controller,hs]]
    intro st
    rcases q with j | j
    · exact .pure _ 0
    · simp only [branchCalls, hs, ite_true]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (sender_redirected_bound sid C _ (CertifiedSimSender.step_bound sid cfg st j))
  by_cases hr : C = {1}
  · rw [show (controller sid encS keyS cfg H).machine k C =
        (AuthenticatedReceiver.core sid encS).machine k C by simp [controller,hr]]
    intro st
    rcases q with j | j
    · exact .pure _ 0
    · simp only [branchCalls, hr, ite_true]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          (receiver_redirected_bound sid C _ (CertifiedSimReceiver.step_bound sid encS j st))
  · rw [show (controller sid encS keyS cfg H).machine k C =
        (AuthenticatedBoth.relay sid).machine k C by simp [controller,h₀,hs,hr]]
    intro st
    cases q <;> simp [branchCalls,h₀,hs,hr] <;> exact .pure _ 0

private theorem controller_entries (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P)
    (k : ℕ) (C : Finset (Fin 2)) (q : Control P)
    (st : ((controller sid encS keyS cfg H).machine k C).State) :
    IsCostBounded (portCost (price (localPrice (P := P) .entries) (globalPrice .entries)))
      ((((controller sid encS keyS cfg H).machine k C).handle q).run st)
      (activationPrice P C .entries q) := by
  revert st
  by_cases h₀ : C = ∅
  · subst C
    rw [show (controller sid encS keyS cfg H).machine k ∅ =
        (AuthenticatedHonest.simulator sid encS H).machine k ∅ by simp [controller]]
    intro st
    rcases q with j | j
    · exact .pure _ 0
    · have h : (∅ : Finset (Fin 2)) ≠ {0} ∧ (∅ : Finset (Fin 2)) ≠ {1} := by decide
      simpa [activationPrice, branchBudget, branchEntries, h.1, h.2]
        using honest_entries sid encS H k ∅ j st
  by_cases hs : C = {0}
  · subst C
    rw [show (controller sid encS keyS cfg H).machine k {0} =
        (AuthSender.core sid keyS cfg).machine k {0} by simp [controller,h₀]]
    intro st
    rcases q with j | j
    · exact .pure _ 0
    · simp only [activationPrice, branchBudget, branchEntries, ite_true]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (sender_entries sid cfg st j)
  by_cases hr : C = {1}
  · subst C
    rw [show (controller sid encS keyS cfg H).machine k {1} =
        (AuthenticatedReceiver.core sid encS).machine k {1} by simp [controller,hs]]
    intro st
    rcases q with j | j
    · exact .pure _ 0
    · simp only [activationPrice, branchBudget, branchEntries, hs, ite_false, ite_true]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (receiver_entries sid _ (CertifiedSimReceiver.step_install_bound sid encS j st))
  · rw [show (controller sid encS keyS cfg H).machine k C =
        (AuthenticatedBoth.relay sid).machine k C by simp [controller,h₀,hs,hr]]
    intro st
    cases q <;> simp [activationPrice,branchBudget,branchEntries,hs,hr] <;> exact .pure _ 0

/-- All three import accounts for a private controller activation. -/
theorem controller_cost (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P)
    (k : ℕ) (C : Finset (Fin 2)) (c : Charge) (q : Control P)
    (st : ((controller sid encS keyS cfg H).machine k C).State) :
    IsCostBounded (portCost (price (localPrice (P := P) c) (globalPrice c)))
      ((((controller sid encS keyS cfg H).machine k C).handle q).run st)
      (activationPrice P C c q) := by
  cases c with
  | entries => exact controller_entries sid encS keyS cfg H k C q st
  | imports | evaluations =>
    refine (controller_allCalls sid encS keyS cfg H k C q st).of_le ?_
    rintro (_ | _ | ⟨_ | ⟨_, _ | _⟩,_⟩) <;> simp [portCost, price, localPrice, globalPrice, evalCost]

/-- Bound the actual composite simulator using the outer adversary's
weighted activation budget. No budget premise is imposed on our controller. -/
theorem simulator_cost (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P)
    (A : RealAdv P sid AQ AR LA) (k : ℕ) (C : Finset (Fin 2)) (c : Charge) (q : AQ) {b : ℕ}
    (hA : ∀ st, IsCostBounded (portCost (price (activationPrice P C c) (globalPrice c)))
      (((A.machine k C).handle q).run st) b)
    (st : ((AuthenticatedOT.simulator sid encS keyS cfg H A).machine k C).State) :
    IsCostBounded (portCost (price (localPrice (P := P) c) (globalPrice c)))
      ((((AuthenticatedOT.simulator sid encS keyS cfg H A).machine k C).handle q).run st) b := by
  revert st
  rw [simulator_eq]
  intro st
  exact compSim_handle_cost A (controller sid encS keyS cfg H) k C _ _ _
    (controller_cost sid encS keyS cfg H k C c) q st (hA st.1)
/-- Only the routed scheduler requests incur private controller activations. -/
def schedulePrice : Control P → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Derive the weighted budget from independent counts of scheduling and
direct port activity. The direct activity charge is unchanged by attachment. -/
theorem simulator_cost_of_budgets (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P)
    (A : RealAdv P sid AQ AR LA) (k : ℕ) (C : Finset (Fin 2)) (c : Charge) (q : AQ)
    {schedule direct : ℕ}
    (hSchedule : ∀ st, IsCostBounded (portCost (price (schedulePrice (P := P)) (fun _ => 0)))
      (((A.machine k C).handle q).run st) schedule)
    (hDirect : ∀ st, IsCostBounded (portCost (price (fun _ => 0) (globalPrice c)))
      (((A.machine k C).handle q).run st) direct)
    (st : ((AuthenticatedOT.simulator sid encS keyS cfg H A).machine k C).State) :
    IsCostBounded (portCost (price (localPrice (P := P) c) (globalPrice c)))
      ((((AuthenticatedOT.simulator sid encS keyS cfg H A).machine k C).handle q).run st)
      (schedule * branchBudget P C c + direct) := by
  apply simulator_cost sid encS keyS cfg H A k C c q _ st
  intro s
  have hs := (hSchedule s).mul_of_le (c := branchBudget P C c)
    (cost' := portCost (price (activationPrice P C c) (fun _ => 0)))
    (by rintro (_ | _ | ⟨(_ | _) | _,_⟩) <;> simp [portCost, price, activationPrice, schedulePrice])
  exact (hs.add (hDirect s)).of_le (by
    rintro (_ | _ | ⟨_ | _,_⟩) <;> simp [portCost, price])
end QromOT.BatchOT.Global.CertifiedSimBudget
