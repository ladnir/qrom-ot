import EchoOT.BatchOT.Global.AuthNativeReceiverLaw

/-! # The receiver simulator's private programming budget

The write authorization belongs to the ideal functionality. The one-word
bound follows from the actual controller and the supported schedules, even
if the current table or the honest sender's input changes between activations.
-/
noncomputable section
namespace EchoOT.BatchOT.Global.AuthNativeReceiver
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact ReceiverRuntimeCosts AuthenticatedForward
open ReceiverRuntime (Memory Schedule triggerKeys)
open OracleComp (IsCostBounded)
variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]

open scoped Classical in
def pending (m : Memory P) : ℕ := if m.core.phase = .wait1 then 1 else 0

def requests (m : Memory P) (q : Schedule P) : ℕ :=
  if (triggerKeys q m).isSome then pending m else 0

/-- Count every word on the wrapper's programming port. -/
def entries (sid : Sid) : RoutedNetQ 2 (BatchInput P) (Back P) ⊕
    (↥(Access sid {1}) × Quantum.ProgrammableRO.Request (AuthenticatedLayout.Value (P := P))) → ℕ
  | .inl (.inr (.inr w)) => w.length
  | _ => 0

omit [DecidableEq Sid] in
theorem step_cost (sid : Sid) (encS : ProbComp P.EncCoins) (m : Memory P) (q : Schedule P) :
    IsCostBounded (cost .install) (ReceiverRuntime.step sid encS q m) (requests m q) := by
  by_cases h : m.core.phase = .wait1
  · cases ht : triggerKeys q m with
    | none =>
      rw [ReceiverRuntime.step_quiet sid encS q m h ht]
      exact .pure _ _
    | some x =>
      simp only [requests,ht,Option.isSome_some,ite_true,pending]
      exact schedule_budget sid encS m q
  · exact (schedule_budget sid encS m q).mono (by simp [h])

omit [DecidableEq Sid] in
theorem redirected_cost (sid : Sid) (encS : ProbComp P.EncCoins) (m : Memory P) (q : Schedule P) :
    IsCostBounded (portCost (entries (P := P) sid))
      (ProbOracleComp.simulate (redirect sid {1}) (ReceiverRuntime.step sid encS q m))
      (requests m q) := by
  let charge : (QOp (ReceiverRuntime.W P Sid) ⊕ (Σ j, Sum.elim (NetworkL P)
    (GlobalPort.Inside (Access sid {1}) (LocalL P Sid)) j ↪ ReceiverRuntime.W P Sid)) → ℕ
    | .inl _ => 0
    | .inr ⟨j,_⟩ => entries sid j
  have h : IsCostBounded (Sum.elim (fun _ : ℕ => 0) charge)
      (ProbOracleComp.simulate (redirect sid {1}) (ReceiverRuntime.step sid encS q m))
      (requests m q) := by
    apply ProbOracleComp.isCostBounded_simulate (cost := callCost .install) (cost' := charge)
    · rintro (op | ⟨(p | b | w) | ⟨⟩,e⟩)
      all_goals simp only [redirect,ite_true]
      all_goals exact IsCostBounded.query (Sum.inr _)
    · exact step_cost sid encS m q
  refine h.of_le ?_
  rintro (_ | _ | ⟨_,_⟩) <;> exact le_rfl

omit [Nonempty P.Seed] in
theorem schedule_potential (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P)
    (m : Memory P) (ot : BatchState P) (q : Schedule P) (y : Option (FS.Message P) × ReceiverIdeal.Data P)
    (hy : y ∈ (ReceiverIdeal.classical encS T q (m,ot)).support) :
    requests m q + pending y.2.1 ≤ pending m := by
  have h := ReceiverIdealSteps.schedule_progress encS T (m,ot) q y hy
  by_cases hy' : y.2.1.core.phase = .wait1
  · have hp := h hy'
    have hm : m.core.phase = .wait1 := hp.1
    simp [requests,pending,hp.2.2,hm,hy']
  · simp [requests,pending,hy']
    split <;> omega

inductive Trace (encS : ProbComp P.EncCoins) : Memory P → Memory P → ℕ → Prop
  | nil (m) : Trace encS m m 0
  | cons {m u : Memory P} {n : ℕ} (T : FixedTables.Tables P) (ot : BatchState P)
      (q : Schedule P) (y : Option (FS.Message P) × ReceiverIdeal.Data P)
      (hy : y ∈ (ReceiverIdeal.classical encS T q (m,ot)).support)
      (hs : Trace encS y.2.1 u n) : Trace encS m u (requests m q + n)

omit [Nonempty P.Seed] in
theorem trace_write_bound {encS : ProbComp P.EncCoins} {m u : Memory P} {n : ℕ}
    (h : Trace encS m u n) : n ≤ 1 := by
  suffices n + pending u ≤ pending m by
    unfold pending at *
    split_ifs at * <;> omega
  induction h with
  | nil => simp
  | cons T ot q y hy _ ih =>
    exact (Nat.add_assoc _ _ _).le.trans
      ((Nat.add_le_add_left ih _).trans (schedule_potential _ T _ ot q y hy))

end EchoOT.BatchOT.Global.AuthNativeReceiver
