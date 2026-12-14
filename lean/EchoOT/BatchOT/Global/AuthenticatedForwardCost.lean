import EchoOT.BatchOT.Global.AuthenticatedForward
import EchoOT.BatchOT.Global.ReceiverRuntimeCosts

/-! # Inherited reads and writes of the authenticated receiver simulator -/

noncomputable section
namespace EchoOT.BatchOT.Global.AuthenticatedForward

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort
open EchoOT.BatchOT EchoOT.BatchOTq Compact
open ReceiverRuntimeCosts (Charge)
open OracleComp (IsCostBounded)

variable {P : Params} {Sid α : Type} [Session Sid]

/-- Charge the public evaluations and the private writes separately. -/
abbrev callCharge (sid : Sid) (C : Finset (Fin 2)) (c : Charge) :
    QOp (ReceiverRuntime.W P Sid) ⊕ (Σ g, Sum.elim (NetworkL P)
      (Inside (Access sid C) (LocalL P Sid)) g ↪ ReceiverRuntime.W P Sid) → ℕ
  | .inr ⟨.inr (_, .eval), _⟩ => c.read
  | .inr ⟨.inl (.inr (.inr _)), _⟩ => c.write
  | _ => 0

/-- Reinterpreting the controller preserves its separate read and write budgets. -/
theorem redirect_cost (sid : Sid) (C : Finset (Fin 2)) (c : Charge)
    (Y : ReceiverRuntime.Runtime P Sid α) {n : ℕ}
    (h : IsCostBounded (ReceiverRuntimeCosts.cost c) Y n) :
    IsCostBounded (Sum.elim (fun _ => 0) (callCharge (P := P) sid C c))
      (ProbOracleComp.simulate (redirect sid C) Y) n := by
  apply ProbOracleComp.isCostBounded_simulate (cost := ReceiverRuntimeCosts.callCost c) _ h
  rintro (op | ⟨((q | q | req) | ⟨⟩), e⟩)
  · exact IsCostBounded.query _
  · exact IsCostBounded.query _
  · exact IsCostBounded.query _
  · by_cases hC : C = {1}
    · simp only [redirect, hC, ite_true]
      exact IsCostBounded.query _
    · simp only [redirect, hC, ite_false]
      exact IsCostBounded.pure _ _
  · exact IsCostBounded.query _

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]

/-- The first keys activation inherits the checked public evaluation budget. -/
theorem process_keys_evals (sid : Sid) (encS : ProbComp P.EncCoins)
    (mem : ReceiverCore.Memory P) (K : P.Flight1) (phase : mem.phase = .wait1) :
    IsCostBounded (Sum.elim (fun _ => 0) (callCharge (P := P) sid {1} Charge.eval))
      (ProbOracleComp.simulate (redirect sid {1}) (ReceiverRuntime.process sid encS mem (.keys K)))
      (5 * Fintype.card P.Row + Fintype.card P.Check + 5) :=
  redirect_cost sid {1} Charge.eval _ (ReceiverRuntimeCosts.process_keys_eval sid encS mem K phase)

/-- The first keys activation issues at most one request to program the binding digest. -/
theorem process_keys_writes (sid : Sid) (encS : ProbComp P.EncCoins)
    (mem : ReceiverCore.Memory P) (K : P.Flight1) (phase : mem.phase = .wait1) :
    IsCostBounded (Sum.elim (fun _ => 0) (callCharge (P := P) sid {1} Charge.install))
      (ProbOracleComp.simulate (redirect sid {1}) (ReceiverRuntime.process sid encS mem (.keys K))) 1 :=
  redirect_cost sid {1} Charge.install _ (ReceiverRuntimeCosts.process_keys_install sid encS mem K phase)

end EchoOT.BatchOT.Global.AuthenticatedForward
