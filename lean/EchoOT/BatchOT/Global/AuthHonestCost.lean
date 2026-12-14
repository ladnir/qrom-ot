import EchoOT.BatchOT.Global.AuthHonestSimulator
import EchoOT.BatchOT.Global.AuthenticatedForwardCost

/-! # The native passive simulator never programs the setup -/

noncomputable section

namespace EchoOT.BatchOT.Global.AuthenticatedHonest

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq AuthenticatedReceiver AuthenticatedForward
open OracleComp (IsCostBounded)
open ReceiverRuntimeCosts (Charge)

variable {P : Params} {Sid : Type} [Session Sid]

private theorem physical_noWrite (sid : Sid) (C : Finset (Fin 2))
    (q : ReceiverPhysicalTrigger.Read P ⊕ OTBackdoor) :
    IsCostBounded (Sum.elim (fun _ => 0) (callCharge (P := P) sid C Charge.install))
      (physical sid C q) 0 := by
  let cost := Sum.elim (fun _ : ℕ => 0) (callCharge (P := P) sid C Charge.install)
  let spec := AuthenticatedForward.Ports P sid C
  have query (r : _) (hr : cost (.inr r) = 0) :
      IsCostBounded cost (ProbOracleComp.query (spec := spec) r) 0 :=
    hr ▸ IsCostBounded.query (Sum.inr r)
  rcases q with ⟨h,x⟩ | b
  · unfold physical ReceiverBasisRead.readWord
    apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
    refine (query (.inl _) rfl).bind (n := 0) (m := 0) fun _ => ?_
    refine (query (.inr ⟨.inr (_, .eval), _⟩) rfl).bind (n := 0) (m := 0) fun _ => ?_
    refine (query (.inl _) rfl).bind (n := 0) (m := 0) fun _ => ?_
    exact (query (.inl _) rfl).bind (n := 0) (m := 0) fun _ => .pure _ 0
  · unfold physical
    exact (query (.inr ⟨.inl (.inr (.inl b)), _⟩) rfl).bind (n := 0) (m := 0) fun _ => .pure _ 0

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Zero programming requests on every activation, including arbitrary incoming memory. -/
theorem simulator_noWrite (sid : Sid) (encS : ProbComp P.EncCoins)
    (H : EchoOT.BatchOTq.Receiver.Rows.RowHiding P) (C : Finset (Fin 2)) (k : ℕ)
    (q : ReceiverRuntime.Schedule P) (m : ((simulator sid encS H).machine k C).State) :
    IsCostBounded (Sum.elim (fun _ => 0) (callCharge (P := P) sid C Charge.install))
      ((((simulator sid encS H).machine k C).handle (.inr q)).run m) 0 := by
  apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
  apply ProbOracleComp.isCostBounded_simulate (cost := fun _ => 0)
    (cost' := callCharge (P := P) sid C Charge.install)
  · exact physical_noWrite sid C
  · exact IsCostBounded.of_forall_cost_eq_zero (fun q => by cases q <;> rfl) _

end EchoOT.BatchOT.Global.AuthenticatedHonest
