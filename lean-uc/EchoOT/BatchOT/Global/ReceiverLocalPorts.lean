import EchoOT.BatchOT.Global.ReceiverLocalDelivery
import EchoOT.BatchOT.Global.ReceiverInitializers

/-! # Four-port semantics of the full delayed ideal receiver -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.ReceiverLocalPorts
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq EchoOT.BatchOTq.Receiver Compact FixedTables FS FS.ReceiverExchange

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Salt] [Nonempty P.OutSalt]
  [Nonempty P.Offset]

abbrev dense (encS : ProbComp P.EncCoins) (κ : ℕ) :=
  (ReceiverIdealExchange.withAdapter (P := P)).comp (idealWorld (ReceiverCore.denseDelayed encS) κ {1})

abbrev St (encS : ProbComp P.EncCoins) :=
  Local P × Sim.SimState P (Glue.rowsPart P encS) × BatchState P

def tables (encS : ProbComp P.EncCoins) (s : St encS) : Tables P :=
  ⟨s.2.1.T,s.2.1.Hb,s.1.hashes.first,s.1.hashes.challenge⟩

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem tables_rep (encS : ProbComp P.EncCoins) (T : Tables P) (s : ReceiverRuntime.Memory P) (ot : BatchState P) :
    tables encS (⟨⟨T.first,T.challenge⟩,s.inbox⟩, ReceiverLocalDelivery.rep encS T s.core, ot) =
      ReceiverIdeal.currentTables T s := rfl

def wires (h : HashPort) :
    Fin (h.inputBits P + h.outputBits P) ↪ (Empty ⊕ (Empty ⊕ Empty)) ⊕ FS.lend P (h.command P) := by
  cases h <;> exact Function.Embedding.inr

private def dispatch (encS : ProbComp P.EncCoins) : (q : NetQ P) → Sim.SimState P (Glue.rowsPart P encS) →
    ProbOracleComp (QPorts (Empty ⊕ LN P q) (Sim.FLend P) (Sim.FSpec P))
      (RoutedNetR (OTOutput P.Output) (NetR P) × Sim.SimState P (Glue.rowsPart P encS))
  | .ro g,s => Sim.simNet (.ro g) s
  | q,s => ReceiverCore.delayedNet q s

/-- Independent of phase, a hash call to the FS ideal wrapper acts on the
borrowed wires and returns the complete local state unchanged. -/
theorem hashStep (encS : ProbComp P.EncCoins) (κ : ℕ) (s : St encS) (h : HashPort) :
    (((dense encS κ).handle (.inr (.inr (h.command P)))).run s) = (do
      let _ ← ProbOracleComp.query (.inl ⟨_, wires h, .unitary (xorGate (Programmable.portAnswer (tables encS s) h))⟩)
      pure (.inr none,s)) := by
  have eq : ReceiverCore.delayedNet (R := Glue.rowsPart P encS) = dispatch encS := by
    funext q m
    cases q <;> first | rfl | simp [dispatch,ReceiverCore.delayedNet,revealsOpposite]
  unfold dense idealWorld ReceiverCore.denseDelayed
  rw [eq]
  cases h <;> rfl

/-- An external party input is forwarded to the one native batch OT. It
changes neither the FS inbox nor the delayed simulator's state. -/
theorem partyStep (encS : ProbComp P.EncCoins) (κ : ℕ) (s : St encS) (i : Fin 2) (x : BatchInput P) :
    (((dense encS κ).handle (.inl (i,x))).run s) =
      pure ((ReceiverIdeal.partyStep i x s.2.2).1,s.1,s.2.1,(ReceiverIdeal.partyStep i x s.2.2).2) := by
  fin_cases i <;> cases x <;> rfl

/-- Embed an algebraically tabulated global receiver into the delayed
simulator and keep the actual functionality's state. -/
def represent (encS : ProbComp P.EncCoins) (T : Tables P) (s : ReceiverIdeal.Data P) : St encS :=
  (⟨⟨T.first,T.challenge⟩,s.1.inbox⟩,ReceiverLocalDelivery.rep encS T s.1.core,s.2)

open ReceiverInitializers in
/-- The local delayed controller starts with precisely the same private
coins as the compact controller; only its table representation changes. -/
theorem dense_init (encS : ProbComp P.EncCoins) (κ : ℕ) {α : Type} (k : St encS → PMF α) :
    (dense encS κ).init.eval.bind k =
      (ReceiverSessionLaw.single P).bind fun T => (ReceiverCore.controller encS).init.eval.bind
        fun m => k (represent encS T (⟨m,none⟩,{})) := by
  refine Eq.trans ?_ (ideal_init encS κ (fun v => k (represent encS (unpack v).1 (unpack v).2)))
  have hi : (((idealProtocol P) κ {1}).routeCorrupt {1}).init.eval = PMF.pure ({} : BatchState P) := rfl
  simp only [dense, ReceiverIdealExchange.withAdapter, idealWorld, hi, ReceiverCore.denseDelayed,
    QMachine.liftRight, FS.ReceiverExchange.adapter, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_map, PMF.bind_bind, PMF.bind_map, PMF.pure_bind,Function.comp_apply]
  rfl

end EchoOT.BatchOT.Global.ReceiverLocalPorts
