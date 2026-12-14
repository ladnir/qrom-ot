import EchoOT.BatchOT.Global.AuthReceiverReplayCaller
import EchoOT.BatchOT.Global.ReceiverIdealExecution

/-! # The tabulated legacy receiver simulator on the replay port -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.AuthReceiverReplayLegacy

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact AuthenticatedLayout AuthReceiverReplay AuthReceiverReplayCaller

variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]

abbrev OldIdealState (P : Params) (Sid : Type) := ReceiverIdeal.Data P × (Sid → FixedTables.Tables P)

/-- The immutable four-table bank together with the locally installed binding. -/
def idealBank (sid : Sid) (s : OldIdealState P Sid) : Bank P Sid :=
  ⟨readTables (ReceiverIdealSteps.setupOf s.2 sid s.1.1.core).tables,
    Cslib.Crypto.Protocols.UC.ProgrammableRO.empty⟩

/-- The original tabulated classical step with its immutable bank carried
along as state. The schedule reads that bank and updates only the controller. -/
def idealStep (sid : Sid) (encS : ProbComp P.EncCoins) :
    ∀ j, OldIdealState P Sid → PMF (LegacyR P j × OldIdealState P Sid)
  | .inl (i,x), (s,T) =>
      let r := ReceiverIdeal.partyStep i x s.2
      PMF.pure (r.1,(s.1,r.2),T)
  | .inr q, (s,T) => (ReceiverIdeal.classical encS (T sid) q s).map
      (fun (r,s') => (r,s',T))

omit [Session Sid] [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Seed] [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem idealStep_bank (sid : Sid) (encS : ProbComp P.EncCoins)
    (j : LegacyCommand P) (s : OldIdealState P Sid) (r : LegacyR P j) (s' : OldIdealState P Sid)
    (h : (r,s') ∈ (idealStep sid encS j s).support) : s'.2 = s.2 := by
  rcases s with ⟨s,T⟩
  rcases j with ⟨i,x⟩ | q
  · have he := (PMF.mem_support_pure_iff ..).mp h
    cases he
    rfl
  · obtain ⟨⟨a,s₀⟩,_,he⟩ := (PMF.mem_support_map_iff ..).mp h
    cases he
    rfl

def attachBank (T : Sid → FixedTables.Tables P) (s : ReceiverIdealExecution.Local P W Ref) :
    Runtime W Ref (OldIdealState P Sid) :=
  ((s.1,T),s.2)

omit [Nonempty P.Seed] [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem fixedCall_eq (sid : Sid) (encS : ProbComp P.EncCoins) (T : Sid → FixedTables.Tables P)
    (k : ℕ) (q : ReceiverIdealExecution.Port P Sid W) (s : ReceiverIdealExecution.Local P W Ref) :
    (ReceiverIdealExecution.fixedCall sid encS T q s).map (Prod.map id (attachBank T)) =
      oldHandler (L := LegacyL P k) (bankAnswer ∘ idealBank sid) (idealStep sid encS) q
        (attachBank T s) := by
  rcases s with ⟨s,ρ⟩
  rcases q with op | ⟨(⟨i,x⟩ | q) | ⟨⟩,e⟩
  · simp only [ReceiverIdealExecution.fixedCall, oldHandler, attachBank, PMF.map_comp,
      Function.comp_def, Prod.map_apply, id_eq]
  · simp only [ReceiverIdealExecution.fixedCall, oldHandler, attachBank, PMF.pure_map,
      idealStep, Prod.map_apply, id_eq]
  · simp only [ReceiverIdealExecution.fixedCall, oldHandler, attachBank, PMF.map_comp,
      idealStep, Function.comp_def, Prod.map_apply, id_eq]
  · simp only [ReceiverIdealExecution.fixedCall, oldHandler, attachBank, idealBank, bankAnswer,
      AuthenticatedLayout.answer_native, closedHandler_unitary, PMF.pure_map,
      Function.comp_def, Prod.map_apply, id_eq]

omit [Nonempty P.Seed] [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem conditioned_ideal {α : Type} (sid : Sid) (encS : ProbComp P.EncCoins)
    (T : Sid → FixedTables.Tables P) (k : ℕ)
    (Y : ProbOracleComp (ReceiverIdealExecution.Reply P Sid W) α)
    (s : ReceiverIdeal.Data P) (ρ : DeviceState (Wires.card W) Ref Unit) :
    (ProbOracleComp.runWith (ReceiverIdealExecution.fixedCall sid encS T) Y (s,ρ)).map Prod.fst =
      (ProbOracleComp.runWith (oldHandler (L := LegacyL P k) (bankAnswer ∘ idealBank sid)
        (idealStep sid encS)) Y ((s,T),ρ)).map Prod.fst :=
  ProbOracleComp.runWith_map_fst_of_represent _ _ (attachBank T) (fixedCall_eq sid encS T k) Y (s,ρ)

/-- The genuine legacy global ideal execution, written as the old-handler
mixture used by authenticated replay. -/
theorem ideal_execution_eq (sid : Sid) (encS : ProbComp P.EncCoins)
    (Z : ReceiverRuntimeHybrid.Env P Sid) (k : ℕ) (z : List Bool) :
    ReceiverRuntime.execution sid encS Z k z =
      (Programmable.independentTables P Sid).eval.bind fun T =>
        (ReceiverCore.controller encS).init.eval.bind fun m =>
          (ProbOracleComp.runWith (oldHandler (L := LegacyL P k) (bankAnswer ∘ idealBank sid)
            (idealStep sid encS)) (Z k z)
            (((ReceiverIdealExecution.startMemory m,{}),T),Z.init k z)).map Prod.fst := by
  rw [ReceiverIdealExecution.execution_eq]
  apply congrArg (PMF.bind _)
  funext T
  apply congrArg (PMF.bind _)
  funext m
  exact conditioned_ideal sid encS T k (Z k z) _ _

end EchoOT.BatchOT.Global.AuthReceiverReplayLegacy
