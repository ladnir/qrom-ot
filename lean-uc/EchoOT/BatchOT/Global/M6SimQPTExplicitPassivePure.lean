import EchoOT.BatchOT.Global.M6SimQPTExplicitPassiveStock
import EchoOT.BatchOT.Global.AuthHonestNativeReplay

/-! # Party inputs and initialization of the explicit passive endpoint -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact AuthenticatedLayout AuthReceiverReplay Receiver.Rows

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
    [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.Salt]
    [Nonempty P.Offset] [Nonempty P.OutSalt] [Nonempty {Δ : P.L // P.π Δ = 1}]

theorem passive_handle_party_explicit (d : Defaults P) (sid : Sid)
    (encS : ProbComp P.EncCoins) (H : RowHiding P) (k : ℕ)
    (i : Fin 2) (x : BatchInput P) (m : PassiveRuntime.Memory H) (ot : BatchState P) (g : Bank P Sid) :
    (((passiveStock sid encS H d k).handle (.inl (.inl (i,x)))).run ((m,ot),g)) =
      let v := inputStep i x ot
      pure (v.1,((m,v.2),g)) := by
  fin_cases i <;> rfl

theorem passive_handle_routed_explicit (d : Defaults P) (sid : Sid)
    (encS : ProbComp P.EncCoins) (H : RowHiding P) (k : ℕ)
    (i : Fin 2) (x : BatchInput P) (m : PassiveRuntime.Memory H) (ot : BatchState P) (g : Bank P Sid) :
    (((passiveStock sid encS H d k).handle (.inl (.inr (.inl (i,x))))).run ((m,ot),g)) =
      pure (.inl none,((m,ot),g)) := by
  fin_cases i <;> rfl

theorem passive_init_explicit (d : Defaults P) (sid : Sid) (encS : ProbComp P.EncCoins)
    (H : RowHiding P) (k : ℕ) :
    (passiveStock sid encS H d k).init.eval = (nativeSetup P Sid k).init.eval.bind fun g =>
      (passiveCoins encS H).eval.map fun c => ((PassiveRuntime.Memory.fresh c, ({} : BatchState P)), g) := by
  erw [qgExecMachine_init]
  change ((do
      let g ← (nativeSetup P Sid k).init
      let ot ← pure ({} : BatchState P)
      let m ← PassiveRuntime.Memory.fresh <$> passiveCoins encS H
      pure ((m, ot), g)) : ProbComp _).eval = _
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.pure_bind,
    PMF.bind_bind, PMF.map, Function.comp_def]

end EchoOT.BatchOT.Global.M6SimQPTExplicit
