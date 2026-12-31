import Batteries.Tactic.OpenPrivate
import QromOT.Efficiency.Reduction.Codec.Honest
import QromOT.Security.OracleSimulation.PassiveReductionState
import QromOT.Efficiency.Reduction.HonestMachine

/-! Table-free warm transitions of the passive test. -/
noncomputable section
set_option maxErrors 8
namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Probability
open QromOT.BatchOTq QromOT.BatchOTq.Passive QromOT.BatchOTq.Compact.PassiveReduction

variable {P : Params}

def warmSend (s : Warm P) (m : Flight P) : ProbComp (NetR P × Warm P) :=
  match s.sph, m with
  | .wait1,.f1 _ =>
    let out := some (.f2 s.view.h)
    pure (out,{s with sph := .wait3,sout := out})
  | .wait3,.f3 _ =>
    let out := some (.f4 (s.view.L,s.view.tg))
    pure (out,{s with sph := .wait5,sout := out})
  | .wait5,.f5 f =>
    match s.msgs with
    | some msg => do
      let pad ← drawOpt s.pad
      let out := some (.f6 (s.view.ζ,fun j b => msg j b + pad j (b + f.2 j)))
      pure (out,{s with pad := some pad,sph := .done,sout := out})
    | none => pure (none,s)
  | _,_ => pure (none,s)

def warmRecv (s : Warm P) (m : Flight P) : ProbComp (NetR P × Warm P) :=
  match s.rph, m with
  | .wait2,.f2 _ =>
    let out := some (.f3 s.view.ρ)
    pure (out,{s with rph := .wait4,rout := out})
  | .wait4,.f4 _ =>
    match s.σ with
    | some σ => do
      let corr ← drawOpt s.corr
      let out := some (.f5 (s.view.ab,fun j => σ j + corr j))
      pure (out,{s with corr := some corr,rph := .wait6,rout := out})
    | none => pure (none,s)
  | .wait6,.f6 _ =>
    match s.σ, s.msgs with
    | some σ,some msg => pure (none,{s with rph := .done (select msg σ)})
    | _,_ => pure (none,s)
  | _,_ => pure (none,s)

def warmNet (q : NetQ P) (s : Warm P) : ProbComp (NetR P × Warm P) :=
  match q with
  | .deliver i =>
    if i = 0 then
      match s.rout with
      | some m => warmSend s m
      | none => pure (none,s)
    else
      match s.rph with
      | .start =>
        let out := some (.f1 s.view.f1)
        pure (out,{s with rph := .wait2,rout := out})
      | _ =>
        match s.sout with
        | some m => warmRecv s m
        | none => pure (none,s)
  | .read i => pure (if i = 0 then s.sout else s.rout,s)
  | _ => pure (none,s)

theorem warmSend_eq (s : Warm P) (m : Flight P) (T : P.Table) (B : P.BindTable) :
    warmSend s m = Prod.map id Warm.erase <$> sendStep (s.attach T B) m := by
  rcases s with ⟨v,c,p,σ,msg,rph,sph,rout,sout⟩
  cases sph <;> cases m <;> cases msg <;> try rfl
  simp only [warmSend,sendStep,Warm.attach,map_bind,map_pure]
  rfl

theorem warmRecv_eq (s : Warm P) (m : Flight P) (T : P.Table) (B : P.BindTable) :
    warmRecv s m = Prod.map id Warm.erase <$> recvStep (s.attach T B) m := by
  rcases s with ⟨v,c,p,σ,msg,rph,sph,rout,sout⟩
  cases rph <;> cases m <;> cases σ <;> cases msg <;> try rfl
  all_goals
    simp only [warmRecv,recvStep,Warm.attach,map_bind,map_pure]
    rfl

theorem warmNet_eq (q : NetQ P) (s : Warm P) (T : P.Table) (B : P.BindTable) :
    warmNet q s = Prod.map id Warm.erase <$> netC q (s.attach T B) := by
  cases q with
  | read i => simp [warmNet,netC,Warm.attach]; rfl
  | inject | ro => simp [warmNet,netC]
  | deliver i =>
    rcases s with ⟨v,c,p,σ,msg,rph,sph,rout,sout⟩
    by_cases hi : i = 0
    · cases rout <;> simp only [warmNet,netC,hi,ite_true,Warm.attach]
      · rfl
      · apply warmSend_eq
    · cases rph <;> cases sout <;> simp only [warmNet,netC,hi,ite_false,Warm.attach]
      all_goals first | rfl | apply warmRecv_eq

open private innerDeliver from QromOT.Efficiency.Reduction.HonestMachine
theorem innerDeliver_warm {H : Receiver.Rows.RowHiding P} [Nonempty P.Table]
    (base : FixedTables.Tables P) (ch : QromOT.BatchOT.CorruptSender.Lattice.Challenge P)
    (i : Fin 2) (w : Writes P) (s : Warm P) :
    (innerDeliver H base ch i).run (.inr (w,s)) =
      (fun r => (r.1,Sum.inr (w,r.2))) <$> warmNet (.deliver i) s := by
  rw [warmNet_eq (.deliver i) s QromOT.BatchOTq.dfltTable (fun _ => 0),Functor.map_map]
  simp only [innerDeliver,StateT.run,readyValue,bind_pure_comp,Prod.map,id_eq]

end QromOT.BatchOT.Global.CertifiedFixedCodec
