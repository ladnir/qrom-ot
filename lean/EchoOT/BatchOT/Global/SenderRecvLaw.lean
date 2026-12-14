import EchoOT.BatchOT.Global.SenderActivations

/-! # Finite receive transitions and their local simulator projection -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.SenderRecvLaw
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Programmable GlobalLayout CorruptSender
open SenderRuntime SenderIdealHost SenderDecisionReads SenderActivations
variable {P : Params} [Nonempty P.OutSeed]

def record (s : Memory P) (ot : BatchState P) :
    FS.SenderReads.Result P → (Option (FS.Message P) × Memory P) × BatchState P
  | none => ((none,{s with phase := .done}),(backdoorStep .abort ot).2)
  | some (ab,fin) =>
    let o := some (FS.Message.correction (ab,fin.u))
    ((o,{s with phase := .waiting fin,fromReceiver := o}),ot)

def recv (cfg : SimConfig P) (t : FixedTables.Tables P) (s : Memory P) (ot : BatchState P)
    (m : FS.Message P) : ProbComp ((Option (FS.Message P) × Memory P) × BatchState P) := do
  match s.phase,m with
  | .checking d,.response f =>
    if ot.receiverChoice.isSome then
      let r ← FS.SenderReads.drawAt (privateState t s) cfg d f
      return record s ot r
    return ((none,s),ot)
  | .waiting fin,.payload Y =>
    let msgs := simPairs (t.main.out Y.1) fin.D fin.ystar fin.u Y.2
    return ((none,{s with phase := .done}),(backdoorStep .deliver (inputStep 0 (.send msgs) ot).2).2)
  | _,_ => return ((none,s),ot)

theorem projection (cfg : SimConfig P) (t : FixedTables.Tables P) (s : Memory P) (ot : BatchState P)
    (m : FS.Message P) :
    Prod.map (Prod.map id (privateState t)) id <$> recv cfg t s ot m =
    FS.SenderSim.evalRecv cfg (privateState t s) ot m := by
  cases hp : s.phase <;> cases m <;>
    simp only [recv,FS.SenderSim.evalRecv,privateState,FS.SenderReads.PhaseAt,hp,map_pure,Prod.map,id_eq]
  rename_i d f
  split
  · rw [map_bind,← FS.SenderReads.drawAt_expand,bind_map_left]
    apply congrArg _
    funext r
    rcases r with _ | ⟨ab,fin⟩ <;> rfl
  · simp [privateState,hp,FS.SenderReads.PhaseAt]

variable {Sid W Ref : Type} [Session Sid] [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
variable [Nonempty P.Table] [Nonempty P.Seed]
local notation "size" => addressBits P Sid + answerBits P

theorem physical (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (g : State P Sid) (ρ : OuterDevice W Ref)
    (cfg : SimConfig P) (s : Memory P) (ot : BatchState P) (m : FS.Message P) :
    evalRuntime sid κ e (SenderRuntime.recv sid cfg s m) ot g (zeroExtend ρ size) =
      (recv cfg (g.tables sid) s ot m).eval.map (fun (r,b) => ((r,b,g),zeroExtend ρ size)) := by
  cases hp : s.phase <;> cases m <;>
    simp only [SenderRuntime.recv,recv,hp,evalRuntime_pure,ProbComp.eval_pure,PMF.pure_map]
  · rename_i d f
    erw [evalRuntime_bind,evalRuntime_ideal,PMF.pure_bind]
    dsimp only
    change evalRuntime sid κ e (if ot.receiverChoice.isSome then _ else _) ot g _ = _
    split
    · erw [evalRuntime_bind,draw_eval,PMF.bind_map]
      simp only [ProbComp.eval_bind,ProbComp.eval_pure,PMF.map_bind,PMF.pure_map]
      apply congrArg (PMF.bind _)
      funext r
      cases r with
      | none =>
        dsimp only [Function.comp_apply]
        erw [evalRuntime_bind,evalRuntime_ideal,PMF.pure_bind]
        exact evalRuntime_pure _ _ _ _ _ _ _
      | some v =>
        rcases v with ⟨ab,fin⟩
        exact evalRuntime_pure _ _ _ _ _ _ _
    · simp only [ProbComp.eval_pure,PMF.pure_map]
      exact evalRuntime_pure sid κ e _ _ _ _
  · rename_i fin Y
    erw [evalRuntime_bind,payload_eval,PMF.pure_bind]
    dsimp only
    erw [evalRuntime_bind,evalRuntime_ideal,PMF.pure_bind]
    dsimp only
    erw [evalRuntime_bind,evalRuntime_ideal,PMF.pure_bind]
    exact evalRuntime_pure _ _ _ _ _ _ _

end EchoOT.BatchOT.Global.SenderRecvLaw
