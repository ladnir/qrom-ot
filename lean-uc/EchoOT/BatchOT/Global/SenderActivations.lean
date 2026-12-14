import EchoOT.BatchOT.Global.SenderDecisionReads

/-! # Coupling the first flight and the selective-abort decision to the physical simulator -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace EchoOT.BatchOT.Global.SenderActivations
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Programmable GlobalLayout CorruptSender
open SenderRuntime SenderIdealHost SenderDecisionReads
variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref]
variable [Nonempty P.Table] [Nonempty P.Seed]
local notation "size" => addressBits P Sid + answerBits P

def privateState (t : FixedTables.Tables P) (s : Memory P) : FS.SenderSim.Private P :=
  {T := t.main,G := t.bind,H := ⟨t.first,t.challenge⟩,first := firstFlight s.n,k := Function.curry s.k
   phase := FS.SenderReads.PhaseAt t.main s.phase,fromSender := s.fromSender,fromReceiver := s.fromReceiver}

theorem first_eval (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (ot : BatchState P)
    (g : State P Sid) (ρ : OuterDevice W Ref) (s : Memory P)
    (fresh : g.registered sid = none) (unused : g.spent sid = false) :
    let K := firstFlight s.n
    let post := SenderNonceEnergy.installed g sid s.n (Sender.SimS.honestKeys (g.tables sid).main s.k)
    let msg := some (FS.Message.keys K)
    evalRuntime sid κ e (SenderRuntime.first sid s) ot g (zeroExtend ρ size) =
      PMF.pure (((msg,{s with phase := .checking ((post.tables sid).first K),fromReceiver := msg}),ot,post),
        zeroExtend ρ size) := by
  dsimp only
  unfold SenderRuntime.first
  rw [evalRuntime_bind,setupKeys_eval,PMF.pure_bind]
  dsimp only
  let K := firstFlight s.n
  let key := Sender.SimS.honestKeys (g.tables sid).main s.k
  have hi := evalRuntime_install sid κ e (K,firstPads s.n,key) ot g (zeroExtend ρ size)
  erw [evalRuntime_bind,hi,PMF.pure_bind]
  have h := installFresh_success g sid (.sender K (firstPads s.n) key) fresh unused
  have ok := congrArg Prod.fst h
  simp only at ok
  simp only [ok,ite_true]
  erw [evalRuntime_bind,evalRuntime_first,PMF.pure_bind]
  exact evalRuntime_pure _ _ _ _ _ _ _

theorem bind_eval (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (ot : BatchState P)
    (g : State P Sid) (ρ : OuterDevice W Ref) (p : P.Packet) :
    evalRuntime sid κ e (readBind sid p) ot g (zeroExtend ρ size) =
      PMF.pure (((g.tables sid).bind p,ot,g),zeroExtend ρ size) := by
  unfold SenderRuntime.readBind
  erw [evalRuntime_map,evalRuntime_read sid κ e .bind (code P.Packet p) ot g ρ,PMF.pure_map]
  dsimp only
  rw [ReceiverBasisRead.portAnswer_bind_decode]

omit [DecidableEq Sid] in
theorem simBind (sid : Sid) (p : P.Packet) :
    ProbOracleComp.simulate (interpret sid) (FS.KeyMemory.bindRead p) = readBind sid p := by
  unfold FS.KeyMemory.bindRead
  erw [ProbOracleComp.simulate_query]
  rfl

omit [DecidableEq Sid] in
theorem simChallenge (sid : Sid) (p : FS.Digests P) :
    ProbOracleComp.simulate (interpret sid) (FS.KeyMemory.challengeRead p) = readChallenge sid p := by
  unfold FS.KeyMemory.challengeRead
  erw [ProbOracleComp.simulate_query]
  rfl

variable [Nonempty P.OutSeed]

theorem draw_eval (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (ot : BatchState P)
    (g : State P Sid) (ρ : OuterDevice W Ref) (s : Memory P)
    (cfg : SimConfig P) (d : BitVec P.wb) (f : P.Flight4) :
    evalRuntime sid κ e (ProbOracleComp.simulate (interpret sid) (FS.SenderReads.drawQ
      (fun _ => none) cfg d (Function.curry s.k) f)) ot g (zeroExtend ρ size) =
      (FS.SenderReads.drawAt (privateState (g.tables sid) s) cfg d f).eval.map
        (fun r => ((r,ot,g),zeroExtend ρ size)) := by
  unfold FS.SenderReads.drawQ FS.SenderReads.drawAt
  simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample,ProbComp.eval_bind,PMF.map_bind]
  erw [evalRuntime_bind,evalRuntime_sample,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext ab
  dsimp only [Function.comp_apply]
  erw [evalRuntime_bind,evalRuntime_sample,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext b
  dsimp only [Function.comp_apply]
  erw [evalRuntime_bind,simBind,bind_eval,PMF.pure_bind]
  dsimp only
  erw [evalRuntime_bind,simChallenge,evalRuntime_challenge,PMF.pure_bind]
  dsimp only
  erw [evalRuntime_bind,data_eval,PMF.pure_bind]
  dsimp only [privateState]
  split
  · simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_pure,ProbOracleComp.simulate_sample,
      ProbComp.eval_bind,ProbComp.eval_pure,PMF.map_bind,PMF.pure_map]
    erw [evalRuntime_bind,evalRuntime_sample,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext u
    dsimp only [Function.comp_apply]
    exact evalRuntime_pure _ _ _ _ _ _ _
  · simp only [ProbOracleComp.simulate_pure,ProbComp.eval_pure,PMF.pure_map]
    exact evalRuntime_pure _ _ _ _ _ _ _

end EchoOT.BatchOT.Global.SenderActivations
