import QromOT.Global.Authenticated.Sender.Trace
import QromOT.Global.Authenticated.Receiver.ReplayCaller
import QromOT.Global.Authenticated.Honest.Replay

/-! Replay for the corrupt-sender ideal endpoint, preserving the legacy
single-install invariant and the native effective table. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.AuthSender

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CorruptSender AuthenticatedLayout
open AuthReceiverReplay (Bank Cache agrees)
open AuthReceiverReplayMatch (ClassicalCoupling)
open AuthReceiverReplayCaller (Command LegacyCommand LegacyR LocalR liftStep)
open SenderRuntime (Memory)
open SenderSchedule (before schedule Result)
open ReceiverRuntime (Schedule)
open AuthenticatedReal (agrees_targetCell agrees_targetTable)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid] [Nonempty P.OutSeed]
abbrev Local (P : Params) := Memory P × BatchState P
abbrev OldState (P : Params) (Sid : Type) := Local P × Programmable.State P Sid

def replayBank (x : OldState P Sid) : Bank P Sid :=
  ⟨readTables x.2.tables, ProgrammableRO.empty⟩

def Invariant (s : Sid) (old : OldState P Sid) (native : Local P) : Prop :=
  old.1 = native ∧ (before old.1.1 = true → old.2.registered s = none ∧ old.2.spent s = false)

def historicalSetup (s : Sid) (q : Schedule P) (m : Memory P)
    (g : Programmable.State P Sid) : Programmable.State P Sid :=
  if requests m q = 1 then
    let f := firstFlight m.n
    let keys := Sender.SimS.honestKeys (g.tables s).main m.k
    (Programmable.installFresh g s (.sender f (firstPads m.n) keys)).2
  else g

def historicalStep (s : Sid) (cfg : SimConfig P) :
    (j : LegacyCommand P) → OldState P Sid → PMF (LegacyR P j × OldState P Sid)
  | .inl (i,x), ((m,ot),g) =>
    let r := if i = 0 then (none,ot) else inputStep i x ot
    PMF.pure (r.1, ((m,r.2),g))
  | .inr q, ((m,ot),g) =>
    let post := historicalSetup s q m g
    (schedule cfg (post.tables s) m ot q).eval.map fun ((v,m'),ot') =>
      (v, ((m',ot'),post))

def nativeStep (s : Sid) (cfg : SimConfig P) :
    (j : Command P) → Local P × Bank P Sid → PMF (LocalR P j × Local P × Bank P Sid)
  | .inl (i,x), ((m,ot),g) =>
    let r := if i = 0 then (none,ot) else inputStep i x ot
    PMF.pure (r.1, (m,r.2), g)
  | .inr (.inl _), (u,g) => PMF.pure (.inl none, u,g)
  | .inr (.inr q), ((m,ot),g) =>
    (kernel s cfg q m ot g).map fun ((v,m'),ot',g') => (.inr v, (m',ot'),g')

omit [Session Sid] [DecidableEq Sid] [Nonempty P.OutSeed] in
private theorem replayBank_lookup (x : OldState P Sid) :
    (replayBank x).lookup = readTables x.2.tables := rfl

omit [Session Sid] [Nonempty P.OutSeed] in
private theorem historical_foreign (s : Sid) (q : Schedule P) (m : Memory P)
    (g : Programmable.State P Sid) (ready : before m = true → g.registered s = none ∧ g.spent s = false)
    (i : Sid) (hi : i ≠ s) : (historicalSetup s q m g).tables i = g.tables i := by
  unfold historicalSetup
  split
  · rename_i hw
    have hb : before m = true := by
      cases h : before m <;> simp [requests, h] at hw ⊢
    obtain ⟨hf, hu⟩ := ready hb
    dsimp only
    rw [Programmable.installFresh_success _ _ _ hf hu]
    simp [Programmable.program, Programmable.register, Programmable.Batch.role, hf, hu, hi]
  · rfl

omit [Session Sid] [Nonempty P.OutSeed] in
private theorem native_foreign (s : Sid) (q : Schedule P) (m : Memory P) (g : Bank P Sid)
    (i : Sid) (x : Key P) (hi : i ≠ s) : (nextSetup s q m g).lookup (i,x) = g.lookup (i,x) := by
  unfold nextSetup
  split
  · rw [Quantum.ProgrammableRO.State.lookup_program, ite_eq_right hi]
  · rfl

omit [Nonempty P.OutSeed] in
private theorem target_after (s : Sid) (q : Schedule P) (m : Memory P) (ot : BatchState P)
    (g : Programmable.State P Sid) (u : Bank P Sid) (d : Cache P Sid)
    (ready : before m = true → g.registered s = none ∧ g.spent s = false)
    (h : agrees s d (replayBank ((m,ot),g)) u) (x : Key P) :
    readTables (historicalSetup s q m g).tables (s,x) = (nextSetup s q m u).lookup (s,x) := by
  have hold := agrees_targetCell s d (replayBank ((m,ot),g)) u h
  have ht := agrees_targetTable s d (replayBank ((m,ot),g)) u h
  rw [replayBank_lookup, unpack_read] at ht
  by_cases hw : requests m q = 1
  · have hb : before m = true := by
      cases e : before m <;> simp [requests, e] at hw ⊢
    obtain ⟨hf, hu⟩ := ready hb
    simp only [historicalSetup, nextSetup, hw, ite_true, ← ht]
    let live : Programmable.State P Sid := {g with tables := unpack u.lookup}
    let f := firstFlight m.n
    let z := firstPads m.n
    let K := Sender.SimS.honestKeys (g.tables s).main m.k
    let req := Programmable.Batch.sender f z K
    have ha := (program_agrees s f z K live u (read_unpack _).symm hf hu).2
    rw [congrFun ha (s,x)]
    rw [Programmable.installFresh_success g s req hf hu,
      Programmable.installFresh_success live s req hf hu]
    have hlookup : (g.tables s) = live.tables s := ht
    have hfl : live.registered s = none := hf
    have hul : live.spent s = false := hu
    simp only [Programmable.program, Programmable.register, Programmable.Batch.role, req, hf, hfl]
    rcases x with ⟨dom, x⟩
    cases dom <;> simp [readTables, hu, hul, hlookup]
  · simpa only [historicalSetup, nextSetup, hw, ite_false] using (show readTables g.tables (s,x) = _ from hold x)

omit [Nonempty P.OutSeed] in
private theorem table_after (s : Sid) (q : Schedule P) (m : Memory P) (ot : BatchState P)
    (g : Programmable.State P Sid) (u : Bank P Sid) (d : Cache P Sid)
    (ready : before m = true → g.registered s = none ∧ g.spent s = false)
    (h : agrees s d (replayBank ((m,ot),g)) u) :
    (historicalSetup s q m g).tables s = unpack (nextSetup s q m u).lookup s := by
  have he : unpack (readTables (historicalSetup s q m g).tables) s =
      unpack (nextSetup s q m u).lookup s := by
    unfold unpack
    congr 1 <;> funext x
    · exact target_after s q m ot g u d ready h ⟨.main,x⟩
    · exact target_after s q m ot g u d ready h ⟨.bind,x⟩
    · exact target_after s q m ot g u d ready h ⟨.first,x⟩
    · exact target_after s q m ot g u d ready h ⟨.challenge,x⟩
  simpa only [unpack_read] using he

omit [Session Sid] in
theorem ready_after (s : Sid) (cfg : SimConfig P) (t : FixedTables.Tables P)
    (m : Memory P) (ot : BatchState P) (q : Schedule P) (g : Programmable.State P Sid)
    (ready : before m = true → g.registered s = none ∧ g.spent s = false)
    (r : Result P) (hr : r ∈ (schedule cfg t m ot q).eval.support)
    (hb : before r.1.2 = true) :
    (historicalSetup s q m g).registered s = none ∧ (historicalSetup s q m g).spent s = false := by
  have hh := (SenderSchedule.schedule_tape cfg t m ot q r hr).2.2
  rw [hb] at hh
  symm at hh
  have hp : before m = true := (Bool.and_eq_true_iff.mp hh).1
  have hn : SenderRuntimeHybrid.trigger q = false := by
    have ht := (Bool.and_eq_true_iff.mp hh).2
    cases ht' : SenderRuntimeHybrid.trigger q <;> simp [ht'] at ht ⊢
  simp [historicalSetup, requests, hn, ready hp]

/-- A common sample of the historical scheduler gives the native reply and
next memory. Foreign writes are already represented in the live bank. -/
def idealCoupling (s : Sid) (cfg : SimConfig P) :
    ClassicalCoupling (R := LocalR P) s (replayBank (P := P) (Sid := Sid))
      (liftStep (historicalStep s cfg)) (nativeStep s cfg) (Invariant s) where
  joint j old u g :=
    match j with
    | .inl (i,x) =>
      let r := if i = 0 then (none,old.1.2) else inputStep i x old.1.2
      PMF.pure (r.1, ((old.1.1,r.2),old.2), (u.1,r.2),g)
    | .inr (.inl _) => PMF.pure (.inl none,old,u,g)
    | .inr (.inr q) =>
      let post := historicalSetup s q old.1.1 old.2
      (schedule cfg (post.tables s) old.1.1 old.1.2 q).eval.map fun ((v,m'),ot') =>
        (.inr v, ((m',ot'),post), (m',ot'), nextSetup s q u.1 g)
  old := by
    intro j old u g d hi hg
    rcases old with ⟨⟨m,ot⟩,b⟩
    rcases j with ⟨i,x⟩ | (_ | q)
    · rw [PMF.pure_map]; rfl
    · rw [PMF.pure_map]; rfl
    · simp only [liftStep, historicalStep, PMF.map_comp]
      rfl
  native := by
    intro j old u g d hi hg
    rcases old with ⟨⟨m,ot⟩,b⟩
    obtain ⟨rfl,ready⟩ := hi
    rcases j with ⟨i,x⟩ | (_ | q)
    · rw [PMF.pure_map]; rfl
    · rw [PMF.pure_map]; rfl
    · simp only [nativeStep, kernel_eq_schedule, ← table_after s q m ot b g d ready hg,
        PMF.map_comp]
      rfl
  preserve := by
    intro j old u g d hi hg r old' u' g' hm
    rcases old with ⟨⟨m,ot⟩,b⟩
    obtain ⟨rfl,ready⟩ := hi
    have hold := agrees_targetCell s d (replayBank ((m,ot),b)) g hg
    rcases j with ⟨i,x⟩ | (_ | q)
    · rw [PMF.mem_support_pure_iff] at hm
      cases hm
      exact ⟨⟨rfl,ready⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, hold⟩
    · rw [PMF.mem_support_pure_iff] at hm
      cases hm
      exact ⟨⟨rfl,ready⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, hold⟩
    · obtain ⟨⟨⟨v,m'⟩,ot'⟩,hr,he⟩ := (PMF.mem_support_map_iff ..).mp hm
      cases he
      refine ⟨⟨rfl, ready_after s cfg _ m ot q b ready ((v,m'),ot') hr⟩, ?_, ?_, ?_⟩
      · intro i x hi
        rw [replayBank_lookup, replayBank_lookup]
        have ht := historical_foreign s q m b ready i hi
        rcases x with ⟨dom,x⟩
        cases dom <;> simp [readTables, ht]
      · exact fun i x hi => native_foreign s q m g i x hi
      · exact target_after s q m ot b g d ready hg


variable [Nonempty P.Table] [Nonempty P.Seed]

private theorem handle_party (s : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (k : ℕ)
    (i : Fin 2) (x : BatchInput P) (m : Memory P) (ot : BatchState P) (g : Bank P Sid) :
    (((stock s keyS cfg k).handle (.inl (.inl (i,x)))).run ((m,ot),g)) =
      let r := if i = 0 then (none,ot) else inputStep i x ot
      pure (r.1, ((m,r.2),g)) := by
  fin_cases i <;> rfl

private theorem handle_routed_input (s : Sid) (keyS : ProbComp P.KeyCoins)
    (cfg : SimConfig P) (k : ℕ) (i : Fin 2) (x : BatchInput P)
    (m : Memory P) (ot : BatchState P) (g : Bank P Sid) :
    (((stock s keyS cfg k).handle (.inl (.inr (.inl (i,x))))).run ((m,ot),g)) =
      pure (.inl none, ((m,ot),g)) := rfl

theorem closedClassical {V Ref : Type} [Wires V] [Fintype Ref] [DecidableEq Ref]
    (s : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (k : ℕ)
    (j : Command P) (e : AuthReceiverReplayCaller.LocalL P k j ↪ V)
    (m : Memory P) (ot : BatchState P) (g : Bank P Sid)
    (ρ : DeviceState (Wires.card V) Ref Unit) :
    let size := GlobalLayout.addressBits P Sid + GlobalLayout.answerBits P
    (stock s keyS cfg k).closedCall V Ref (.inr ⟨.inl j,e⟩) (((m,ot),g),zeroExtend ρ size) =
      (nativeStep s cfg j ((m,ot),g)).map (fun (v,u,g') => (v,(u,g'),zeroExtend ρ size)) := by
  dsimp only
  rcases j with ⟨i,x⟩ | (⟨i,x⟩ | q)
  · erw [QMachine.closedCall_inr, handle_party, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [nativeStep, PMF.pure_map]
  · erw [QMachine.closedCall_inr, handle_routed_input, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [nativeStep, PMF.pure_map]
  · simp only [nativeStep, PMF.map_comp]
    exact closedSchedule s keyS cfg k q e m ot g ρ

def replayInit (keyS : ProbComp P.KeyCoins) : ProbComp (OldState P Sid) := do
  let b ← Programmable.independentTables P Sid
  let n ← ProbComp.uniform (FirstNonce P)
  let k ← samplePi keyS
  return (({n,k},{}),{tables := b})

theorem stockInit_replay (s : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (k : ℕ) :
    (stock s keyS cfg k).init.eval = (replayInit (Sid := Sid) keyS).eval.map fun x =>
      (x.1,replayBank x) := by
  erw [qgExecMachine_init]
  change ((do
      let g ← (nativeSetup P Sid k).init
      let ot ← pure ({} : BatchState P)
      let m ← ((SenderRuntime.simulator s keyS cfg).machine k {0}).init
      pure ((m,ot),g)) : ProbComp _).eval = _
  rw [ProbComp.eval_bind, native_init]
  simp only [replayInit, SenderRuntime.simulator, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_map, PMF.map_bind, PMF.pure_bind, PMF.pure_map, PMF.bind_bind, Function.comp_def]
  rfl


end QromOT.BatchOT.Global.AuthSender
