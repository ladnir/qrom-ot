import QromOT.Global.Authenticated.Honest.Flat
import QromOT.Global.Authenticated.Honest.Replay

/-! # Foreign-write replay coupling for the native passive simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace QromOT.BatchOT.Global.AuthenticatedHonest

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact Receiver.Rows AuthenticatedLayout AuthReceiverReplay AuthReceiverReplayMatch
open AuthenticatedReal (ReplayCommand ReplayReply agrees_targetCell agrees_targetTable)
open PassiveRuntime (Active Memory)
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]

abbrev OldState (P : Params) (Sid : Type) := (Active P × BatchState P) × (Sid → FixedTables.Tables P)

def passiveBank (s : OldState P Sid) : Bank P Sid :=
  ⟨readTables s.2, ProgrammableRO.empty⟩

omit [Session Sid] [DecidableEq Sid] in
private theorem passiveBank_target (sid : Sid) (s : OldState P Sid) :
    unpack (passiveBank s).lookup sid = s.2 sid := by
  change unpack (readTables _) sid = _
  rw [unpack_read]

/-- The passive schedule with a prepared transcript and original ideal OT state. -/
def oldStep : (j : ReplayCommand P) → OldState P Sid → PMF (ReplayReply P j × OldState P Sid)
  | .inl (i,x),((a,f),b) =>
    let r := inputStep i x f
    PMF.pure (r.1, ((a,r.2),b))
  | .inr (.inl _),s => PMF.pure (.inl none,s)
  | .inr (.inr q),((a,f),b) =>
    (PassiveFlat.classical q a f).eval.map fun (v,a',f') => (.inr v, ((a',f'),b))

/-- The schedule kernel of the actual native simulator after restoring scratch. -/
def nativeStep (sid : Sid) (H : RowHiding P) :
    (j : ReplayCommand P) → (Memory H × BatchState P) × Bank P Sid →
      PMF (ReplayReply P j × (Memory H × BatchState P) × Bank P Sid)
  | .inl (i,x),((m,f),g) =>
    let r := inputStep i x f
    PMF.pure (r.1, (m,r.2), g)
  | .inr (.inl _),(u,g) => PMF.pure (.inl none,u,g)
  | .inr (.inr q),((m,f),g) =>
    (PassiveFlat.classical q (PassiveFlat.prepare H (unpack g.lookup sid) m) f).eval.map
      fun (v,a',f') => (.inr v, (Memory.active a',f'), g)

def passiveInvariant (sid : Sid) (H : RowHiding P)
    (s : OldState P Sid) (u : Memory H × BatchState P) : Prop :=
  s.1 = (PassiveFlat.prepare H (s.2 sid) u.1, u.2)

/-- The prepared passive transcript and the actual on-demand one agree in
every activation while external writes are replayed on the live foreign cache. -/
def idealCoupling (sid : Sid) (H : RowHiding P) :
    ClassicalCoupling (R := ReplayReply P) sid (passiveBank (P := P) (Sid := Sid))
      oldStep (nativeStep sid H) (passiveInvariant sid H) where
  joint j s u g :=
    match j with
    | .inl (i,x) =>
      let r := inputStep i x s.1.2
      PMF.pure (r.1, ((s.1.1,r.2),s.2), (u.1,r.2),g)
    | .inr (.inl _) => PMF.pure (.inl none,s,u,g)
    | .inr (.inr q) =>
      (PassiveFlat.classical q s.1.1 s.1.2).eval.map fun (v,a',f') =>
        (.inr v, ((a',f'),s.2), (Memory.active a',f'), g)
  old := by
    intro j s u g d hi hg
    rcases s with ⟨⟨a,f⟩,b⟩
    rcases j with ⟨i,x⟩ | (_ | q)
    · rw [PMF.pure_map]; rfl
    · rw [PMF.pure_map]; rfl
    · rw [PMF.map_comp]; rfl
  native := by
    intro j s u g d hi hg
    rcases s with ⟨⟨a,f⟩,b⟩
    rcases u with ⟨m,f'⟩
    simp only [passiveInvariant, Prod.mk.injEq] at hi
    obtain ⟨rfl,rfl⟩ := hi
    rcases j with ⟨i,x⟩ | (_ | q)
    · rw [PMF.pure_map]; rfl
    · rw [PMF.pure_map]; rfl
    · have ht := agrees_targetTable sid d (passiveBank ((_,_),b)) g hg
      rw [passiveBank_target] at ht
      simp only [nativeStep, ← ht, PMF.map_comp]
      rfl
  preserve := by
    intro j s u g d hi hg v s' u' g' hmem
    rcases s with ⟨⟨a,f⟩,b⟩
    rcases u with ⟨m,f'⟩
    simp only [passiveInvariant, Prod.mk.injEq] at hi
    obtain ⟨rfl,rfl⟩ := hi
    have ht := agrees_targetCell sid d (passiveBank ((_,_),b)) g hg
    rcases j with ⟨i,x⟩ | (_ | q)
    · rw [PMF.mem_support_pure_iff] at hmem
      cases hmem
      exact ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ht⟩
    · rw [PMF.mem_support_pure_iff] at hmem
      cases hmem
      exact ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ht⟩
    · obtain ⟨⟨v',a',f'⟩,_,he⟩ := (PMF.mem_support_map_iff ..).mp hmem
      cases he
      exact ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ht⟩

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The old and native passive endpoints use the same initial global baseline
and the same private transcript coins. -/
def replayInit (encS : ProbComp P.EncCoins) (H : RowHiding P) :
    ProbComp (PassiveCoins H × (Sid → FixedTables.Tables P)) := do
  let b ← Programmable.independentTables P Sid
  let c ← passiveCoins encS H
  return (c,b)

def oldInitial (sid : Sid) (H : RowHiding P)
    (s : PassiveCoins H × (Sid → FixedTables.Tables P)) : OldState P Sid :=
  ((PassiveFlat.prepare H (s.2 sid) (Memory.fresh s.1),{}),s.2)

omit [Session Sid] [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
/-- The initial prepared and lazy transcript states agree. -/
theorem initial_invariant (sid : Sid) (H : RowHiding P)
    (s : PassiveCoins H × (Sid → FixedTables.Tables P)) :
    passiveInvariant sid H (oldInitial sid H s) (Memory.fresh s.1,{}) := rfl

theorem stockInit_replay (sid : Sid) (encS : ProbComp P.EncCoins) (H : RowHiding P) (k : ℕ) :
    (stock sid encS H k).init.eval =
      (replayInit (Sid := Sid) encS H).eval.map fun s =>
        ((Memory.fresh s.1, ({} : BatchState P)), passiveBank (oldInitial sid H s)) := by
  rw [stockInit, native_init]
  simp only [replayInit, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map,
    PMF.map_bind, PMF.pure_map]
  rfl

end QromOT.BatchOT.Global.AuthenticatedHonest
