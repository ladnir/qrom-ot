import QromOT.Global.Authenticated.Honest.Real
import QromOT.Global.Authenticated.Receiver.ReplayMatch

/-! # Foreign-write replay coupling for the native real OT endpoint -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace QromOT.BatchOT.Global.AuthenticatedReal

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedLayout AuthReceiverReplay AuthReceiverReplayMatch
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]

abbrev ReplayCommand (P : Params) := (Fin 2 × BatchInput P) ⊕ AuthenticatedReceiver.Control P
abbrev ReplayReply (P : Params) := execSpec 2 (BatchInput P) (OTOutput P.Output)
  (AuthenticatedReceiver.Control P) (AuthenticatedReceiver.Return P)

abbrev RealState (P : Params) (Sid : Type) := FS.State P × (Sid → FixedTables.Tables P)

/-- The replay bank has the old target tables and the original foreign tables. -/
def replayBank (sid : Sid) (s : RealState P Sid) : Bank P Sid :=
  ⟨readTables (Function.update s.2 sid (FixedTables.ofState s.1)), ProgrammableRO.empty⟩

omit [DecidableEq Sid] in
/-- Replay never changes the target answer, so agreement there is equality of
the typed table cells. -/
theorem agrees_targetCell (sid : Sid) (d : Cache P Sid) (b g : Bank P Sid)
    (h : agrees sid d b g) (x : Key P) :
    b.lookup (sid,x) = g.lookup (sid,x) := by
  let u := encodeAddress sid x
  have hu : decodeAddress (P := P) u = some (sid,x) := decodeAddress_encode sid x
  have e := congrFun h.2 u
  rw [answer_target _ h.1 _ (by simp [hu])] at e
  have he (v : Bank P Sid) : bankAnswer v u = encodeAnswer (Sid := Sid) x (v.lookup (sid,x)) :=
    Quantum.ProgrammableRO.State.answer_some _ v hu
  rw [he b, he g] at e
  exact (encodeAnswer (Sid := Sid) x).injective e

omit [DecidableEq Sid] in
theorem agrees_targetTable (sid : Sid) (d : Cache P Sid) (b g : Bank P Sid)
    (h : agrees sid d b g) :
    unpack b.lookup sid = unpack g.lookup sid := by
  unfold unpack
  congr 1 <;> funext x
  · exact agrees_targetCell sid d b g h ⟨.main,x⟩
  · exact agrees_targetCell sid d b g h ⟨.bind,x⟩
  · exact agrees_targetCell sid d b g h ⟨.first,x⟩
  · exact agrees_targetCell sid d b g h ⟨.challenge,x⟩

omit [Session Sid] in
private theorem replayBank_target (sid : Sid) (s : RealState P Sid) :
    unpack (replayBank sid s).lookup sid = FixedTables.ofState s.1 := by
  change unpack (readTables _) sid = _
  simp

/-- The old real reply and state transition before any replay bookkeeping. -/
def oldTransition (C : Finset (Fin 2)) :
    (j : ReplayCommand P) → FS.State P → ReplayReply P j × FS.State P
  | .inl (i,x),s => FS.party C i x s
  | .inr (.inl _),s => (.inl none,s)
  | .inr (.inr q),s => Prod.map Sum.inr id (OTReal.localStep C q s)

private theorem oldTransition_tables (C : Finset (Fin 2)) (j : ReplayCommand P) (s : FS.State P) :
    FixedTables.ofState (oldTransition C j s).2 = FixedTables.ofState s := by
  rcases j with ⟨i,x⟩ | (_ | q)
  · exact FixedTables.party_tables C i x s
  · rfl
  · apply FixedTables.network_tables C (OTReal.toFS q).native
    rw [OTReal.localStep_eq]
    change OTReal.localStep C q s ∈ OracleComp.support (pure (OTReal.localStep C q s))
    simp

def realOldStep (C : Finset (Fin 2)) :
    (j : ReplayCommand P) → RealState P Sid → PMF (ReplayReply P j × RealState P Sid)
  | j,(s,b) => let (v,s') := oldTransition C j s; PMF.pure (v,s',b)

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The native real classical handler, after removing scratch restored by
the checked read implementation. -/
def realNativeStep (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) :
    (j : ReplayCommand P) → LocalState sid encS keyS k C × Bank P Sid →
      PMF (ReplayReply P j × LocalState sid encS keyS k C × Bank P Sid)
  | .inl (i,x),(u,g) =>
    let r := partyKernel sid encS keyS k C i x u
    PMF.pure (r.1,r.2,g)
  | .inr (.inl _),(u,g) => PMF.pure (Sum.inl none,u,g)
  | .inr (.inr q),(u,g) => (scheduleKernel sid encS keyS k C (unpack g.lookup sid) q u).map
    (fun (v,u') => (Sum.inr v,u',g))

/-- All real OT cases have the same classical steps inside the foreign-write
replay. The joint step preserves the full table of each execution. -/
def realCoupling (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) :
    ClassicalCoupling (R := ReplayReply P) sid (replayBank (P := P) sid)
      (realOldStep (Sid := Sid) C) (realNativeStep sid encS keyS k C)
      (fun s u => u = represent sid encS keyS k C s.1) where
  joint j s _ g :=
    let r := oldTransition C j s.1
    PMF.pure (r.1, (r.2,s.2), represent sid encS keyS k C r.2, g)
  old := by
    intro j s u g d hi hg
    rw [PMF.pure_map]
    rcases s with ⟨s,b⟩
    rfl
  native := by
    intro j s u g d hi hg
    rw [PMF.pure_map]
    subst u
    rcases s with ⟨s,b⟩
    rcases j with ⟨i,x⟩ | (_ | q)
    · simp only [realNativeStep, oldTransition, partyKernel_represent]
      rfl
    · rfl
    · have ht := agrees_targetTable sid d (replayBank sid (s,b)) g hg
      rw [replayBank_target] at ht
      simp only [realNativeStep, ← ht, scheduleKernel_represent, PMF.pure_map, oldTransition]
      rfl
  preserve := by
    intro j s u g d hi hg r s' u' g' hr
    rw [PMF.mem_support_pure_iff] at hr
    rcases s with ⟨s,b⟩
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hr
    have hp : replayBank sid ((oldTransition C j s).2,b) = replayBank sid (s,b) := by
      simp [replayBank, oldTransition_tables]
    refine ⟨rfl, ?_, fun _ _ _ => rfl, ?_⟩
    · rw [hp]
      exact fun _ _ _ => rfl
    · rw [hp]
      exact agrees_targetCell sid d _ _ hg

end QromOT.BatchOT.Global.AuthenticatedReal
