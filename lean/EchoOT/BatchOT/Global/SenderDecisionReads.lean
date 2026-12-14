import EchoOT.BatchOT.Global.SenderIdealHost
import EchoOT.BatchOT.Global.SenderSetupLaw

/-! # Exact private read values for the global corrupt-sender simulator -/
noncomputable section
namespace EchoOT.BatchOT.Global.SenderDecisionReads
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Programmable GlobalLayout CorruptSender
open SenderRuntime SenderIdealHost
variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref]
variable [Nonempty P.Table] [Nonempty P.Seed]
local notation "size" => addressBits P Sid + answerBits P

def model (T : FixedTables.Tables P) : Machine OracleSpec.empty (ROPorts P Empty) where
  State := Unit
  init := pure ()
  handle
    | .inl ⟨_,_,.unitary _⟩ => fun _ => pure ((),())
    | .inl ⟨_,_,.measure⟩ => fun _ => pure (0,())
    | .inr ⟨.mainRead a,_⟩ => fun _ => pure (T.main a,())
    | .inr ⟨.bindRead a,_⟩ => fun _ => pure (T.bind a,())
    | .inr ⟨.mainQuery,_⟩ => fun _ => pure ((),())
    | .inr ⟨.bindQuery,_⟩ => fun _ => pure ((),())

omit [Nonempty P.Table] [Nonempty P.Seed] in
theorem answers (T : FixedTables.Tables P) : AnswersReads (model T) T.main T.bind () :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

/-- Transfer a two-stage finite-read equation to the complete stateful ideal
execution, including the observer's entangled reference and the setup state. -/
theorem reads {α : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (ot : BatchState P)
    (g : State P Sid) (ρ : OuterDevice W Ref) (dflt : P.Table)
    (A : Finset P.Addr) (B : P.Table → Finset P.Addr) (f : P.Table → α) (y : α)
    (h : (model (g.tables sid)).runFrom (readEval dflt A B f) () = pure (y,())) :
    evalRuntime sid κ e (runReads sid (readEval dflt A B f)) ot g (zeroExtend ρ size) =
      PMF.pure ((y,ot,g),zeroExtend ρ size) := by
  rw [runReads_two]
  unfold readEval at h
  erw [Machine.runFrom_bind,runFrom_readSet (answers (g.tables sid)),pure_bind,
    Machine.runFrom_bind,runFrom_readSet (answers (g.tables sid)),pure_bind,Machine.runFrom_pure] at h
  injection h with v
  exact congrArg (fun z => PMF.pure ((z,ot,g),zeroExtend ρ size)) (congrArg Prod.fst v)

theorem setupKeys_eval (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (ot : BatchState P)
    (g : State P Sid) (ρ : OuterDevice W Ref) (k : P.Row × ZMod 2 → P.KeyCoins) :
    evalRuntime sid κ e (setupKeys sid k) ot g (zeroExtend ρ size) =
      PMF.pure ((Sender.SimS.honestKeys (g.tables sid).main k,ot,g),zeroExtend ρ size) := by
  apply reads
  apply runFrom_readEval (answers (g.tables sid))
  · intros; rfl
  · intro T' h₁ _
    funext i a
    exact congrArg (fun r => P.pubKey r (k (i,a))) (h₁ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

theorem data_eval (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (ot : BatchState P)
    (g : State P Sid) (ρ : OuterDevice W Ref) (cfg : SimConfig P) (seed : P.Seed)
    (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) (b : P.Row → ZMod 2) (ab : P.OutSeed) :
    evalRuntime sid κ e (ProbOracleComp.simulate (interpret sid)
      (FS.SenderReads.data (fun _ => none) cfg seed k f b ab)) ot g (zeroExtend ρ size) =
      PMF.pure ((decisionData cfg ((g.tables sid).main.viewAt f.1.1 seed) k f b ab,ot,g),zeroExtend ρ size) := by
  apply reads
  exact runFrom_readDecision (answers (g.tables sid)) _ cfg seed k f b ab

theorem payload_eval (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (ot : BatchState P)
    (g : State P Sid) (ρ : OuterDevice W Ref) (fin : Sender.SimFin P) (Y : P.Flight6) :
    evalRuntime sid κ e (ProbOracleComp.simulate (interpret sid)
      (FS.SenderReads.payloadQ (fun _ => none) fin Y)) ot g (zeroExtend ρ size) =
      PMF.pure ((simPairs ((g.tables sid).main.out Y.1) fin.D fin.ystar fin.u Y.2,ot,g),zeroExtend ρ size) := by
  apply reads
  exact SimSender.runFrom_readPairs (answers (g.tables sid)) fin Y

end EchoOT.BatchOT.Global.SenderDecisionReads
