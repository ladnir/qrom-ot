import EchoOT.BatchOT.Global.SenderRuntimeHybrid
import EchoOT.BatchOT.Global.ReceiverSessionLaw

/-! # The eager sender shadow and the target simulator's joint initial law

The observer receives the entire public oracle bank and the local simulator
memory together. This includes the correlations between the target's setup
rows, programmed values, and the private key coins.
-/
noncomputable section
namespace EchoOT.BatchOT.Global.SenderSetupLaw
open Cslib EchoOT.BatchOTq Compact Programmable GlobalLayout CorruptSender
open SenderRuntimeHybrid (Draw keys sample)
variable {P : Params} {Sid : Type} [DecidableEq Sid]

def attach (T : FixedTables.Tables P) (n : FirstNonce P) (k : P.Row × ZMod 2 → P.KeyCoins) :
    FS.SenderSim.Private P :=
  { T := FS.SenderSim.programmed n k T.main
    G := T.bind
    H := ⟨T.first,T.challenge⟩
    first := firstFlight n
    k := Function.curry k }

def tables (s : FS.SenderSim.Private P) : FixedTables.Tables P :=
  ⟨s.T,s.G,s.H.first,s.H.challenge⟩

/-- Reading the global setup rows gives exactly the same keys used in the
local switched-key simulator, including their dependence on those rows. -/
theorem installed (sid : Sid) (d : Draw P Sid) (n : FirstNonce P) :
    (SenderNonceEnergy.installed {tables := d.bank} sid n (keys sid d n)).tables =
      Function.update d.bank sid (tables (attach (d.bank sid) n d.k)) := by
  dsimp [SenderNonceEnergy.installed]
  rw [installFresh_success _ _ _ rfl rfl]
  simp [program,register,Batch.role,Batch.apply,tables,attach,FS.SenderSim.programmed,
    Compact.programFirst_eq_patch,keys]
  rfl

variable [Nonempty P.Table] [Nonempty P.Seed]

/-- The order of sampling the four target tables and the secret tape is
immaterial; the output is the complete private state of the native simulator. -/
theorem target (keyS : ProbComp P.KeyCoins) {O : Type} (f : FS.SenderSim.Private P → PMF O) :
    (ReceiverSessionLaw.single P).bind (fun t => (samplePi keyS).eval.bind fun k =>
      (Cslib.Probability.PMF.uniformOfFintype (FirstNonce P)).bind fun n => f (attach t n k)) =
    (FS.SenderSim.init keyS).eval.bind f := by
  simp only [ReceiverSessionLaw.single, FS.SenderSim.init, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure,PMF.pure_bind,PMF.bind_bind]
  conv_lhs => rw [PMF.bind_comm]
  conv_lhs => arg 2; ext G; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext G; arg 2; ext first; rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext G
  apply congrArg (PMF.bind _)
  funext first
  apply congrArg (PMF.bind _)
  funext challenge
  apply congrArg (PMF.bind _)
  funext main
  rw [PMF.bind_comm]
  rfl

variable [Session Sid]

/-- All foreign sessions retain their original law; the target may be drawn
by the local simulator and inserted in their bank. This statement allows
any subsequent quantum experiment as its continuation. -/
theorem joint (sid : Sid) (keyS : ProbComp P.KeyCoins) {O : Type}
    (f : (Sid → FixedTables.Tables P) → FS.SenderSim.Private P → PMF O) :
    (sample (Sid := Sid) keyS).eval.bind (fun d =>
      (Cslib.Probability.PMF.uniformOfFintype (FirstNonce P)).bind fun n =>
        f (SenderNonceEnergy.installed {tables := d.bank} sid n (keys sid d n)).tables
          (attach (d.bank sid) n d.k)) =
    (independentTables P Sid).eval.bind fun base => (FS.SenderSim.init keyS).eval.bind fun s =>
      f (Function.update base sid (tables s)) s := by
  simp only [sample,ProbComp.eval_bind,ProbComp.eval_pure,PMF.bind_bind,PMF.pure_bind,installed]
  rw [ReceiverSessionLaw.resample sid]
  apply congrArg (PMF.bind _)
  funext base
  simp only [Function.update_self,Function.update_idem]
  exact target keyS (fun s => f (Function.update base sid (tables s)) s)

end EchoOT.BatchOT.Global.SenderSetupLaw
