import QromOT.Efficiency.Reduction.Tape
import QromOT.Efficiency.Execution.ReplayEval
import CslibFrontier.Crypto.Protocols.UC.Machine.Execution

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOT.FS.Seeded
open AuthenticatedLayout AuthReceiverReplay
open AuthReceiverReplayCaller (LocalL LocalR narrow narrowCall)
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Caller)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)

set_option backward.isDefEq.respectTransparency false

variable {P : Params} {Sid W O : Type} [Session Sid] [DecidableEq Sid]

private noncomputable def publicTranslate (t : Sid) (bank : Sid → FixedTables.Tables P) (k : ℕ)
    (q : _) : ProbOracleComp (ReceiverWide.Target P (ReceiverWide.Register P W))
      (Ports P Sid W (LocalL P k) (LocalR P) q) :=
  ReceiverPublicCaller.caller t bank (narrowCall k q)

private theorem publicTranslate_program (t : Sid) (bank : Sid → FixedTables.Tables P) (k : ℕ)
    {α : Type} (Y : ProbOracleComp (Ports P Sid W (LocalL P k) (LocalR P)) α) :
    ProbOracleComp.simulate (publicTranslate t bank k) Y =
      ReceiverPublicCaller.caller t bank (narrow k Y) := by
  simp only [ReceiverPublicCaller.caller, ReceiverWide.compile, ReceiverPublicCaller.relabel, narrow,
    ProbOracleComp.simulate_simulate]
  congr 1
  funext q
  simp only [publicTranslate, ReceiverPublicCaller.caller, ReceiverWide.compile,
    ReceiverPublicCaller.relabel, ProbOracleComp.simulate_simulate]

/-- The tape supplies a fixed foreign bank for the wide router. An old public
operation is handled by the exact target kernel after that routing step. -/
noncomputable def fixedPublicMachine (K : ForeignSeed.TargetMachine P O)
    (t : Sid) (bank : Sid → FixedTables.Tables P) (k : ℕ) :
    Machine (ClosedPorts (ReceiverWide.Register P W ⊕ O)) (Ports P Sid W (LocalL P k) (LocalR P)) where
  State := K.State
  init := K.init
  handle q x := (K.host (ReceiverWide.Register P W)).runFrom (publicTranslate t bank k q) x

private theorem fixedPublic_link (K : ForeignSeed.TargetMachine P O)
    (t : Sid) (bank : Sid → FixedTables.Tables P) (k : ℕ) {α : Type}
    (Y : ProbOracleComp (Ports P Sid W (LocalL P k) (LocalR P)) α) :
    (fixedPublicMachine K t bank k).link Y =
      (K.host _).link (ReceiverPublicCaller.caller t bank (narrow k Y)) := by
  rw [← publicTranslate_program]
  have h := Machine.link_simulate_left (K.host (ReceiverWide.Register P W))
    (fixedPublicMachine K t bank k) id (publicTranslate t bank k)
    (fun q => ProbOracleComp.query q) (by simp [fixedPublicMachine, QMachine.host])
    (fun q x => by
      simp only [ProbOracleComp.simulate_query_self, Prod.map_id, id_map]
      rfl) Y
  simpa only [ProbOracleComp.simulate_query_self] using h.symm

/-- Typed stamped state machine. Its state holds the sparse replay cache and the
classical state of the target kernel. Adaptive writes run through the same
replay handler as in the fixed-tape experiment. -/
noncomputable def stampedMachine (K : ForeignSeed.TargetMachine P O)
    (t : Sid) (bank : Sid → FixedTables.Tables P) (k : ℕ) :
    Machine (ClosedPorts (ReceiverWide.Register P (W ⊕ Scratch P Sid) ⊕ O))
      (WidePorts P Sid W (LocalL P k) (LocalR P)) :=
  ((AuthReceiverReplay.machine (L := LocalL P k) (R := LocalR P) t).host W).comp
    (fixedPublicMachine K t bank k)

theorem stampedMachine_link (K : ForeignSeed.TargetMachine P O)
    (t : Sid) (bank : Sid → FixedTables.Tables P) (k : ℕ) {α : Type}
    (Y : ProbOracleComp (WidePorts P Sid W (LocalL P k) (LocalR P)) α) :
    (stampedMachine K t bank k).link Y =
      (K.host _).link (ReceiverPublicCaller.caller t bank
        (narrow k (((AuthReceiverReplay.machine (L := LocalL P k) (R := LocalR P) t).host W).link Y))) := by
  rw [stampedMachine, Machine.link_comp, fixedPublic_link]

private theorem sender_link {α : Type}
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty (CutLend P) (CutReply P))
    (Y : ProbOracleComp (ReceiverWide.Target P W) α) :
    ((M.routeCorrupt {0}).host W).link Y =
      (M.host W).link (ProbOracleComp.simulate senderCall Y) := by
  unfold Machine.link
  congr 1
  funext st
  exact congrArg (fun p => Prod.fst <$> p) (CertifiedSender.senderProgram M Y st)

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  {AQ AR : Type} {LA : ℕ → AQ → Type} {s : ℕ}
open CertifiedHash AuthenticatedAbsorb
open AuthReceiverReplayCaller (ScopedCaller environment)

variable (sidCode : Sid ↪ BitString s) (C : Codecs P)
  (sid : Sid) (keyS : ProbComp P.KeyCoins) (B Q : ℕ) (t : SenderTape sidCode C B Q)
  (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
  (Z : ScopedCaller P sid {0} AQ AR LA)

/-- Start from the actual stamped joint caller. The ordinary replay machine owns
the cache, while the fixed-tape public backend owns the target kernel state. -/
noncomputable def senderStampedTapeTest :
    QEnvironmentOn (Sender.KeyGame P keyS).L (Sender.KeyGame P keyS).spec :=
  { senderTapeTest sidCode C sid keyS B Q t A Z with
    prog := fun k z =>
      let seeds := senderTapeEquiv sidCode C B Q t
      let bank := unpack (ForeignSeed.table (foreign sidCode C) seeds.2)
      readChallenge fun ch =>
        (stampedMachine ((fixedKernel keyS (target C) B seeds.1 ch).routeCorrupt {0})
          sid bank k).link (joint A {0} Z k z) }

set_option maxHeartbeats 1200000 in
theorem senderStampedTapeTest_prog (k : ℕ) (z : List Bool) :
    senderStampedTapeTest sidCode C sid keyS B Q t A Z k z =
      senderTapeTest sidCode C sid keyS B Q t A Z k z := by
  let seeds := senderTapeEquiv sidCode C B Q t
  let bank := unpack (ForeignSeed.table (foreign sidCode C) seeds.2)
  change readChallenge (fun ch =>
    (stampedMachine ((fixedKernel keyS (target C) B seeds.1 ch).routeCorrupt {0})
      sid bank k).link (joint A {0} Z k z)) =
    senderProgram sid keyS (target C) (foreign sidCode C) B Q seeds.1 seeds.2
      (environment sid {0} A Z k z)
  unfold senderProgram
  apply congrArg readChallenge
  funext ch
  rw [stampedMachine_link, sender_link]
  rfl

/-- The stamped program and fixed test have the same law on each vector
challenge and the same initialization, including all adaptive writes. -/
theorem senderStampedTapeTest_readOnly (k : ℕ) (z : List Bool)
    (ch : CorruptSender.Lattice.Challenge P) :
    readOnlyTest (senderStampedTapeTest sidCode C sid keyS B Q t A Z) k z ch =
      readOnlyTest (senderTapeTest sidCode C sid keyS B Q t A Z) k z ch := by
  unfold readOnlyTest
  rw [senderStampedTapeTest_prog]
  rfl

end QromOT.BatchOT.Global.CertifiedFixed
