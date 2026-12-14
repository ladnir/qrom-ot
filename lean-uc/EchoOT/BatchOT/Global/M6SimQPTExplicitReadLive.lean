import EchoOT.BatchOT.Global.M6SimQPTExplicitReceiver
import EchoOT.BatchOT.Global.AuthHonestExecution
import EchoOT.BatchOT.Global.AuthenticatedForwardHost

/-! # Explicit defaults are never read by a live authenticated basis query -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact AuthenticatedLayout GlobalLayout
open ReceiverPhysicalTrigger (StockReg Size scratch run_closedRead_stock)
open ReceiverBasisRead
open AuthenticatedForward (SetupState)
open SessionRouting Programmable

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid] {W Ref : Type}
  [Nonempty P.Table] [Nonempty P.Seed]

abbrev receiverHost {α : Type} (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (prog : ReceiverRuntime.Runtime P Sid α) (ot : BatchState P) (g : SetupState P Sid) :=
  AuthenticatedForward.hostRuntime sid k e
    (ProbOracleComp.simulate (AuthenticatedForward.redirect sid {1}) prog) ot g

theorem receiver_host_read (sid : Sid) (k : ℕ) (e : Empty ↪ W) (h : HashPort)
    (x : Word (h.inputBits P)) (ot : BatchState P) (g : SetupState P Sid) :
    receiverHost sid k e (ReceiverRuntime.readNative sid h x) ot g = (do
      let y ← closedRead (scratch (P := P) (Sid := Sid)) (encode sid h x)
        (Programmable.answer (layout P Sid) { tables := unpack g.lookup })
      pure (nativeWord (Sid := Sid) h y,(ot,g))) := by
  rw [← answer_lookup g]
  rfl

variable [Wires W] [Fintype Ref] [DecidableEq Ref]

abbrev evalReceiver {α : Type} (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (prog : ReceiverRuntime.Runtime P Sid α) (ot : BatchState P) (g : SetupState P Sid)
    (ρ : DeviceState (Wires.card W) Ref Unit) :=
  ProbOracleComp.runWith (closedHandler (W ⊕ StockReg P Sid))
    (receiverHost sid k e prog ot g) (zeroExtend ρ (Size P Sid))

theorem receiver_live_read (sid : Sid) (k : ℕ) (e : Empty ↪ W) (h : HashPort)
    (x : Word (h.inputBits P)) (ot : BatchState P) (g : SetupState P Sid)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    evalReceiver sid k e (ReceiverRuntime.readNative sid h x) ot g ρ =
      PMF.pure ((portAnswer (unpack g.lookup sid) h x,(ot,g)),zeroExtend ρ (Size P Sid)) := by
  unfold evalReceiver
  rw [receiver_host_read,ProbOracleComp.runWith_bind,run_closedRead_stock]
  simp only [ProbOracleComp.runWith_pure,PMF.pure_bind,nativeWord_answer]

theorem receiver_live_bind {α β : Type} (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (prog : ReceiverRuntime.Runtime P Sid α) (next : α → ReceiverRuntime.Runtime P Sid β)
    (ot : BatchState P) (g : SetupState P Sid) (ρ : DeviceState (Wires.card W) Ref Unit) :
    evalReceiver sid k e (prog >>= next) ot g ρ =
      (evalReceiver sid k e prog ot g ρ).bind fun ((x,ot',g'),z) =>
        ProbOracleComp.runWith (closedHandler (W ⊕ StockReg P Sid)) (receiverHost sid k e (next x) ot' g') z := by
  unfold evalReceiver
  have hb : receiverHost sid k e (prog >>= next) ot g =
      (receiverHost sid k e prog ot g >>= fun (x,ot',g') => receiverHost sid k e (next x) ot' g') := by
    unfold receiverHost AuthenticatedForward.hostRuntime
    erw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_bind,Machine.runFrom_bind]
    rfl
  rw [hb,ProbOracleComp.runWith_bind]

theorem receiver_live_main (d : Defaults P) (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (x : P.Addr) (ot : BatchState P) (g : SetupState P Sid) (ρ : DeviceState (Wires.card W) Ref Unit) :
    evalReceiver sid k e (readMain d sid x) ot g ρ =
      PMF.pure (( (unpack g.lookup sid).main x,(ot,g)),zeroExtend ρ (Size P Sid)) := by
  rw [readMain,receiver_live_bind,receiver_live_read,PMF.pure_bind]
  dsimp only
  erw [portAnswer_main_decode,Option.getD_some]
  rfl

theorem receiver_live_challenge (d : Defaults P) (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (x : FS.Digests P) (ot : BatchState P) (g : SetupState P Sid) (ρ : DeviceState (Wires.card W) Ref Unit) :
    evalReceiver sid k e (readChallenge d sid x) ot g ρ =
      PMF.pure (((unpack g.lookup sid).challenge x,(ot,g)),zeroExtend ρ (Size P Sid)) := by
  rw [readChallenge,receiver_live_bind,receiver_live_read,PMF.pure_bind]
  dsimp only
  erw [portAnswer_challenge_decode,Option.getD_some]
  rfl

end EchoOT.BatchOT.Global.M6SimQPTExplicit
