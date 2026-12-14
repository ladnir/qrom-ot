import QromOT.Efficiency.Simulator.Explicit.OtherActivation
import QromOT.Efficiency.Simulator.WordStage

/-! # Preserve the sender's order of key reads, authenticated programming, and digest read -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact CorruptSender SessionRouting BasisGates CertifiedSimLower
open HonestQPTSparse
open SimQPT (readTape SimImport SimQuery SimLending digestCode WordStage)
open CertifiedNetworkPorts Turing.MultiTapeTM

variable {P : Params} {Sid : Type} [Session Sid] (sid : Sid)
    (w : WordInterface (SimImport P Sid)) {card : SimQuery P Sid → ℕ}
    (lend : ∀ j, SimLending P Sid j ≃ Fin (card j))
    (pos : WirePos (ReceiverRuntime.W P Sid)) (limit : ℕ)

abbrev lowerSender {α : Type} (Y : SenderRuntime.Runtime P Sid α) :=
  qLowerWith w lend pos limit
    (ProbOracleComp.simulate (replace load)
      (ProbOracleComp.simulate (Quantum.GlobalPort.stamp (AuthenticatedForward.Access sid {0}))
        (ProbOracleComp.simulate (AuthSender.redirect sid {0}) Y)))

theorem lowerSender_bind {α β : Type} (Y : SenderRuntime.Runtime P Sid α)
    (cont : α → SenderRuntime.Runtime P Sid β) :
    lowerSender sid w lend pos limit (Y >>= cont) =
      lowerSender sid w lend pos limit Y >>= fun a => lowerSender sid w lend pos limit (cont a) := by
  simp only [lowerSender,ProbOracleComp.simulate_bind,qLowerWith_bind]

theorem lowerSender_pure {α : Type} (x : α) :
    lowerSender sid w lend pos limit (pure x) = pure x := by
  simp only [lowerSender,ProbOracleComp.simulate_pure,qLowerWith_pure]

theorem lowerSender_readTape
    (read : (x : P.Addr) → SenderRuntime.Runtime P Sid (P.Val x))
    (xs : List P.Addr) (t : List (Entry P)) :
    lowerSender sid w lend pos limit (readTape read xs t) =
      readTape (fun x => lowerSender sid w lend pos limit (read x)) xs t := by
  induction xs generalizing t with
  | nil => exact lowerSender_pure sid w lend pos limit t
  | cons x xs ih => simp only [readTape,lowerSender_bind,ih]

def senderFirstResult (s : SenderRuntime.Memory P) (digest : BitVec P.wb) :
    Option (FS.Message P) × SenderRuntime.Memory P :=
  let msg := some (FS.Message.keys (firstFlight s.n))
  (msg,{s with phase := .checking digest, fromReceiver := msg})

theorem explicit_sender_first_word (d : Defaults P) (s : SenderRuntime.Memory P) :
    lowerSender sid w lend pos limit (senderFirst d sid s) = (do
      let t ← readTape (fun x => lowerSender sid w lend pos limit (senderMain d sid x))
        (readOrder (SimSender.firstSetup (P := P))) []
      let K := firstFlight s.n
      let ok ← lowerSender sid w lend pos limit (SenderRuntime.install (Sid := Sid) (.sender K
        (firstPads s.n) (Sender.SimS.honestKeys (table d.table t) s.k)))
      if ok then
        let dig ← lowerSender sid w lend pos limit (SenderRuntime.readFirst sid K)
        pure (senderFirstResult s dig)
      else pure (none,s)) := by
  unfold senderFirst
  simp only [lowerSender_bind,lowerSender_readTape]
  apply bind_congr
  intro t
  apply bind_congr
  intro ok
  cases ok <;> simp only [ite_false,ite_true,Bool.false_eq_true,lowerSender_bind,lowerSender_pure,senderFirstResult]

end QromOT.BatchOT.Global.SimQPTExplicit
