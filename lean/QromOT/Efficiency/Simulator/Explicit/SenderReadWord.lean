import QromOT.Efficiency.Simulator.Explicit.SenderFirst
import QromOT.Efficiency.Simulator.Explicit.DigestWord

/-! # Exact elementary basis reads of the corrupt-sender simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact SessionRouting GlobalLayout BasisGates CertifiedSimLower SimQPT CertifiedNetworkPorts

variable {P : Params} {Sid : Type} [Session Sid] (sid : Sid)
    (w : WordInterface (SimImport P Sid)) {card : SimQuery P Sid → ℕ}
    (lend : ∀ j, SimLending P Sid j ≃ Fin (card j))
    (pos : WirePos (ReceiverRuntime.W P Sid)) (limit : ℕ)

theorem sender_stamp_read (h : HashPort) (x : Word (h.inputBits P)) :
    ProbOracleComp.simulate (Quantum.GlobalPort.stamp (AuthenticatedForward.Access sid {0}))
      (ProbOracleComp.simulate (AuthSender.redirect sid {0}) (SenderRuntime.readNative sid h x)) =
      stampedRead sid h x := by
  simp only [SenderRuntime.readNative, ReceiverBasisRead.readPublic, ReceiverBasisRead.readWord,
    stampedRead, ProbOracleComp.simulate_map, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, AuthSender.redirect, Quantum.GlobalPort.stamp, Quantum.GlobalPort.onRight,
    Cslib.Crypto.Protocols.UC.GlobalPort.install]

theorem sender_read_first_word (x : P.Flight1) :
    word (digestCode P) <$> lowerSender sid w lend pos limit (SenderRuntime.readFirst sid x) =
      List.ofFn <$> lowerRuntime sid w lend pos limit
        (ReceiverRuntime.readNative sid .first (code P.Flight1 x)) := by
  simp only [SenderRuntime.readFirst, lowerSender, ProbOracleComp.simulate_map,
    qLowerWith_map, Functor.map_map]
  rw [show lowerRuntime sid w lend pos limit (ReceiverRuntime.readNative sid .first (code P.Flight1 x)) =
    qLowerWith w lend pos limit (ProbOracleComp.simulate (replace load)
      (stampedRead sid .first (code P.Flight1 x))) by
    unfold lowerRuntime stampedRuntime
    rw [receiver_stamp_read]]
  exact congrArg (fun f => f <$> qLowerWith w lend pos limit (ProbOracleComp.simulate (replace load)
    (stampedRead sid .first (code P.Flight1 x)))) (funext fun b => by
    change List.ofFn ((bitVecEquiv P.wb) ((bitVecEquiv P.wb).symm b)) = List.ofFn b
    rw [Equiv.apply_symm_apply])

end QromOT.BatchOT.Global.SimQPTExplicit
