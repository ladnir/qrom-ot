import EchoOT.BatchOT.Global.M6SimQPTExplicitMainWord

/-! # Exact digest replies of the elementary receiver simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact SessionRouting GlobalLayout BasisGates M6SimQPT M6NetworkPorts

variable {P : Params} {Sid : Type} [Session Sid]
    (sid : Sid) (w : WordInterface (SimImport P Sid))
    {card : SimQuery P Sid → ℕ} (lend : ∀ j, SimLending P Sid j ≃ Fin (card j))
    (pos : WirePos (ReceiverRuntime.W P Sid)) (limit : ℕ)

theorem receiver_read_first_word (x : P.Flight1) :
    word (digestCode P) <$> lowerRuntime sid w lend pos limit (ReceiverRuntime.readFirst sid x) =
      List.ofFn <$> lowerRuntime sid w lend pos limit
        (ReceiverRuntime.readNative sid .first (code P.Flight1 x)) := by
  rw [ReceiverRuntime.readFirst,lowerRuntime_map,Functor.map_map]
  exact congrArg (fun f => f <$> lowerRuntime sid w lend pos limit
    (ReceiverRuntime.readNative sid .first (code P.Flight1 x))) (funext fun b => by
    change List.ofFn ((bitVecEquiv P.wb) ((bitVecEquiv P.wb).symm b)) = List.ofFn b
    rw [Equiv.apply_symm_apply])

theorem receiver_read_bind_word (x : P.Packet) :
    word (digestCode P) <$> lowerRuntime sid w lend pos limit (ReceiverRuntime.readBind sid x) =
      List.ofFn <$> lowerRuntime sid w lend pos limit
        (ReceiverRuntime.readNative sid .bind (code P.Packet x)) := by
  rw [ReceiverRuntime.readBind,lowerRuntime_map,Functor.map_map]
  exact congrArg (fun f => f <$> lowerRuntime sid w lend pos limit
    (ReceiverRuntime.readNative sid .bind (code P.Packet x))) (funext fun b => by
    change List.ofFn ((bitVecEquiv P.wb) ((bitVecEquiv P.wb).symm b)) = List.ofFn b
    rw [Equiv.apply_symm_apply])

end EchoOT.BatchOT.Global.M6SimQPTExplicit
