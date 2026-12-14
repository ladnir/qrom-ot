module

public import QromOT.Security.OracleSimulation.Pair

/-! # Serving the protocol oracle's four ports from two routed oracles -/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

variable (P : Params)

/-- The two independent typed port families, main on the left and binding on the right. -/
abbrev RoutedLend := Sum.elim (Port.Lend (X := P.Addr) (bits P.Addr) P.w)
  (Port.Lend (X := P.Packet) (bits P.Packet) P.wb)

/-- Replies of the typed main and binding oracles. -/
abbrev RoutedReply := Port.Reply P.Val ⊕ₒ Port.Reply (fun _ : P.Packet => BitVec P.wb)

/-- Forward a standard protocol port to the corresponding routed oracle, lending exactly the
caller's wires for a coherent query and none for a classical read. -/
def protocolOracleAdapter :
    QMachine Empty (RoutedLend P) (RoutedReply P) (RO.lend P) (RO.reply P) where
  State := Unit
  init := pure ()
  handle
    | .mainQuery => StateT.lift (ProbOracleComp.query
      (spec := QPorts _ (RoutedLend P) (RoutedReply P))
        (.inr ⟨.inl (.query fun _ => false), Function.Embedding.inr⟩))
    | .bindQuery => StateT.lift (ProbOracleComp.query
      (spec := QPorts _ (RoutedLend P) (RoutedReply P))
        (.inr ⟨.inr (.query fun _ => false), Function.Embedding.inr⟩))
    | .mainRead a => StateT.lift (ProbOracleComp.query
      (spec := QPorts _ (RoutedLend P) (RoutedReply P))
        (.inr ⟨.inl (.read a), Function.Embedding.inr⟩))
    | .bindRead p => StateT.lift (ProbOracleComp.query
      (spec := QPorts _ (RoutedLend P) (RoutedReply P))
        (.inr ⟨.inr (.read p), Function.Embedding.inr⟩))

/-- Each invocation issues one call to one backend. -/
theorem protocolOracleAdapter_isBounded : (protocolOracleAdapter P).IsBounded 1 := by
  refine ⟨.pure _ _, ?_⟩
  intro q s
  cases q <;> exact ((OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono
    (by omega)

end QromOT.BatchOTq.Compact
