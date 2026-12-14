import QromOT.Security.FiatShamir.Receiver.Inline

/-! # Resource-bounded receiver simulator with the interactive query-count bound -/
noncomputable section
namespace QromOT.BatchOT.FS.ExtraReads
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open OracleComp (IsQueryBounded IsCostBounded)
variable {P : Params} [Nonempty P.Seed]

theorem backendBound : (backend (P := P)).IsBounded 3 := by
  have hf := Compact.compressedRO_bound (fun _ : P.Flight1 => BitVec P.wb) (decode P.Flight1) (Oracles.firstEnc P)
  have hc := Compact.compressedRO_bound (fun _ : Digests P => P.Seed) (decode (Digests P)) (Oracles.seedEnc P)
  have ht := QMachine.Parallel.isBounded_of_bounds (A := Oracles.firstCompressed P) (B := Oracles.seedCompressed P)
    (a₀ := 0) (b₀ := 0) (.pure _ _) (.pure _ _) hf.2 hc.2
  exact Compact.keepRight_bound _ _ _ ht

namespace Receiver
theorem compressedBound : (withCompressed (P := P)).IsBounded 19 := controllerBound.comp backendBound

variable [Nonempty P.Table] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  {Q R : Type} {L : ℕ → Q → Type}

abbrev sim (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (cfg : CorruptSender.SimConfig P)
    (H : BatchOTq.Receiver.Rows.RowHiding P) (κ : ℕ) (C : Finset (Fin 2)) :=
  withCompressed.comp (Compact.Dispatch.simAll P encS keyS cfg H κ C)

theorem simBound {encS : ProbComp P.EncCoins} {keyS : ProbComp P.KeyCoins} (cfg : CorruptSender.SimConfig P)
    (H : BatchOTq.Receiver.Rows.RowHiding P) {ce ck : ℕ} (he : IsQueryBounded encS ce) (hk : IsQueryBounded keyS ck)
    (κ : ℕ) (C : Finset (Fin 2)) : (sim encS keyS cfg H κ C).IsBounded
      (19 * (Compact.Dispatch.simConst P ck ce + 1) + Compact.Dispatch.simConst P ck ce) :=
  compressedBound.comp (Compact.Dispatch.simAll_budget P cfg H hk he κ C)

theorem bound (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (cfg : CorruptSender.SimConfig P)
    (H : BatchOTq.Receiver.Rows.RowHiding P) (hs : encS.eval = P.encLaw) (A : SenderSim.RealAdv P Q R L)
    (Z : Env P Q R L) (κ : ℕ) (z : List Bool) (Qm Qb : ℕ) (c : ℝ) (hc : 0 < c) :
    let caller := ((((A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
      (Z.Reg κ)).link (Z κ z))
    IsCostBounded (portCost (ReceiverExchange.outerPrice true)) caller Qm →
    IsCostBounded (portCost (ReceiverExchange.outerPrice false)) caller Qb →
    (qAdvantage (protocol P encS keyS) (Compact.idealProtocol P) A
        (SimWorld.attach A (sim encS keyS cfg H)) {1} Z κ z : ℝ) ≤ BatchOTq.Receiver.Case.clippedReceiverBound H c Qm Qb := by
  intro caller hm hb
  have ht := nativeReceiverCase encS keyS cfg H hs A Z κ z Qm Qb c hc hm hb
  unfold qAdvantage qExec at ht ⊢
  rw [execution A (Compact.Dispatch.simAll P encS keyS cfg H) κ {1} (Z κ z) (Z.init κ z)]
  exact ht

end Receiver
end QromOT.BatchOT.FS.ExtraReads
