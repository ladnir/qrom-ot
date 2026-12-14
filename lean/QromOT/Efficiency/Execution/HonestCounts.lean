import QromOT.Global.Authenticated.Honest.Local
import QromOT.Global.Authenticated.Simulator
import QromOT.Security.FiatShamir.FSDomainCounts

/-! # All target table reads of the authenticated passive reduction -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace QromOT.BatchOT.Global.CertifiedHonest

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOT.FS.Domains QromOT.BatchOT.FS.ReceiverExchange
open QromOT.BatchOTq.Receiver.Rows AuthenticatedAbsorb Programmable
open GlobalLayout SessionRouting FourPort NativeSequence
open OracleComp (IsCostBounded)

variable {P : Params} {Sid W : Type} [Session Sid] [DecidableEq Sid] {a b : ℕ}

private abbrev uiCost {V ι : Type} {L : ι → Type} (c : ι → ℕ) :
    QOp V ⊕ (Σ i, L i ↪ V) → ℕ
  | .inl _ => 0
  | .inr ⟨i,_⟩ => c i

private theorem cost_split {V ι : Type} {L : ι → Type} (c : ι → ℕ) :
    portCost (WZ := V) (LE := L) c = Sum.elim (fun _ => 0) (uiCost c) := by
  funext q
  rcases q with _ | _ | _ <;> rfl

private def selected : Dom4 → HashPort
  | .main => .main
  | .packet => .bind
  | .first => .first
  | .challenge => .challenge

private abbrev hashCharge (d : Dom4) : QOp (PhysicalRouting.Wires P a b) ⊕
    (Σ g, FS.lend P g ↪ PhysicalRouting.Wires P a b) → ℕ :=
  fun q => RoutingCosts.portCost (selected d) (.inr q)

private theorem hash_split (d : Dom4) :
    RoutingCosts.portCost (P := P) (W := PhysicalRouting.Wires P a b) (selected d) =
      Sum.elim (fun _ => 0) (hashCharge d) := by
  funext q
  cases q <;> rfl

private theorem nativeCharge (d : Dom4) (g : FS.Query P)
    (f : FS.lend P g ↪ PhysicalRouting.Wires P a b) :
    hashCharge (P := P) d (.inr ⟨g,f⟩) = (domCost d) (.inr (.inr g)) := by
  cases d <;> cases g <;> rfl

omit [Session Sid] in
private theorem wideQuery_cost (d : Dom4) (L : Layout P Sid a b) (sid : Sid) (foreign : Word a → Word b)
    (e : Fin (a+b) ↪ W) : IsCostBounded (portCost (domCost d))
      (ReceiverWide.wideQuery L sid foreign e) 1 := by
  unfold ReceiverWide.wideQuery
  apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
  rw [cost_split]
  apply ProbOracleComp.isCostBounded_simulate (cost := hashCharge d)
  · rintro (op | ⟨g,f⟩)
    · exact IsCostBounded.query _
    · unfold ReceiverWide.placeQuery
      rw [nativeCharge]
      exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0
  · rw [← hash_split]
    exact RoutingCosts.queries_per_port _ _

omit [Session Sid] in
private theorem translate_cost (d : Dom4) (L : Layout P Sid a b) (sid : Sid) (foreign : Word a → Word b)
    (q : QOp W ⊕ (Σ g, ReceiverFSContext.ExportsL P a b g ↪ W)) :
    IsCostBounded (portCost (domCost d)) (ReceiverWide.translate L sid foreign q)
      (uiCost (ReceiverFSContext.publicCost (P := P)) q) := by
  rcases q with op | ⟨(p | q) | ⟨⟩,e⟩
  · exact IsCostBounded.query _
  · exact IsCostBounded.query _
  · cases d <;> cases q <;> unfold ReceiverWide.translate ReceiverWide.classical <;>
      exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0
  · exact wideQuery_cost d L sid foreign e

omit [Session Sid] in
/-- Each wide public call makes at most one query in each target domain,
including first-message and challenge hashes. -/
theorem compile_domain_cost {α : Type} (d : Dom4) (L : Layout P Sid a b)
    (sid : Sid) (foreign : Word a → Word b) (Z : ProbOracleComp (ReceiverWide.Source P W a b) α)
    {Q : ℕ} (hZ : IsCostBounded (portCost (ReceiverFSContext.publicCost (P := P))) Z Q) :
    IsCostBounded (portCost (domCost d)) (ReceiverWide.compile L sid foreign Z) Q := by
  unfold ReceiverWide.compile
  rw [cost_split] at hZ ⊢
  apply ProbOracleComp.isCostBounded_simulate _ hZ
  intro q
  rw [← cost_split]
  exact translate_cost d L sid foreign q

variable [Nonempty P.Table] [Nonempty P.Seed]

/-- The original four-port caller uses the same per-domain allowance for every
fixed foreign bank. The bank-draw operation costs no target-domain reads. -/
theorem caller_domain_cost {α : Type} (d : Dom4) (sid : Sid)
    (Z : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) α) {Q : ℕ}
    (hZ : IsCostBounded (portCost ReceiverPublicCaller.price) Z Q) :
    IsCostBounded (portCost (domCost d)) (OTSampleCaller.caller sid Z) Q := by
  unfold OTSampleCaller.caller
  rw [← Nat.zero_add Q]
  apply IsCostBounded.bind (n := 0)
  · rw [cost_split]
    exact ProbOracleComp.isCostBounded_sample _ _
  · intro bank
    exact compile_domain_cost d _ sid _ _ (ReceiverPublicCaller.relabel_cost Z hZ)


abbrev hashFront (P : Params) :=
  (PassiveReads.controller P).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))

abbrev compactFront (P : Params) [Nonempty P.Seed] :=
  (PassiveReads.withCompressed (P := P)).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))

variable [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- At the target replacement cuts, each hash gets its external domain count
plus the private reads of the passive controller. -/
theorem target_counts {α : Type} (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (Y : ProbOracleComp (QPorts W (SenderSim.RL P) (RSpec4 P)) α)
    {Qd : Dom4 → ℕ} (hY : ∀ d, IsCostBounded (portCost (domCost d)) Y (Qd d)) :
    let X := (((Compact.PassiveReduction.controller encS keyS H).host _).link
      (((compactFront P).host W).link Y))
    let F := ((hashFront P).host W).link Y
    IsCostBounded (portCost (redCost .main)) X (passiveHat P Qd .main) ∧
    IsCostBounded (portCost (redCost .packet)) X (passiveHat P Qd .packet) ∧
    IsCostBounded (portCost (liftC (olCost .first))) F (passiveHat P Qd .first) ∧
    IsCostBounded (portCost (liftC (olCost .challenge))) F (passiveHat P Qd .challenge) := by
  have hm := hY .main
  have hb := hY .packet
  rw [domCost_main] at hm
  rw [domCost_packet] at hb
  refine ⟨passive_main_queries encS keyS H _ ?_, passive_packet_queries encS keyS H _ ?_,
    passive_first_queries _ (hY .first), passive_challenge_queries _ (hY .challenge)⟩
  · rw [← lowerPrice_main]
    exact withCompressed_tables true Y hm
  · rw [← lowerPrice_packet]
    exact withCompressed_tables false Y hb

variable {AQ AR : Type} {LA : ℕ → AQ → Type}

omit [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
/-- The combined allowance supplies all four restrictions of the actual
compiled authenticated caller. Each foreign write entry uses one replay read. -/
theorem authenticated_domain_cost (sid : Sid)
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
    (Z : AuthHonestLocal.Env (P := P) (AQ := AQ) (AR := AR) (LA := LA) sid ∅)
    (k : ℕ) (z : List Bool) {Q Qw : ℕ} (h : AuthenticatedOT.Queries sid ∅ A Z k z Q Qw) :
    ∀ d, IsCostBounded (portCost (domCost d))
      (OTSampleCaller.caller sid (AuthReceiverReplayCaller.environment sid ∅ A Z k z)) (Q + Qw) := by
  intro d
  apply caller_domain_cost d
  have hc : @AuthReceiverReplay.outputCost (AuthReceiverReplayCaller.LegacyCommand P) =
      @ReceiverPublicCaller.price P := by
    funext q
    rcases q with _ | ⟨⟩ <;> rfl
  rw [← hc]
  exact AuthReceiverReplayCaller.compile_cost sid ∅ A Z k z h.replay

end QromOT.BatchOT.Global.CertifiedHonest
