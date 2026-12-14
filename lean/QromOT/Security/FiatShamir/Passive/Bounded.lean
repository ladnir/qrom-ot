import QromOT.Security.FiatShamir.Passive.Inline

/-! # Passive simulation and reduction with a bounded challenge oracle -/
noncomputable section
namespace QromOT.BatchOT.FS.PassiveReads
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open OracleComp (IsQueryBounded IsCostBounded)
open ReceiverExchange (InnerL InnerSpec OuterRep)
open PassiveExchange (Prefix Ready ReadyWith Stage)
variable {P : Params}

private theorem innerBound {V α : Type} (p : ProbOracleComp (ReceiverExchange.Ports P V) α) {n : ℕ}
    (h : IsQueryBounded p n) : IsQueryBounded (inner p) n := by
  apply ProbOracleComp.isQueryBounded_simulate_withSamples _ h
  rintro (op | ⟨q,e⟩) <;> exact IsCostBounded.query _

private theorem wireBound {V : Type} (q : NetQ P) (e : LN P q ↪ V) : IsQueryBounded (ReceiverExchange.wireCall q e) 1 :=
  (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _

private theorem prepareBound {V : Type} (c : Cache P) : IsQueryBounded (prepare (V := V) c) 5 := by
  cases c with
  | some => exact .pure _ _
  | none =>
    unfold prepare
    apply IsCostBounded.bind (n := 4) (m := 1)
    · apply innerBound
      unfold PassiveExchange.fetch
      repeat' first
        | exact IsCostBounded.pure _ _
        | refine (wireBound (.deliver _) _).bind (m := 0) fun r => ?_
        | refine (wireBound (.deliver _) _).bind (m := 1) fun r => ?_
        | refine (wireBound (.deliver _) _).bind (m := 2) fun r => ?_
        | refine (wireBound (.deliver _) _).bind (m := 3) fun r => ?_
        | split
    · rintro (_|p)
      · exact .pure _ _
      · exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _

theorem controllerBound : (controller P).IsBounded 6 := by
  refine ⟨.pure _ _,?_⟩
  rintro (i|q) c
  · exact .pure _ _
  apply (prepareBound c).bind (m := 1)
  intro s
  apply IsCostBounded.bind (m := 0) (n := 1) _ (fun _ => .pure _ _)
  cases q with
  | deliver i =>
    apply innerBound
    unfold PassiveExchange.deliveryWith
    split <;> first | exact .pure _ _ | (split <;> exact .pure _ _) |
      exact (wireBound (.deliver i) _).bind (m := 0) fun _ => .pure _ _
  | read | inject => exact .pure _ _
  | main | bind =>
    apply innerBound
    exact (wireBound _ _).bind (m := 0) fun _ => .pure _ _
  | first | challenge => exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _

variable [Nonempty P.Seed]
theorem compressedBound : (withCompressed (P := P)).IsBounded 104 := by
  have hf := Compact.compressedRO_bound (fun _ : P.Flight1 => BitVec P.wb) (decode P.Flight1) (Oracles.firstEnc P)
  have hb := QMachine.Parallel.isBounded (A := Oracles.firstCompressed P) (B := ChallengePatch.compressed P) hf ChallengePatch.budget
  exact controllerBound.comp (Compact.keepRight_bound _ _ _ hb)

set_option maxHeartbeats 1600000 in
theorem execution {Q R : Type} {LA : ℕ → Q → Type} {O : ℕ → Type} [∀ κ, Wires (O κ)]
    (A : SenderSim.RealAdv P Q R LA) (S : (κ : ℕ) → Finset (Fin 2) → BatchOTq.Simulator P (O κ))
    (κ : ℕ) (C : Finset (Fin 2)) :
    Compact.RunEq (qExecMachine (Compact.idealProtocol P)
      (SimWorld.attach A (fun k c => withCompressed.comp (S k c))) κ C)
      (qExecMachine (Compact.idealProtocol P) (Final.idealAdvC (PassiveExchange.interactiveAdversary A) S) κ C) := by
  intro W Ref α _ _ _ Z ψ
  let party := partySpec 2 (BatchInput P) (OTOutput P.Output)
  let F := (BatchOTq.Passive.SimP.FqB P κ).routeCorrupt C
  let A' := (A κ C).liftRight (LP P) party
  let B := (withCompressed (P := P)).liftRight (LP P) party
  let D := (PassiveExchange.adapter (P := P)).liftRight (LP P) party
  let I := (S κ C).liftRight (LP P) party
  change (((((A κ C).comp (withCompressed.comp (S κ C))).liftRight _ _).comp F).run Z ψ) =
    ((((((A κ C).comp PassiveExchange.adapter).comp (S κ C)).liftRight _ _).comp F).run Z ψ)
  rw [QMachine.liftRight_comp _ _ (A κ C) (withCompressed.comp (S κ C)),
    QMachine.liftRight_comp _ _ withCompressed (S κ C),
    QMachine.liftRight_comp _ _ ((A κ C).comp PassiveExchange.adapter) (S κ C),
    QMachine.liftRight_comp _ _ (A κ C) PassiveExchange.adapter]
  change (((A'.comp (B.comp I)).comp F).run Z ψ) = ((((A'.comp D).comp I).comp F).run Z ψ)
  have h : Compact.RunEq ((B.comp I).comp F) (D.comp (I.comp F)) := fun Y σ =>
    (QMachine.run_comp_assoc B I F Y σ).trans (world (I.comp F) Y σ)
  exact (QMachine.run_comp_assoc A' (B.comp I) F Z ψ).trans <|
    (Compact.RunEq.comp h A' Z ψ).trans <| (QMachine.run_comp_assoc A' D (I.comp F) Z ψ).symm.trans
      (QMachine.run_comp_assoc (A'.comp D) I F Z ψ).symm



variable [Nonempty P.Table] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  {Q R : Type} {L : ℕ → Q → Type}

abbrev sim (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (H : Receiver.Rows.RowHiding P) (κ : ℕ) (C : Finset (Fin 2)) :=
  withCompressed.comp (Compact.Dispatch.simAll P encS keyS cfg H κ C)

theorem simBound {encS : ProbComp P.EncCoins} {keyS : ProbComp P.KeyCoins} (cfg : SimConfig P)
    (H : Receiver.Rows.RowHiding P) {ce ck : ℕ} (he : IsQueryBounded encS ce) (hk : IsQueryBounded keyS ck)
    (κ : ℕ) (C : Finset (Fin 2)) : (sim encS keyS cfg H κ C).IsBounded
      (104 * (Compact.Dispatch.simConst P ck ce + 1) + Compact.Dispatch.simConst P ck ce) :=
  compressedBound.comp (Compact.Dispatch.simAll_budget P cfg H hk he κ C)

theorem gap_eq (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (H : Receiver.Rows.RowHiding P) (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) (κ : ℕ) (z : List Bool) :
    qAdvantage (protocol P encS keyS) (Compact.idealProtocol P) A (SimWorld.attach A (sim encS keyS cfg H)) ∅ Z κ z =
      passiveGap encS keyS cfg H A Z κ z := by
  unfold passiveGap qAdvantage qExec
  rw [execution A (Compact.Dispatch.simAll P encS keyS cfg H) κ ∅ (Z κ z) (Z.init κ z)]

end QromOT.BatchOT.FS.PassiveReads
