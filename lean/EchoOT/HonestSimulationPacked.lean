module

public import EchoOT.HonestSimulationFirst
public import EchoOT.HonestSimulationCompleteness
public import EchoOT.PackedInstance
import all EchoOT.LocalUC
import all EchoOT.Real
import all EchoOT.PackedInstance
import all EchoOT.ProofInterface
import all EchoOT.SenderLWE

/-!
# Packed honest-party simulation with the native tapes

The LWE test runs the native replay on a supplied target and an independent
opposite address. Its score uses the genuine dependent oracle. The ideal
wire replica draws both labelled addresses before any party input, then
exposes packets and releases the output according to the ideal scheduler.
-/

public section

namespace EchoOT.HonestSimulation.Packed

noncomputable section

open LocalUC ProofInterface PackedInstance Finset
open Cslib.Probability.PMF SenderLWE
open scoped BigOperators Classical NNReal

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
variable [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, DecidableEq (Q i)]
attribute [local instance] Parameters.prime
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (ports : Ports p B D) (i : ℕ)
variable (Z Adv : Controller D.oracle) {R : Type} [Fintype R]
variable (ψ : EuclideanSpace ℂ (Joint Z Adv i R))

abbrev I := instanceAt p B D ports

local instance tableFinite : Fintype (D.oracle.Table i) :=
  let _ := D.oracle.finite i
  inferInstance

local instance tableNonempty : Nonempty (D.oracle.Table i) :=
  @Pi.instNonempty _ _ (D.oracle.nonempty i)

@[expose] def initialReplay (A : p.Matrix i) (H : D.oracle.Table i) :
    ContextCursor (I p B D ports) i A H :=
  {endpoint := .waiting none, table := H, envLeft := Z.activations.eval i, sideLeft := Adv.activations.eval i}

local instance keyGroup : AddCommGroup ((I p B D ports).K i) := by
  change AddCommGroup (p.Keys i)
  infer_instance

local instance keyFinite : Fintype ((I p B D ports).K i) := by
  change Fintype (p.Keys i)
  infer_instance

@[expose] def fromSender (A : p.Matrix i) (H : D.oracle.Table i)
    (σ : Real.SenderTape (primitives p B i A)) :
    Real.SenderTape (PrimitivesAt (I p B D ports) i A H) :=
  ((I p B D ports).routines i A).senderTape H σ

@[expose] def fromReceiver (A : p.Matrix i) (H : D.oracle.Table i)
    (ρ : Real.ReceiverTape (primitives p B i A)) :
    Real.ReceiverTape (PrimitivesAt (I p B D ports) i A H) :=
  ((I p B D ports).routines i A).receiverTape H ρ

@[expose] def realPacketBuilder (A : p.Matrix i) (H : D.oracle.Table i)
    (σ : Real.SenderTape (primitives p B i A)) (t : Real.Branches (p.Keys i))
    (state : ContextState (I p B D ports) i A H) : Packets (PrimitivesAt (I p B D ports) i A H) :=
  simulatorPackets t (fromSender p B D ports i A H σ)
    (let zero : (PrimitivesAt (I p B D ports) i A H).Message := (fun _ => false : PackedRegev.Bits (p.message i))
     let (l,r) := state.offer.getD (zero,zero)
     Real.messageCiphertexts (PrimitivesAt (I p B D ports) i A H) t
       (fromSender p B D ports i A H σ) (Ideal.select l r))

@[expose] noncomputable def addressedScore (A : p.Matrix i) (H : D.oracle.Table i)
    (σ : Real.SenderTape (primitives p B i A))
    (t : ContextState (I p B D ports) i A H → Real.Branches (p.Keys i)) : ℝ :=
  accept Z Adv
    (packetEndpoint (I p B D ports) i A H (fun state => realPacketBuilder p B D ports i A H σ (t state) state))
    ((I p B D ports).publicWord i ∅ A) (initialReplay p B D ports i Z Adv A H) ψ

@[expose] noncomputable def fromTarget (A : p.Matrix i) (H : D.oracle.Table i)
    (σ : Real.SenderTape (primitives p B i A)) (k a : p.Keys i) : ℝ :=
  addressedScore p B D ports i Z Adv ψ A H σ fun state =>
    addressesFrom (PrimitivesAt (I p B D ports) i A H).H (state.choice.getD false) k a

@[expose] noncomputable def fromLabels (A : p.Matrix i) (H : D.oracle.Table i)
    (σ : Real.SenderTape (primitives p B i A)) (t : Real.Branches (p.Keys i)) : ℝ :=
  addressedScore p B D ports i Z Adv ψ A H σ (fun _ => t)

@[expose] noncomputable def idealReplicaScore (A : p.Matrix i) (H : D.oracle.Table i)
    (σ : Real.SenderTape (primitives p B i A)) (t : Real.Branches (p.Keys i))
    (ct : Real.Branches ((primitives p B i A).MessageCipher)) : ℝ :=
  let packets := simulatorPackets t (fromSender p B D ports i A H σ) ct
  accept Z Adv (replicaEndpoint (I p B D ports) i A H packets)
    ((I p B D ports).publicWord i ∅ A)
    (cursorMap Replica.ofReplay (initialReplay p B D ports i Z Adv A H)) ψ

omit [Fintype R] in
theorem address_key (A : p.Matrix i) (H : D.oracle.Table i)
    (ρ : Real.ReceiverTape (primitives p B i A)) (b : Bool) :
    Real.addresses (PrimitivesAt (I p B D ports) i A H) (fromReceiver p B D ports i A H ρ) b =
      addressesFrom (PrimitivesAt (I p B D ports) i A H).H b
        (SenderLWE.normalKey A (receiverSeed p B i A ρ).1) (receiverSeed p B i A ρ).2 := by
  funext j
  simp only [Real.addresses, addressesFrom, SenderLWE.label]
  rfl

theorem relabel (A : p.Matrix i) (H : D.oracle.Table i)
    (σ : Real.SenderTape (primitives p B i A)) :
    (𝔼 k : p.Keys i, 𝔼 a : p.Keys i, fromTarget p B D ports i Z Adv ψ A H σ k a) =
      𝔼 t : Real.Branches (p.Keys i), fromLabels p B D ports i Z Adv ψ A H σ t := by
  let E := I p B D ports
  exact uniform_addresses_native E i A H Z Adv (realPacketBuilder p B D ports i A H σ)
    (realPacketBuilder p B D ports i A H σ (fun _ => 0) (.waiting none))
    (initialReplay p B D ports i Z Adv A H) rfl ψ

variable [∀ i, Fintype (PC i)]

local instance finiteSender (A : p.Matrix i) : Fintype (Real.SenderTape (primitives p B i A)) := by
  let P := primitives p B i A
  let T := PackedRegev.Bits (p.challenge i) × Real.Branches (ReceiverSwitch.Coins (p.rows i) (p.challenge i) (p.packing i)) ×
    PC i × Real.Branches (ReceiverSwitch.Coins (p.rows i) (p.message i) (p.packing i))
  let e : T ≃ Real.SenderTape P :=
    ⟨fun (x,y,z,w) => ⟨x,y,z,w⟩, fun t => (t.challenge,t.challengeCoins,t.proofCoins,t.messageCoins),
      fun _ => rfl, fun _ => rfl⟩
  exact Fintype.ofEquiv T e

@[expose] noncomputable def reduction (c : Challenge (p.q i) (p.rows i) (p.dim i)) : ℝ :=
  let (A,k) := c
  average (D.oracle.sample i) fun H =>
    average (senderTape p B i A).eval fun σ =>
      𝔼 a : p.Keys i, fromTarget p B D ports i Z Adv ψ A H σ k a

@[expose] noncomputable def labelledAccept : ℝ :=
  𝔼 A : p.Matrix i, average (D.oracle.sample i) fun H =>
    average (senderTape p B i A).eval fun σ =>
      𝔼 t : Real.Branches (p.Keys i), fromLabels p B D ports i Z Adv ψ A H σ t

theorem reduction_uniform :
    average SenderLWE.uniformChallenge (reduction p B D ports i Z Adv ψ) =
      labelledAccept p B D ports i Z Adv ψ := by
  rw [SenderLWE.uniformChallenge, AdaptiveProof.average_bind, AdaptiveProof.average_uniform]
  simp only [AdaptiveProof.average_map, labelledAccept, reduction]
  apply expect_congr rfl
  intro A _
  rw [AdaptiveProof.average_comm]
  congr 1
  funext H
  rw [AdaptiveProof.average_comm]
  congr 1
  funext σ
  simp only [AdaptiveProof.average_uniform]
  exact relabel p B D ports i Z Adv ψ A H σ

abbrev CipherAt (i : ℕ) := ReceiverSwitch.Cipher (p.q i) (p.dim i) (p.message i) (p.packing i)
abbrev CoinsAt (i : ℕ) := ReceiverSwitch.Coins (p.rows i) (p.message i) (p.packing i)

local instance cipherFinite (A : p.Matrix i) (H : D.oracle.Table i) :
    Fintype (PrimitivesAt (I p B D ports) i A H).MessageCipher := by
  change Fintype (CipherAt p i)
  infer_instance

omit [Fintype R] [∀ i, Fintype (PC i)] in
theorem key_at (A : p.Matrix i) (H : D.oracle.Table i) (t : Real.Branches (p.Keys i)) :
    Real.keys (PrimitivesAt (I p B D ports) i A H) t =
      ReceiverPrefix.reconstructedKeys (D.tables i H).1 t := by
  funext b
  change t b + D.mrAnswer i (t (!b)) (H (D.mrAddress i (t (!b)))) =
    t b + (D.tables i H).1 (t (!b))
  rw [D.mr_table_apply]

omit [∀ i, Fintype (PC i)] in
/-- The actual packed coins on the two branches are independent, even when the
first offer is chosen adaptively after seeing the earlier public flights. -/
theorem payload_gap_on_good (δ : ℚ) (hδ : 0 ≤ δ)
    (A : p.Matrix i) (H : D.oracle.Table i) (t : Real.Branches (p.Keys i))
    (σ : Real.SenderTape (primitives p B i A))
    (good : ∀ b, ReceiverPrefix.Hiding A (ReceiverPrefix.reconstructedKeys (D.tables i H).1 t b) δ) :
    |average (uniformOfFintype (Real.Branches (CoinsAt p i))) (fun y =>
        fromLabels p B D ports i Z Adv ψ A H {σ with messageCoins := y} t) -
      average (uniformOfFintype (Real.Branches (CipherAt p i)))
        (idealReplicaScore p B D ports i Z Adv ψ A H σ t)| ≤
      2 * (PackedRegev.Columns (p.message i) (p.packing i) : ℝ) * (δ : ℝ) * ‖ψ‖ ^ 2 := by
  let E := I p B D ports
  let P := PrimitivesAt E i A H
  let packet := realPacketBuilder p B D ports i A H σ t (.waiting none)
  let g := p.packing i
  let Dq := PackedRegev.scale (p.q i) g
  let k := ReceiverPrefix.reconstructedKeys (D.tables i H).1 t
  let enc (m : OfferPair P.Message) (y : Real.Branches (CoinsAt p i)) : Real.Branches P.MessageCipher :=
    let (l,r) := m.getD ((fun _ => false : PackedRegev.Bits (p.message i)), fun _ => false)
    fun b => PackedRegev.encrypt A Dq (k b) g (Ideal.select l r b) (y b)
  let law := uniformOfFintype (Real.Branches (CipherAt p i))
  let cost := 2 * (PackedRegev.Columns (p.message i) g : ℝ) * (δ : ℝ)
  have cost_nn : 0 ≤ cost := by
    have h : 0 ≤ (δ : ℝ) := by exact_mod_cast hδ
    dsimp [cost]
    positivity
  let ε : ℝ≥0 := ⟨cost, cost_nn⟩
  have compare := native_payload_gap E i A H Z Adv packet (uniformOfFintype (Real.Branches (CoinsAt p i)))
    enc law ε (by
      intro m
      obtain ⟨l,r⟩ := m
      have h := honestPayloadLaw_close (g := g) A Dq k (Ideal.select l r) hδ good
      rw [honestPayloadLaw_eq] at h
      have cast : (ε : ENNReal) = ENNReal.ofReal cost := (ENNReal.ofReal_eq_coe_nnreal cost_nn).symm
      rw [cast]
      exact h) (initialReplay p B D ports i Z Adv A H) rfl ψ
  have native_enc (m : OfferPair P.Message) (y : Real.Branches (CoinsAt p i)) :
      (let (l,r) := m.getD ((fun _ => false : PackedRegev.Bits (p.message i)), fun _ => false)
       Real.messageCiphertexts P t (fromSender p B D ports i A H {σ with messageCoins := y}) (Ideal.select l r)) =
        enc m y := by
    have keys : Real.keys P t = k := key_at p B D ports i A H t
    let messages := (m.getD ((fun _ => false : PackedRegev.Bits (p.message i)), fun _ => false))
    change (fun b => PackedRegev.encrypt A Dq (Real.keys P t b) g
      (Ideal.select messages.1 messages.2 b) (y b)) = _
    exact congrArg (fun x : Real.Branches (p.Keys i) =>
      fun b => PackedRegev.encrypt A Dq (x b) g (Ideal.select messages.1 messages.2 b) (y b)) keys
  have left (y : Real.Branches (CoinsAt p i)) :
      fromLabels p B D ports i Z Adv ψ A H {σ with messageCoins := y} t =
      accept Z Adv (payloadEndpoint E i A H packet (fun m => enc m y))
        (E.publicWord i ∅ A) (initialReplay p B D ports i Z Adv A H) ψ := by
    unfold fromLabels addressedScore payloadEndpoint packetEndpoint
    congr 1
    apply congrArg (withRoute (E.real i ∅ A H))
    apply congrArg (replayAt E i A H)
    funext state
    exact congrArg (Packets.withPayload packet) (native_enc state.offer y)
  have right (ct : Real.Branches (CipherAt p i)) :
      idealReplicaScore p B D ports i Z Adv ψ A H σ t ct =
      accept Z Adv (payloadEndpoint E i A H packet (fun _ => ct))
        (E.publicWord i ∅ A) (initialReplay p B D ports i Z Adv A H) ψ := by
    exact replica_accept E i A H Z Adv (packet.withPayload ct) (initialReplay p B D ports i Z Adv A H) ψ
  have leftEq := congrArg (fun f => average (uniformOfFintype (Real.Branches (CoinsAt p i))) f) (funext left)
  have rightEq := congrArg (fun f => average law f) (funext right)
  rw [leftEq, rightEq]
  exact compare

omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
theorem redraw_payload (A : p.Matrix i) (f : Real.SenderTape (primitives p B i A) → ℝ) :
    average (senderTape p B i A).eval f =
      average (senderTape p B i A).eval (fun σ =>
        average (uniformOfFintype (Real.Branches (CoinsAt p i))) (fun y => f {σ with messageCoins := y})) := by
  rw [senderTape_law]
  simp only [AdaptiveProof.average_bind, AdaptiveProof.average_map]
  congr 1
  funext r
  congr 1
  funext c
  congr 1
  funext π
  rw [average_const]

@[expose] noncomputable def replicaAccept : ℝ :=
  𝔼 A : p.Matrix i, average (D.oracle.sample i) fun H =>
    average (senderTape p B i A).eval fun σ =>
      𝔼 t : Real.Branches (p.Keys i), average (uniformOfFintype (Real.Branches (CipherAt p i)))
        (idealReplicaScore p B D ports i Z Adv ψ A H σ t)

private theorem average_gap_cost {X : Type} [Fintype X] (draw : PMF X) (f g c : X → ℝ)
    (gap : ∀ x, |f x - g x| ≤ c x) : |average draw f - average draw g| ≤ average draw c := by
  unfold average
  rw [← Finset.sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  simp only [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (gap x) ENNReal.toReal_nonneg

private theorem mean_gap_cost {X : Type} [Fintype X] (f g c : X → ℝ)
    (gap : ∀ x, |f x - g x| ≤ c x) : |(𝔼 x, f x) - 𝔼 x, g x| ≤ 𝔼 x, c x := by
  rw [← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le_expect fun x _ => gap x)

variable [∀ i, Fintype (Q i)]

theorem payload_gap (δ : ℚ) (hδ : 0 ≤ δ) (unit : ‖ψ‖ = 1) :
    |labelledAccept p B D ports i Z Adv ψ - replicaAccept p B D ports i Z Adv ψ| ≤
      2 * (PackedRegev.Columns (p.message i) (p.packing i) : ℝ) * (δ : ℝ) +
      2 * (𝔼 A : p.Matrix i, KeyDensity.badDensity A δ) := by
  let ε := 2 * (PackedRegev.Columns (p.message i) (p.packing i) : ℝ) * (δ : ℝ)
  let exceptional (A : p.Matrix i) (H : D.oracle.Table i) (t : Real.Branches (p.Keys i)) : ℝ :=
    if (∀ b, ReceiverPrefix.Hiding A (ReceiverPrefix.reconstructedKeys (D.tables i H).1 t b) δ) then 0 else 1
  have εnn : 0 ≤ ε := by
    have hh : 0 ≤ (δ : ℝ) := by exact_mod_cast hδ
    dsimp [ε]
    positivity
  let cost (A : p.Matrix i) (H : D.oracle.Table i) (t : Real.Branches (p.Keys i)) := ε + exceptional A H t
  unfold labelledAccept replicaAccept
  have step (A : p.Matrix i) (H : D.oracle.Table i) :
      |average (senderTape p B i A).eval
          (fun σ => 𝔼 t : Real.Branches (p.Keys i), fromLabels p B D ports i Z Adv ψ A H σ t) -
        average (senderTape p B i A).eval
          (fun σ => 𝔼 t : Real.Branches (p.Keys i),
            average (uniformOfFintype (Real.Branches (CipherAt p i))) (idealReplicaScore p B D ports i Z Adv ψ A H σ t))|
        ≤ 𝔼 t : Real.Branches (p.Keys i), cost A H t := by
    conv in (average _ (fun σ => 𝔼 t : Real.Branches (p.Keys i), fromLabels ..)) =>
      rw [redraw_payload p B i A]
    apply (average_gap_cost _ _ _ (fun _ => 𝔼 t : Real.Branches (p.Keys i), cost A H t) ?_).trans_eq
      (average_const ..)
    intro σ
    let f (y : Real.Branches (CoinsAt p i)) (t : Real.Branches (p.Keys i)) :=
      fromLabels p B D ports i Z Adv ψ A H {σ with messageCoins := y} t
    have reassoc : average (uniformOfFintype (Real.Branches (CoinsAt p i))) (fun y => 𝔼 t, f y t) =
        𝔼 t, average (uniformOfFintype (Real.Branches (CoinsAt p i))) (fun y => f y t) := by
      simp_rw [← AdaptiveProof.average_uniform]
      exact AdaptiveProof.average_comm _ _ f
    change |average _ (fun y => 𝔼 t, f y t) - _| ≤ _
    rw [reassoc]
    apply mean_gap_cost
    intro t
    by_cases good : ∀ b, ReceiverPrefix.Hiding A (ReceiverPrefix.reconstructedKeys (D.tables i H).1 t b) δ
    · rw [show cost A H t = ε by change ε + (if _ then 0 else 1) = ε; rw [ite_eq_left good, add_zero]]
      simpa only [unit, one_pow, mul_one] using
        payload_gap_on_good p B D ports i Z Adv ψ δ hδ A H t σ good
    · have real := average_probability (uniformOfFintype (Real.Branches (CoinsAt p i)))
        (f := fun y => fromLabels p B D ports i Z Adv ψ A H {σ with messageCoins := y} t)
        (fun _ => by
          unfold fromLabels addressedScore
          simpa only [unit, one_pow] using accept_bounds Z Adv _ _ _ ψ)
      have ideal := average_probability (uniformOfFintype (Real.Branches (CipherAt p i)))
        (f := idealReplicaScore p B D ports i Z Adv ψ A H σ t)
        (fun _ => by
          unfold idealReplicaScore
          simpa only [unit, one_pow] using accept_bounds Z Adv _ _ _ ψ)
      rw [show cost A H t = ε + 1 by change ε + (if _ then 0 else 1) = ε + 1; rw [ite_eq_right good]]
      unfold f
      apply abs_le.mpr
      exact ⟨by linarith [real.1, ideal.2], by linarith [real.2, ideal.1]⟩
  refine (mean_gap_cost _ _ (fun A => average (D.oracle.sample i) fun H =>
    𝔼 t : Real.Branches (p.Keys i), cost A H t) (fun A => average_gap_cost _ _ _ _ (step A))).trans ?_
  have mean (A : p.Matrix i) :
      (average (D.oracle.sample i) fun H => 𝔼 t : Real.Branches (p.Keys i), (ε + exceptional A H t))
        ≤ ε + 2 * KeyDensity.badDensity A δ := by
    let read (p' : (p.Keys i → p.Keys i) × (Q i → V i)) :=
      𝔼 t : Real.Branches (p.Keys i),
        (ε + if (∀ b, ReceiverPrefix.Hiding A (ReceiverPrefix.reconstructedKeys p'.1 t b) δ) then 0 else 1)
    change average (D.oracle.sample i) (fun H => read (D.tables i H)) ≤ _
    rw [← AdaptiveProof.average_map, D.sample_tables i, AdaptiveProof.average_bind]
    simp only [AdaptiveProof.average_map]
    let score (h : p.Keys i → p.Keys i) := 𝔼 t : Real.Branches (p.Keys i),
      (ε + if (∀ b, ReceiverPrefix.Hiding A (ReceiverPrefix.reconstructedKeys h t b) δ) then 0 else 1)
    change (average (uniformOfFintype (p.Keys i → p.Keys i)) fun h =>
      average (uniformOfFintype (Q i → V i)) fun _ => score h) ≤ _
    simp only [average_const, AdaptiveProof.average_uniform]
    unfold score
    rw [expect_comm]
    apply expect_le univ_nonempty
    intro t _
    rw [expect_add_distrib, Fintype.expect_const]
    exact add_le_add_right (mean_badKeys A t δ) ε
  calc
    _ ≤ 𝔼 A : p.Matrix i, (ε + 2 * KeyDensity.badDensity A δ) := by
      apply expect_le_expect
      intro A _
      exact mean A
    _ = _ := by rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]

local instance errorFinite (j : ℕ) : Fintype (p.Error j) := Fintype.ofFinite _

@[expose] def receiverEquiv {K : Type} (P : Real.Primitives K) :
    (P.Secret × P.Error × K) ≃ Real.ReceiverTape P :=
  ⟨fun ⟨s,e,a⟩ => ⟨s,e,a⟩, fun t => (t.secret,t.error,t.opposite), fun _ => rfl, fun _ => rfl⟩

local instance finiteReceiver (A : p.Matrix i) : Fintype (Real.ReceiverTape (primitives p B i A)) := by
  let T := SenderLWE.Secret (p.q i) (p.dim i) × (Fin (p.rows i) → p.Error i) × p.Keys i
  let e : T ≃ Real.ReceiverTape (primitives p B i A) := receiverEquiv (primitives p B i A)
  exact Fintype.ofEquiv T e

@[expose] noncomputable def normalAccept : ℝ :=
  𝔼 A : p.Matrix i, average (D.oracle.sample i) fun H =>
    average (senderTape p B i A).eval fun σ =>
      average (receiverTape p B i A).eval fun ρ =>
        let seed := receiverSeed p B i A ρ
        fromTarget p B D ports i Z Adv ψ A H σ (SenderLWE.normalKey A seed.1) seed.2

omit [∀ i, Fintype (Q i)] in
theorem reduction_normal :
    average (SenderLWE.normalChallenge (fieldNoise p B i)) (reduction p B D ports i Z Adv ψ) =
      normalAccept p B D ports i Z Adv ψ := by
  rw [SenderLWE.normalChallenge, AdaptiveProof.average_bind, AdaptiveProof.average_uniform]
  simp only [AdaptiveProof.average_map, normalAccept, reduction]
  apply expect_congr rfl
  intro A _
  rw [AdaptiveProof.average_comm]
  congr 1
  funext H
  rw [AdaptiveProof.average_comm]
  congr 1
  funext σ
  let read (s : Seed (p.q i) (p.rows i) (p.dim i)) :=
    fromTarget p B D ports i Z Adv ψ A H σ (SenderLWE.normalKey A s.1) s.2
  change (average (SenderLWE.tapeLaw (fieldNoise p B i)) fun tape =>
    𝔼 a : p.Keys i, read (tape,a)) =
      average (receiverTape p B i A).eval (fun ρ => read (receiverSeed p B i A ρ))
  calc
    _ = average (SenderLWE.seedLaw (fieldNoise p B i)) read := by
      rw [SenderLWE.seedLaw, AdaptiveProof.average_bind]
      simp only [AdaptiveProof.average_map, AdaptiveProof.average_uniform]
    _ = _ := by
      rw [← receiverSeed_law p B i A, AdaptiveProof.average_map]

@[expose] noncomputable def realScore (A : p.Matrix i) (H : D.oracle.Table i)
    (ρ : Real.ReceiverTape (primitives p B i A)) (σ : Real.SenderTape (primitives p B i A)) : ℝ :=
  accept Z Adv ((I p B D ports).real i ∅ A H) ((I p B D ports).publicWord i ∅ A)
    { endpoint := Network.initial (fromReceiver p B D ports i A H ρ, fromSender p B D ports i A H σ)
      table := H
      envLeft := Z.activations.eval i
      sideLeft := Adv.activations.eval i } ψ

omit [∀ i, Fintype (Q i)] [∀ i, Fintype (PC i)] in
theorem real_normal_good_of_tape (A : p.Matrix i) (H : D.oracle.Table i)
    (ρ : Real.ReceiverTape (primitives p B i A)) (σ : Real.SenderTape (primitives p B i A))
    (correct : CorrectTape (fromReceiver p B D ports i A H ρ) (fromSender p B D ports i A H σ))
    (different : SenderLWE.normalKey A (receiverSeed p B i A ρ).1 -
      (show p.Keys i from (PrimitivesAt (I p B D ports) i A H).H (receiverSeed p B i A ρ).2) ≠
      (receiverSeed p B i A ρ).2) :
    realScore p B D ports i Z Adv ψ A H ρ σ =
      fromTarget p B D ports i Z Adv ψ A H σ (SenderLWE.normalKey A (receiverSeed p B i A ρ).1)
        (receiverSeed p B i A ρ).2 := by
  let E := I p B D ports
  let seed := receiverSeed p B i A ρ
  let tapeR := fromReceiver p B D ports i A H ρ
  let tapeS := fromSender p B D ports i A H σ
  let P := PrimitivesAt E i A H
  let zero : P.Message := (fun _ => false : PackedRegev.Bits (p.message i))
  have ok : ∀ b, Real.addresses P tapeR b false ≠ Real.addresses P tapeR b true := by
    intro b eq
    have align := address_key p B D ports i A H ρ b
    change Real.addresses P tapeR b = addressesFrom P.H b (SenderLWE.normalKey A seed.1) seed.2 at align
    have tie : addressesFrom P.H b (SenderLWE.normalKey A seed.1) seed.2 false =
        addressesFrom P.H b (SenderLWE.normalKey A seed.1) seed.2 true :=
      (congrArg (fun t => t false) align).symm.trans (eq.trans (congrArg (fun t => t true) align))
    exact different ((tied_iff P.H b _ _).mp tie)
  have run := real_accept_of_tape E i A H Z Adv tapeR tapeS zero (initialReplay p B D ports i Z Adv A H) ψ ok correct
  change realScore p B D ports i Z Adv ψ A H ρ σ = _ at run
  refine run.trans ?_
  unfold fromTarget addressedScore packetEndpoint
  congr 1

omit [∀ i, Fintype (Q i)] [∀ i, Fintype (PC i)] in
theorem real_normal_good (A : p.Matrix i) (H : D.oracle.Table i)
    (ρ : Real.ReceiverTape (primitives p B i A)) (σ : Real.SenderTape (primitives p B i A))
    (correct : Real.Correct (PrimitivesAt (I p B D ports) i A H))
    (different : SenderLWE.normalKey A (receiverSeed p B i A ρ).1 -
      (show p.Keys i from (PrimitivesAt (I p B D ports) i A H).H (receiverSeed p B i A ρ).2) ≠
      (receiverSeed p B i A ρ).2) :
    realScore p B D ports i Z Adv ψ A H ρ σ =
      fromTarget p B D ports i Z Adv ψ A H σ (SenderLWE.normalKey A (receiverSeed p B i A ρ).1)
        (receiverSeed p B i A ρ).2 :=
  real_normal_good_of_tape p B D ports i Z Adv ψ A H ρ σ
    (CorrectTape.ofCorrect _ _ correct) different

local instance boundSenderFinite (A : p.Matrix i) (H : D.oracle.Table i) :
    Fintype (Real.SenderTape (PrimitivesAt (I p B D ports) i A H)) :=
  Fintype.ofEquiv (Real.SenderTape (primitives p B i A))
    ⟨fromSender p B D ports i A H,
      fun σ => ⟨σ.challenge, σ.challengeCoins, σ.proofCoins, σ.messageCoins⟩,
      fun σ => by cases σ; rfl, fun σ => by cases σ; rfl⟩

local instance boundReceiverFinite (A : p.Matrix i) (H : D.oracle.Table i) :
    Fintype (Real.ReceiverTape (PrimitivesAt (I p B D ports) i A H)) :=
  Fintype.ofEquiv (Real.ReceiverTape (primitives p B i A))
    ⟨fromReceiver p B D ports i A H,
      fun ρ => ⟨ρ.secret, ρ.error, ρ.opposite⟩,
      fun ρ => by cases ρ; rfl, fun ρ => by cases ρ; rfl⟩

@[expose] noncomputable def rawAccept : ℝ :=
  𝔼 A : p.Matrix i, average (D.oracle.sample i) fun H =>
    average (senderTape p B i A).eval fun σ =>
      average (receiverTape p B i A).eval fun ρ =>
        realScore p B D ports i Z Adv ψ A H ρ σ

private theorem ofReal_average {X : Type} [Fintype X] (d : PMF X) (f : X → ℝ)
    (positive : ∀ x, 0 ≤ f x) :
    LocalUC.Instance.average d (fun x => ENNReal.ofReal (f x)) = ENNReal.ofReal (average d f) := by
  unfold LocalUC.Instance.average
  rw [tsum_fintype]
  have finite (x : X) : d x * ENNReal.ofReal (f x) ≠ ⊤ :=
    ENNReal.mul_ne_top (d.apply_ne_top x) ENNReal.ofReal_ne_top
  have finSum := ENNReal.sum_ne_top.mpr (fun x (_ : x ∈ univ) => finite x)
  rw [← ENNReal.ofReal_toReal finSum, ENNReal.toReal_sum (fun x _ => finite x)]
  apply congrArg ENNReal.ofReal
  apply sum_congr rfl
  intro x _
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (positive x)]

omit [∀ i, Fintype (Q i)] in
set_option backward.isDefEq.respectTransparency false in
private theorem ofReal_native (A : p.Matrix i) (H : D.oracle.Table i) :
    LocalUC.Instance.average ((I p B D ports).realTapes i A H).eval
      (fun tapes => ENNReal.ofReal (accept Z Adv ((I p B D ports).real i ∅ A H)
        ((I p B D ports).publicWord i ∅ A)
        { endpoint := Network.initial tapes
          table := H
          envLeft := Z.activations.eval i
          sideLeft := Adv.activations.eval i } ψ)) =
      ENNReal.ofReal (average (senderTape p B i A).eval fun σ =>
        average (receiverTape p B i A).eval fun ρ => realScore p B D ports i Z Adv ψ A H ρ σ) := by
  rw [ofReal_average]
  · rw [realTapes_law]
    rw [AdaptiveProof.average_bind]
    apply congrArg ENNReal.ofReal
    let E := I p B D ports
    let P := PrimitivesAt E i A H
    let recv := (receiverTape p B i A).eval
    let send := (senderTape p B i A).eval
    let read (tapes : Real.ReceiverTape P × Real.SenderTape P) :=
      accept Z Adv (E.real i ∅ A H) (E.publicWord i ∅ A)
        { endpoint := Network.initial tapes, table := H
          envLeft := Z.activations.eval i, sideLeft := Adv.activations.eval i } ψ
    let transfer (ρ : Real.ReceiverTape (primitives p B i A))
        (σ : Real.SenderTape (primitives p B i A)) :=
      (fromReceiver p B D ports i A H ρ, fromSender p B D ports i A H σ)
    change (average recv fun ρ => average (send.map (transfer ρ)) read) =
      average send (fun σ => average recv fun ρ => read (transfer ρ σ))
    calc
      _ = average recv (fun ρ => average send (fun σ => read (transfer ρ σ))) :=
        congrArg (average recv) (funext fun ρ => AdaptiveProof.average_map send (transfer ρ) read)
      _ = _ := AdaptiveProof.average_comm recv send _
  · intro _
    exact (accept_bounds Z Adv _ _ _ ψ).1

omit [∀ i, Fintype (Q i)] in
theorem realAccept_eq :
    (I p B D ports).realAccept i ∅ Z Adv ψ = rawAccept p B D ports i Z Adv ψ := by
  unfold LocalUC.Instance.realAccept rawAccept
  rw [setup_law]
  let weighted (A : p.Matrix i) (H : D.oracle.Table i) := average (senderTape p B i A).eval fun σ =>
    average (receiverTape p B i A).eval fun ρ => realScore p B D ports i Z Adv ψ A H ρ σ
  have positive (A : p.Matrix i) (H : D.oracle.Table i) : 0 ≤ weighted A H := by
    unfold weighted
    apply (average_const _ 0).symm.le.trans (average_mono _ _)
    intro σ
    apply (average_const _ 0).symm.le.trans (average_mono _ _)
    intro ρ
    exact (accept_bounds Z Adv _ _ _ ψ).1
  let real (A : p.Matrix i) (H : D.oracle.Table i) :=
    LocalUC.Instance.average ((I p B D ports).realTapes i A H).eval
      (fun tapes => ENNReal.ofReal (accept Z Adv ((I p B D ports).real i ∅ A H)
        ((I p B D ports).publicWord i ∅ A)
        { endpoint := Network.initial tapes, table := H
          envLeft := Z.activations.eval i, sideLeft := Adv.activations.eval i } ψ))
  have h (A : p.Matrix i) : LocalUC.Instance.average (D.oracle.sample i) (real A) =
      ENNReal.ofReal (average (D.oracle.sample i) (weighted A)) := by
    have dir : real A = fun H => ENNReal.ofReal (weighted A H) :=
      funext (ofReal_native p B D ports i Z Adv ψ A)
    rw [dir]
    exact ofReal_average _ _ (positive A)
  have hpos (A : p.Matrix i) : 0 ≤ average (D.oracle.sample i) (weighted A) :=
    (average_const _ 0).symm.le.trans (average_mono _ (positive A))
  change (LocalUC.Instance.average (uniformOfFintype (p.Matrix i))
    (fun A => LocalUC.Instance.average (D.oracle.sample i) (real A))).toReal =
      𝔼 A : p.Matrix i, average (D.oracle.sample i) (weighted A)
  rw [show (fun A => LocalUC.Instance.average (D.oracle.sample i) (real A)) =
      (fun A => ENNReal.ofReal (average (D.oracle.sample i) (weighted A))) from funext h]
  rw [ofReal_average _ _ hpos, AdaptiveProof.average_uniform, ENNReal.toReal_ofReal]
  exact expect_nonneg (fun A _ => hpos A)

theorem average_mr (f : (p.Keys i → p.Keys i) → ℝ) :
    (average (D.oracle.sample i) fun H => f (D.tables i H).1) =
      𝔼 h : p.Keys i → p.Keys i, f h := by
  let read (p' : (p.Keys i → p.Keys i) × (Q i → V i)) := f p'.1
  change (average (D.oracle.sample i) fun H => read (D.tables i H)) = _
  rw [← AdaptiveProof.average_map, D.sample_tables i, AdaptiveProof.average_bind]
  simp only [AdaptiveProof.average_map]
  change (average (uniformOfFintype (p.Keys i → p.Keys i)) fun h =>
    average (uniformOfFintype (Q i → V i)) fun _ => f h) = _
  simp only [average_const, AdaptiveProof.average_uniform]

theorem raw_normal_gap (ok : ∀ A H, Real.Correct (PrimitivesAt (I p B D ports) i A H))
    (unit : ‖ψ‖ = 1) :
    |rawAccept p B D ports i Z Adv ψ - normalAccept p B D ports i Z Adv ψ| ≤
      (Fintype.card (p.Keys i) : ℝ)⁻¹ := by
  let tie (A : p.Matrix i) (ρ : Real.ReceiverTape (primitives p B i A)) (h : p.Keys i → p.Keys i) :=
    let seed := receiverSeed p B i A ρ
    if SenderLWE.normalKey A seed.1 - h seed.2 = seed.2 then (1 : ℝ) else 0
  have pointwise (A : p.Matrix i) (H : D.oracle.Table i)
      (ρ : Real.ReceiverTape (primitives p B i A)) (σ : Real.SenderTape (primitives p B i A)) :
      |realScore p B D ports i Z Adv ψ A H ρ σ -
        fromTarget p B D ports i Z Adv ψ A H σ (SenderLWE.normalKey A (receiverSeed p B i A ρ).1)
          (receiverSeed p B i A ρ).2| ≤ tie A ρ (D.tables i H).1 := by
    let k := SenderLWE.normalKey A (receiverSeed p B i A ρ).1
    let a := (receiverSeed p B i A ρ).2
    by_cases tied : k - (D.tables i H).1 a = a
    · have real : 0 ≤ realScore p B D ports i Z Adv ψ A H ρ σ ∧
          realScore p B D ports i Z Adv ψ A H ρ σ ≤ 1 := by
        unfold realScore
        simpa only [unit, one_pow] using accept_bounds Z Adv _ _ _ ψ
      have virt : 0 ≤ fromTarget p B D ports i Z Adv ψ A H σ k a ∧
          fromTarget p B D ports i Z Adv ψ A H σ k a ≤ 1 := by
        unfold fromTarget addressedScore
        simpa only [unit, one_pow] using accept_bounds Z Adv _ _ _ ψ
      change |realScore p B D ports i Z Adv ψ A H ρ σ - fromTarget p B D ports i Z Adv ψ A H σ k a| ≤
        (if k - (D.tables i H).1 a = a then 1 else 0)
      rw [ite_eq_left tied]
      exact abs_le.mpr ⟨by linarith [real.1, virt.2], by linarith [real.2, virt.1]⟩
    · have hash : (show p.Keys i from (PrimitivesAt (I p B D ports) i A H).H a) = (D.tables i H).1 a :=
        (D.mr_table_apply i H a).symm
      have different : k - (show p.Keys i from (PrimitivesAt (I p B D ports) i A H).H a) ≠ a :=
        fun e => tied (by rw [← hash]; exact e)
      rw [real_normal_good p B D ports i Z Adv ψ A H ρ σ (ok A H) different]
      change |_ - _| ≤ (if k - (D.tables i H).1 a = a then 1 else 0)
      rw [ite_eq_right tied, sub_self, abs_zero]
  unfold rawAccept normalAccept
  refine (mean_gap_cost _ _ (fun A => average (D.oracle.sample i) fun H =>
    average (senderTape p B i A).eval fun _ =>
      average (receiverTape p B i A).eval fun ρ => tie A ρ (D.tables i H).1) ?_).trans ?_
  · intro A
    exact average_gap_cost _ _ _ _ fun H =>
      average_gap_cost _ _ _ _ fun σ => average_gap_cost _ _ _ _ fun ρ => pointwise A H ρ σ
  · simp only [average_const]
    apply expect_le univ_nonempty
    intro A _
    rw [AdaptiveProof.average_comm]
    apply (average_mono _ (fun ρ => le_of_eq ?_)).trans_eq (average_const ..)
    rw [average_mr p D i]
    exact SenderProgramming.collision_density (SenderLWE.normalKey A (receiverSeed p B i A ρ).1)
      (receiverSeed p B i A ρ).2

@[expose] def rejectsAt (A : p.Matrix i) (H : D.oracle.Table i)
    (ρ : Real.ReceiverTape (primitives p B i A)) (σ : Real.SenderTape (primitives p B i A))
    (b : Bool) : Bool :=
  let P := PrimitivesAt (I p B D ports) i A H
  let t := Real.addresses P (fromReceiver p B D ports i A H ρ) b
  let s := fromSender p B D ports i A H σ
  if t false = t true then false else
    !(P.verify t (Real.keys P t) (Real.challengeCiphertexts P t s) (Real.proofFor P t s))

@[expose] noncomputable def failureMass : ℝ :=
  𝔼 A : p.Matrix i, average (D.oracle.sample i) fun H =>
    average (senderTape p B i A).eval fun σ =>
      average (receiverTape p B i A).eval fun ρ =>
        ∑ b : Bool, if rejectsAt p B D ports i A H ρ σ b then (1 : ℝ) else 0

omit [∀ j, Fintype (Q j)] [∀ j, Fintype (PC j)] [Fintype R] in
theorem rejectsAt_eq (A : p.Matrix i) (H : D.oracle.Table i)
    (ρ : Real.ReceiverTape (primitives p B i A)) (σ : Real.SenderTape (primitives p B i A)) (b : Bool) :
    rejectsAt p B D ports i A H ρ σ b =
      Completeness.rejects (SenderLWE.normalKey A (receiverSeed p B i A ρ).1)
        (receiverSeed p B i A ρ).2 b σ.challenge σ.challengeCoins (B.proofSystem i A)
        (D.tables i H) σ.proofCoins := by
  let P := PrimitivesAt (I p B D ports) i A H
  let Q := withTables (primitives p B i A) (B.proofSystem i A) (D.tables i H)
  let s := fromSender p B D ports i A H σ
  let s' : Real.SenderTape Q := ⟨σ.challenge, σ.challengeCoins, σ.proofCoins, σ.messageCoins⟩
  let k := SenderLWE.normalKey A (receiverSeed p B i A ρ).1
  let a := (receiverSeed p B i A ρ).2
  let table := (D.tables i H).1
  let t := addressesFrom table b k a
  have hash : (show p.Keys i → p.Keys i from P.H) = table :=
    funext fun j => (D.mr_table_apply i H j).symm
  have addr : Real.addresses P (fromReceiver p B D ports i A H ρ) b = t :=
    (address_key p B D ports i A H ρ b).trans
      (congrArg (fun h : p.Keys i → p.Keys i => addressesFrom h b k a) hash)
  have proofCheck :
      Completeness.rejects (P := primitives p B i A) k a b σ.challenge σ.challengeCoins (B.proofSystem i A)
        (D.tables i H) σ.proofCoins =
      if k - table a = a then false else
        !(Q.verify t (Real.keys Q t) (Real.challengeCiphertexts Q t s') (Real.proofFor Q t s')) := by
    simpa only [s', table, t, Q] using Completeness.rejects_confirmation (P := primitives p B i A)
      k a b (B.proofSystem i A) (D.tables i H) s'
  rw [proofCheck]
  unfold rejectsAt
  dsimp only
  change (if Real.addresses P (fromReceiver p B D ports i A H ρ) b false =
      Real.addresses P (fromReceiver p B D ports i A H ρ) b true then false else
      !(P.verify _ _ _ _)) = _
  have confirm :
      P.verify t (Real.keys P t) (Real.challengeCiphertexts P t s) (Real.proofFor P t s) =
        Q.verify t (Real.keys Q t) (Real.challengeCiphertexts Q t s') (Real.proofFor Q t s') := by
    have left := key_at p B D ports i A H t
    have right : Real.keys Q t = ReceiverPrefix.reconstructedKeys table t := rfl
    have keys : Real.keys P t = Real.keys Q t := left.trans right.symm
    let pk := Real.keys Q t
    let c := Real.challengeCiphertexts Q t s'
    have ct : Real.challengeCiphertexts P t s = c := by
      funext j
      change PackedRegev.encrypt A _ (Real.keys P t j) _ (σ.challenge) (σ.challengeCoins j) =
        PackedRegev.encrypt A _ (Real.keys Q t j) _ (σ.challenge) (σ.challengeCoins j)
      exact congrArg (fun k => PackedRegev.encrypt A (PackedRegev.scale (p.q i) (p.packing i))
        k (p.packing i) σ.challenge (σ.challengeCoins j)) (congrFun keys j)
    have eqProve : P.prove t pk c s.challenge s.challengeCoins s.proofCoins =
        Q.prove t pk c s'.challenge s'.challengeCoins s'.proofCoins := by
      change (D.readProgram i ((B.proofSystem i A).prove (t,pk,c) (σ.challenge,σ.challengeCoins)
        σ.proofCoins)).run H = _
      exact D.readProgram_run i H _
    have eqVerify (π : Proof i) : P.verify t pk c π = Q.verify t pk c π := by
      change (D.readProgram i ((B.proofSystem i A).verify (t,pk,c) π)).run H = _
      exact D.readProgram_run i H _
    have args : (Real.keys P t, Real.challengeCiphertexts P t s) = (pk,c) := Prod.ext keys ct
    have cert : Real.proofFor P t s = Real.proofFor Q t s' :=
      (congrArg (fun x : Real.Branches (p.Keys i) × Real.Branches P.ChallengeCipher =>
        P.prove t x.1 x.2 s.challenge s.challengeCoins s.proofCoins) args).trans eqProve
    have packed : ((Real.keys P t, Real.challengeCiphertexts P t s), Real.proofFor P t s) =
        ((pk,c), Real.proofFor Q t s') := Prod.ext args cert
    exact (congrArg
      (fun x : (Real.Branches (p.Keys i) × Real.Branches P.ChallengeCipher) × Proof i =>
        P.verify t x.1.1 x.1.2 x.2) packed).trans (eqVerify (Real.proofFor Q t s'))
  have condition : (t false = t true) ↔ k - table a = a := tied_iff table b k a
  rw [addr]
  split
  · rename_i h
    rw [ite_eq_left (condition.mp h)]
  · rename_i h
    rw [ite_eq_right (fun e => h (condition.mpr e))]
    exact congrArg Bool.not confirm

theorem average_tables (f : Tables (p.Keys i) (Q i) (V i) → ℝ) :
    (average (D.oracle.sample i) fun H => f (D.tables i H)) = 𝔼 H, f H := by
  calc
    _ = average (uniformOfFintype ((p.Keys i → p.Keys i) × (Q i → V i))) f := by
      rw [← AdaptiveProof.average_map, D.sample_tables i, uniformOfFintype_prod]
    _ = _ := AdaptiveProof.average_uniform f

section Completeness

variable [∀ j, Fintype (SC j)]
variable {w : ℕ} (mr : p.Keys i ↪ BitVec w) (pr : V i ↪ BitVec w) (decode : BitVec w → p.Keys i)

abbrev CompletenessClass (A : p.Matrix i) := ProofInterface.Admissible (p.Keys i) (Q i) (V i)
  (Statement (primitives p B i A)) (Witness (primitives p B i A)) (Proof i) w (relation (primitives p B i A))

variable (tests : ∀ A, CompletenessClass p B i (w := w) A)
variable {εcmp εsnd εzk : ℝ}
variable (secure : ∀ A, Satisfies (relation (primitives p B i A)) (B.proofSystem i A) (tests A) εcmp εsnd εzk)
variable (admitted : ∀ A k a b (x : (primitives p B i A).Challenge) (y : Real.Branches (primitives p B i A).ChallengeCoins),
  (tests A).completeness (Completeness.test (Q := Q i) k a b x y mr pr decode))

omit [∀ j, Fintype (SC j)] [Fintype R] in
theorem failureMass_le_direct
    (complete : ∀ A k a b (x : (primitives p B i A).Challenge)
      (y : Real.Branches (primitives p B i A).ChallengeCoins),
      let test := Completeness.test (Q := Q i) k a b x y mr pr decode
      Experiment.completenessError (B.proofSystem i A) test.pre test.select ≤ εcmp)
    (roundtrip : ∀ k, decode (mr k) = k) :
    failureMass p B D ports i ≤ 2 * εcmp := by
  let read (A : p.Matrix i) (b : Bool) (H : D.oracle.Table i)
      (σ : Real.SenderTape (primitives p B i A)) (ρ : Real.ReceiverTape (primitives p B i A)) :=
    if rejectsAt p B D ports i A H ρ σ b then (1 : ℝ) else 0
  have upper {X : Type} [Fintype X] (d : PMF X) (f : X → ℝ) (h : ∀ x, f x ≤ εcmp) :
      average d f ≤ εcmp :=
    (average_mono d h).trans_eq (average_const d _)
  have one (A : p.Matrix i) (b : Bool) (ρ : Real.ReceiverTape (primitives p B i A)) :
      (average (D.oracle.sample i) fun H => average (senderTape p B i A).eval fun σ => read A b H σ ρ) ≤ εcmp := by
    rw [AdaptiveProof.average_comm, senderTape_law]
    simp only [AdaptiveProof.average_bind, AdaptiveProof.average_map]
    apply upper
    intro x
    apply upper
    intro y
    let k := SenderLWE.normalKey A (receiverSeed p B i A ρ).1
    let a := (receiverSeed p B i A ρ).2
    let failure (tape : PC i) (H : Tables (p.Keys i) (Q i) (V i)) :=
      if Completeness.rejects (P := primitives p B i A) k a b x y (B.proofSystem i A) H tape then (1 : ℝ) else 0
    have pointwise (tape : PC i) (H : D.oracle.Table i) (w' : Real.Branches ((primitives p B i A).MessageCoins)) :
        read A b H ⟨x,y,tape,w'⟩ ρ = failure tape (D.tables i H) := by
      unfold read failure
      have same := rejectsAt_eq p B D ports i A H ρ ⟨x,y,tape,w'⟩ b
      change rejectsAt p B D ports i A H ρ ⟨x,y,tape,w'⟩ b =
        Completeness.rejects (P := primitives p B i A) k a b x y (B.proofSystem i A) (D.tables i H) tape at same
      rw [same]
    have ignore (tape : PC i) :
        (average (uniformOfFintype (Real.Branches (CoinsAt p i))) fun w' =>
          average (D.oracle.sample i) fun H => read A b H ⟨x,y,tape,w'⟩ ρ) = 𝔼 H, failure tape H := by
      have eq (w' : Real.Branches (CoinsAt p i)) :
          (average (D.oracle.sample i) fun H => read A b H ⟨x,y,tape,w'⟩ ρ) = 𝔼 H, failure tape H := by
        rw [show (fun H => read A b H ⟨x,y,tape,w'⟩ ρ) = (fun H => failure tape (D.tables i H)) from
          funext (fun H => pointwise tape H w')]
        exact average_tables p D i (failure tape)
      simp_rw [eq, average_const]
    simp_rw [ignore]
    change average (B.proofSystem i A).proverTape
      (fun tape => 𝔼 H : Tables (p.Keys i) (Q i) (V i),
        if Completeness.rejects (P := primitives p B i A) k a b x y (B.proofSystem i A) H tape then (1 : ℝ) else 0)
      ≤ εcmp
    rw [← Completeness.test_error_eq (P := primitives p B i A) k a b x y mr pr decode (B.proofSystem i A) roundtrip]
    exact complete A k a b x y
  have move (A : p.Matrix i) (b : Bool) :
      (average (D.oracle.sample i) fun H => average (senderTape p B i A).eval fun σ =>
        average (receiverTape p B i A).eval fun ρ => read A b H σ ρ) ≤ εcmp := by
    let h := D.oracle.sample i
    let s := (senderTape p B i A).eval
    let r := (receiverTape p B i A).eval
    calc
      _ = average h (fun H => average r (fun ρ => average s (fun σ => read A b H σ ρ))) :=
        congrArg (average h) (funext fun H => AdaptiveProof.average_comm s r _)
      _ = average r (fun ρ => average h (fun H => average s (fun σ => read A b H σ ρ))) :=
        AdaptiveProof.average_comm h r _
      _ ≤ _ := upper r _ (one A b)
  unfold failureMass
  apply expect_le univ_nonempty
  intro A _
  change (average (D.oracle.sample i) fun H => average (senderTape p B i A).eval fun σ =>
    average (receiverTape p B i A).eval fun ρ => ∑ b : Bool, read A b H σ ρ) ≤ _
  have avg_add {X : Type} [Fintype X] (d : PMF X) (f g : X → ℝ) :
      (average d fun x => f x + g x) = average d f + average d g := by
    simp only [ProofInterface.average, mul_add, sum_add_distrib]
  simp_rw [Fintype.sum_bool, avg_add]
  rw [two_mul]
  exact add_le_add (move A true) (move A false)

include pr tests secure admitted in
omit [Fintype R] in
theorem failureMass_le (roundtrip : ∀ k, decode (mr k) = k) :
    failureMass p B D ports i ≤ 2 * εcmp :=
  failureMass_le_direct p B D ports i mr pr decode
    (fun A k a b x y => (secure A).completeness _ (admitted A k a b x y)) roundtrip

end Completeness

omit [∀ j, Fintype (Q j)] [∀ j, Fintype (PC j)] [Fintype R] in
theorem actual_tape_correct
    (spacing : 2 * p.rows i * p.bound i < p.q i / 2 ^ p.packing i)
    (A : p.Matrix i) (H : D.oracle.Table i)
    (ρ : Real.ReceiverTape (primitives p B i A)) (σ : Real.SenderTape (primitives p B i A))
    (distinct : ∀ b, Real.addresses (PrimitivesAt (I p B D ports) i A H)
      (fromReceiver p B D ports i A H ρ) b false ≠
      Real.addresses (PrimitivesAt (I p B D ports) i A H) (fromReceiver p B D ports i A H ρ) b true)
    (good : ∀ b, rejectsAt p B D ports i A H ρ σ b = false) :
    CorrectTape (fromReceiver p B D ports i A H ρ) (fromSender p B D ports i A H σ) := by
  let P := PrimitivesAt (I p B D ports) i A H
  let r := fromReceiver p B D ports i A H ρ
  let s := fromSender p B D ports i A H σ
  let d (t : P.Challenge) (Y : P.ChallengeCoins) :=
    PackedRegev.decrypt_encrypt A (r.secret, fun j => ((r.error j).val : ZMod (p.q i)))
      (p.packing i) (p.bound i) (p.packing_pos i) t Y
      (fun j => (r.error j).val) (fun _ => rfl) (fun j => (r.error j).property) spacing
  refine ⟨?_, ?_, ?_⟩
  · intro b
    have h := good b
    unfold rejectsAt at h
    dsimp only at h ⊢
    rw [ite_eq_right (distinct b)] at h
    apply Bool.eq_true_of_not_eq_false
    intro false
    rw [false] at h
    cases h
  · intro b
    unfold Real.challengeCiphertexts
    rw [Real.chosen_key]
    exact d s.challenge (s.challengeCoins b)
  · intro b l r'
    unfold Real.messageCiphertexts
    rw [Real.chosen_key]
    exact PackedRegev.decrypt_encrypt A (r.secret, fun j => ((r.error j).val : ZMod (p.q i)))
      (p.packing i) (p.bound i) (p.packing_pos i) (Ideal.select l r' b) (s.messageCoins b)
      (fun j => (r.error j).val) (fun _ => rfl) (fun j => (r.error j).property) spacing

theorem raw_normal_gap_with_failure
    (spacing : 2 * p.rows i * p.bound i < p.q i / 2 ^ p.packing i) (unit : ‖ψ‖ = 1) :
    |rawAccept p B D ports i Z Adv ψ - normalAccept p B D ports i Z Adv ψ| ≤
      (Fintype.card (p.Keys i) : ℝ)⁻¹ + failureMass p B D ports i := by
  let tie (A : p.Matrix i) (ρ : Real.ReceiverTape (primitives p B i A)) (h : p.Keys i → p.Keys i) :=
    let seed := receiverSeed p B i A ρ
    if SenderLWE.normalKey A seed.1 - h seed.2 = seed.2 then (1 : ℝ) else 0
  let fail (A : p.Matrix i) (H : D.oracle.Table i) (ρ : Real.ReceiverTape (primitives p B i A))
      (σ : Real.SenderTape (primitives p B i A)) :=
    ∑ b : Bool, if rejectsAt p B D ports i A H ρ σ b then (1 : ℝ) else 0
  have pointwise (A : p.Matrix i) (H : D.oracle.Table i)
      (ρ : Real.ReceiverTape (primitives p B i A)) (σ : Real.SenderTape (primitives p B i A)) :
      |realScore p B D ports i Z Adv ψ A H ρ σ -
        fromTarget p B D ports i Z Adv ψ A H σ (SenderLWE.normalKey A (receiverSeed p B i A ρ).1)
          (receiverSeed p B i A ρ).2| ≤ tie A ρ (D.tables i H).1 + fail A H ρ σ := by
    let k := SenderLWE.normalKey A (receiverSeed p B i A ρ).1
    let a := (receiverSeed p B i A ρ).2
    have trivialBound : |realScore p B D ports i Z Adv ψ A H ρ σ -
        fromTarget p B D ports i Z Adv ψ A H σ k a| ≤ 1 := by
      have real : 0 ≤ realScore p B D ports i Z Adv ψ A H ρ σ ∧
          realScore p B D ports i Z Adv ψ A H ρ σ ≤ 1 := by
        unfold realScore
        simpa only [unit, one_pow] using accept_bounds Z Adv _ _ _ ψ
      have virt : 0 ≤ fromTarget p B D ports i Z Adv ψ A H σ k a ∧
          fromTarget p B D ports i Z Adv ψ A H σ k a ≤ 1 := by
        unfold fromTarget addressedScore
        simpa only [unit, one_pow] using accept_bounds Z Adv _ _ _ ψ
      exact abs_le.mpr ⟨by linarith [real.1, virt.2], by linarith [real.2, virt.1]⟩
    have pos : 0 ≤ fail A H ρ σ := sum_nonneg fun _ _ => by split <;> norm_num
    by_cases tied : k - (D.tables i H).1 a = a
    · apply trivialBound.trans
      change (1 : ℝ) ≤ (if k - (D.tables i H).1 a = a then 1 else 0) + fail A H ρ σ
      rw [ite_eq_left tied]
      linarith
    · by_cases good : ∀ b, rejectsAt p B D ports i A H ρ σ b = false
      · have hash : (show p.Keys i from (PrimitivesAt (I p B D ports) i A H).H a) = (D.tables i H).1 a :=
          (D.mr_table_apply i H a).symm
        have different : k - (show p.Keys i from (PrimitivesAt (I p B D ports) i A H).H a) ≠ a :=
          fun e => tied (by rw [← hash]; exact e)
        have ds (b : Bool) : Real.addresses (PrimitivesAt (I p B D ports) i A H)
            (fromReceiver p B D ports i A H ρ) b false ≠
            Real.addresses (PrimitivesAt (I p B D ports) i A H) (fromReceiver p B D ports i A H ρ) b true := by
          rw [address_key]
          exact (not_congr (tied_iff (PrimitivesAt (I p B D ports) i A H).H b k a)).mpr different
        rw [real_normal_good_of_tape p B D ports i Z Adv ψ A H ρ σ
          (actual_tape_correct p B D ports i spacing A H ρ σ ds good) different, sub_self, abs_zero]
        change (0 : ℝ) ≤ (if k - (D.tables i H).1 a = a then 1 else 0) + fail A H ρ σ
        rw [ite_eq_right tied, zero_add]
        exact pos
      · obtain ⟨b, h⟩ := not_forall.mp good
        have btrue : rejectsAt p B D ports i A H ρ σ b = true := Bool.eq_true_of_not_eq_false h
        have one : 1 ≤ fail A H ρ σ := by
          unfold fail
          let score (j : Bool) := if rejectsAt p B D ports i A H ρ σ j then (1 : ℝ) else 0
          calc
            _ = score b := by simp [score, btrue]
            _ ≤ ∑ j : Bool, score j :=
              single_le_sum (f := score) (fun j _ => by unfold score; split <;> norm_num) (mem_univ b)
        apply trivialBound.trans
        change (1 : ℝ) ≤ (if k - (D.tables i H).1 a = a then 1 else 0) + fail A H ρ σ
        rwa [ite_eq_right tied, zero_add]
  unfold rawAccept normalAccept
  refine (mean_gap_cost _ _ (fun A => average (D.oracle.sample i) fun H =>
    average (senderTape p B i A).eval fun σ =>
      average (receiverTape p B i A).eval fun ρ => tie A ρ (D.tables i H).1 + fail A H ρ σ) ?_).trans ?_
  · intro A
    exact average_gap_cost _ _ _ _ fun H =>
      average_gap_cost _ _ _ _ fun σ => average_gap_cost _ _ _ _ fun ρ => pointwise A H ρ σ
  · have avg_add {X : Type} [Fintype X] (d : PMF X) (f g : X → ℝ) :
        (average d fun x => f x + g x) = average d f + average d g := by
      simp only [ProofInterface.average, mul_add, sum_add_distrib]
    simp only [avg_add, expect_add_distrib]
    apply add_le_add _ le_rfl
    simp only [average_const]
    apply expect_le univ_nonempty
    intro A _
    rw [AdaptiveProof.average_comm]
    apply (average_mono _ (fun ρ => le_of_eq ?_)).trans_eq (average_const ..)
    rw [average_mr p D i]
    exact SenderProgramming.collision_density (SenderLWE.normalKey A (receiverSeed p B i A ρ).1)
      (receiverSeed p B i A ρ).2

omit [Fintype R] [∀ i, Fintype (Q i)] [∀ i, Fintype (PC i)] in
theorem packed_correct
    (spacing : 2 * p.rows i * p.bound i < p.q i / 2 ^ p.packing i)
    (A : p.Matrix i) (H : D.oracle.Table i)
    (complete : ∀ t σ, (PrimitivesAt (I p B D ports) i A H).verify t
      (Real.keys (PrimitivesAt (I p B D ports) i A H) t)
      (Real.challengeCiphertexts (PrimitivesAt (I p B D ports) i A H) t σ)
      (Real.proofFor (PrimitivesAt (I p B D ports) i A H) t σ) = true) :
    Real.Correct (PrimitivesAt (I p B D ports) i A H) := by
  refine ⟨complete, ?_, ?_⟩
  · intro s e x y
    exact PackedRegev.decrypt_encrypt A (s, fun r => ((e r).val : ZMod (p.q i)))
      (p.packing i) (p.bound i) (p.packing_pos i) x y
      (fun r => (e r).val) (fun _ => rfl) (fun r => (e r).property) spacing
  · intro s e x y
    exact PackedRegev.decrypt_encrypt A (s, fun r => ((e r).val : ZMod (p.q i)))
      (p.packing i) (p.bound i) (p.packing_pos i) x y
      (fun r => (e r).val) (fun _ => rfl) (fun r => (e r).property) spacing

/-- Compare the actual packed real experiment with the online honest wire replica.
The LWE term is the score gap of the reduction running the same native scheduler.
The unit mass of a possible early real collision is charged before the LWE hop. -/
theorem honest_to_replica (δ : ℚ) (hδ : 0 ≤ δ)
    (unit : ‖ψ‖ = 1) (correct : ∀ A H, Real.Correct (PrimitivesAt (I p B D ports) i A H)) :
    |(I p B D ports).realAccept i ∅ Z Adv ψ - replicaAccept p B D ports i Z Adv ψ| ≤
      (Fintype.card (p.Keys i) : ℝ)⁻¹ +
      SenderLWE.advantage (fieldNoise p B i) (reduction p B D ports i Z Adv ψ) +
      (2 * (PackedRegev.Columns (p.message i) (p.packing i) : ℝ) * (δ : ℝ) +
        2 * (𝔼 A : p.Matrix i, KeyDensity.badDensity A δ)) := by
  rw [realAccept_eq p B D ports i Z Adv ψ]
  have lwe :
      |normalAccept p B D ports i Z Adv ψ - labelledAccept p B D ports i Z Adv ψ| =
        SenderLWE.advantage (fieldNoise p B i) (reduction p B D ports i Z Adv ψ) := by
    unfold SenderLWE.advantage
    rw [reduction_normal, reduction_uniform]
  calc
    _ ≤ |rawAccept p B D ports i Z Adv ψ - normalAccept p B D ports i Z Adv ψ| +
        |normalAccept p B D ports i Z Adv ψ - labelledAccept p B D ports i Z Adv ψ| +
        |labelledAccept p B D ports i Z Adv ψ - replicaAccept p B D ports i Z Adv ψ| := by
      refine (abs_sub_le _ (labelledAccept p B D ports i Z Adv ψ) _).trans ?_
      exact add_le_add (abs_sub_le _ (normalAccept p B D ports i Z Adv ψ) _) le_rfl
    _ ≤ _ := by
      rw [lwe]
      exact add_le_add
        (add_le_add (raw_normal_gap p B D ports i Z Adv ψ correct unit) le_rfl)
        (payload_gap p B D ports i Z Adv ψ δ hδ unit)

omit [∀ j, Fintype (Q j)] in
open Cslib.Quantum in
/-- Bound the explicit LWE observer using one native bounded decision circuit
that implements its score uniformly over all matrix and target inputs. -/
theorem reduction_within
    (encode : Challenge (p.q i) (p.rows i) (p.dim i) ↪ List Bool)
    (inputLength : ℕ) (budget : OracleCircuit.Resources) {εlwe η : ℝ}
    (secure : DecisionWithin D.oracle i encode (fieldNoise p B i) inputLength budget εlwe)
    (test : NativeTest D.oracle i) (cost : test.within encode inputLength budget)
    (implements : ∀ c, |reduction p B D ports i Z Adv ψ c - test.score encode c| ≤ η) :
    SenderLWE.advantage (fieldNoise p B i) (reduction p B D ports i Z Adv ψ) ≤ εlwe + 2 * η := by
  have normal := average_gap_le (normalChallenge (fieldNoise p B i)) implements
  have uniform := average_gap_le uniformChallenge implements
  have assumption := secure test cost
  unfold SenderLWE.advantage at assumption ⊢
  calc
    _ ≤ |average (normalChallenge (fieldNoise p B i)) (reduction p B D ports i Z Adv ψ) -
        average (normalChallenge (fieldNoise p B i)) (test.score encode)| +
      |average (normalChallenge (fieldNoise p B i)) (test.score encode) -
        average uniformChallenge (test.score encode)| +
      |average uniformChallenge (reduction p B D ports i Z Adv ψ) -
        average uniformChallenge (test.score encode)| := by
      have outer := abs_sub_le (average (normalChallenge (fieldNoise p B i)) (reduction p B D ports i Z Adv ψ))
        (average uniformChallenge (test.score encode))
        (average uniformChallenge (reduction p B D ports i Z Adv ψ))
      rw [abs_sub_comm (average uniformChallenge (test.score encode))
        (average uniformChallenge (reduction p B D ports i Z Adv ψ))] at outer
      exact outer.trans (add_le_add (abs_sub_le _ (average (normalChallenge (fieldNoise p B i)) (test.score encode)) _) le_rfl)
    _ ≤ _ := by linarith

open Cslib.Quantum in
theorem honest_to_replica_within (δ : ℚ) (hδ : 0 ≤ δ)
    (unit : ‖ψ‖ = 1) (correct : ∀ A H, Real.Correct (PrimitivesAt (I p B D ports) i A H))
    (encode : Challenge (p.q i) (p.rows i) (p.dim i) ↪ List Bool)
    (inputLength : ℕ) (budget : OracleCircuit.Resources) {εlwe η : ℝ}
    (secure : DecisionWithin D.oracle i encode (fieldNoise p B i) inputLength budget εlwe)
    (test : NativeTest D.oracle i) (cost : test.within encode inputLength budget)
    (implements : ∀ c, |reduction p B D ports i Z Adv ψ c - test.score encode c| ≤ η) :
    |(I p B D ports).realAccept i ∅ Z Adv ψ - replicaAccept p B D ports i Z Adv ψ| ≤
      (Fintype.card (p.Keys i) : ℝ)⁻¹ + (εlwe + 2 * η) +
      (2 * (PackedRegev.Columns (p.message i) (p.packing i) : ℝ) * (δ : ℝ) +
        2 * (𝔼 A : p.Matrix i, KeyDensity.badDensity A δ)) := by
  refine (honest_to_replica p B D ports i Z Adv ψ δ hδ unit correct).trans ?_
  exact add_le_add
    (add_le_add le_rfl (reduction_within p B D ports i Z Adv ψ encode inputLength budget secure test cost implements))
    le_rfl

section Imperfect

variable [∀ j, Fintype (SC j)]
variable {w : ℕ} (mr : p.Keys i ↪ BitVec w) (pr : V i ↪ BitVec w) (decode : BitVec w → p.Keys i)
variable (cmp : ∀ A, CompletenessClass p B i (w := w) A)
variable {εcmp εsnd εzk : ℝ}
variable (proofSecure : ∀ A, Satisfies (relation (primitives p B i A)) (B.proofSystem i A) (cmp A) εcmp εsnd εzk)
variable (admitted : ∀ A k a b (x : (primitives p B i A).Challenge) (y : Real.Branches (primitives p B i A).ChallengeCoins),
  (cmp A).completeness (Completeness.test (Q := Q i) k a b x y mr pr decode))

include proofSecure admitted in
/-- The real honest experiment reaches the ideal wire replica with one LWE
hop, two fixed-orientation completeness tests, one collision charge and
two payload ciphertext replacements. -/
theorem honest_to_replica_adaptive (δ : ℚ) (hδ : 0 ≤ δ)
    (unit : ‖ψ‖ = 1) (spacing : 2 * p.rows i * p.bound i < p.q i / 2 ^ p.packing i)
    (roundtrip : ∀ k, decode (mr k) = k) :
    |(I p B D ports).realAccept i ∅ Z Adv ψ - replicaAccept p B D ports i Z Adv ψ| ≤
      (Fintype.card (p.Keys i) : ℝ)⁻¹ + 2 * εcmp +
      SenderLWE.advantage (fieldNoise p B i) (reduction p B D ports i Z Adv ψ) +
      (2 * (PackedRegev.Columns (p.message i) (p.packing i) : ℝ) * (δ : ℝ) +
        2 * (𝔼 A : p.Matrix i, KeyDensity.badDensity A δ)) := by
  rw [realAccept_eq p B D ports i Z Adv ψ]
  have lwe :
      |normalAccept p B D ports i Z Adv ψ - labelledAccept p B D ports i Z Adv ψ| =
        SenderLWE.advantage (fieldNoise p B i) (reduction p B D ports i Z Adv ψ) := by
    unfold SenderLWE.advantage
    rw [reduction_normal, reduction_uniform]
  calc
    _ ≤ |rawAccept p B D ports i Z Adv ψ - normalAccept p B D ports i Z Adv ψ| +
        |normalAccept p B D ports i Z Adv ψ - labelledAccept p B D ports i Z Adv ψ| +
        |labelledAccept p B D ports i Z Adv ψ - replicaAccept p B D ports i Z Adv ψ| := by
      refine (abs_sub_le _ (labelledAccept p B D ports i Z Adv ψ) _).trans ?_
      exact add_le_add (abs_sub_le _ (normalAccept p B D ports i Z Adv ψ) _) le_rfl
    _ ≤ _ := by
      rw [lwe]
      refine add_le_add (add_le_add ?_ le_rfl) (payload_gap p B D ports i Z Adv ψ δ hδ unit)
      exact (raw_normal_gap_with_failure p B D ports i Z Adv ψ spacing unit).trans
        (add_le_add le_rfl (failureMass_le p B D ports i mr pr decode cmp proofSecure admitted roundtrip))

include proofSecure admitted in
open Cslib.Quantum in
theorem honest_to_replica_adaptive_within (δ : ℚ) (hδ : 0 ≤ δ)
    (unit : ‖ψ‖ = 1) (spacing : 2 * p.rows i * p.bound i < p.q i / 2 ^ p.packing i)
    (roundtrip : ∀ k, decode (mr k) = k)
    (encode : Challenge (p.q i) (p.rows i) (p.dim i) ↪ List Bool)
    (inputLength : ℕ) (budget : OracleCircuit.Resources) {εlwe η : ℝ}
    (lwe : DecisionWithin D.oracle i encode (fieldNoise p B i) inputLength budget εlwe)
    (test : NativeTest D.oracle i) (cost : test.within encode inputLength budget)
    (implements : ∀ c, |reduction p B D ports i Z Adv ψ c - test.score encode c| ≤ η) :
    |(I p B D ports).realAccept i ∅ Z Adv ψ - replicaAccept p B D ports i Z Adv ψ| ≤
      (Fintype.card (p.Keys i) : ℝ)⁻¹ + 2 * εcmp + (εlwe + 2 * η) +
      (2 * (PackedRegev.Columns (p.message i) (p.packing i) : ℝ) * (δ : ℝ) +
        2 * (𝔼 A : p.Matrix i, KeyDensity.badDensity A δ)) := by
  refine (honest_to_replica_adaptive p B D ports i Z Adv ψ mr pr decode cmp proofSecure admitted
    δ hδ unit spacing roundtrip).trans ?_
  exact add_le_add
    (add_le_add le_rfl (reduction_within p B D ports i Z Adv ψ encode inputLength budget lwe test cost implements))
    le_rfl

end Imperfect

end

end EchoOT.HonestSimulation.Packed
