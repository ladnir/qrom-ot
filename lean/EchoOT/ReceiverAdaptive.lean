module

public import EchoOT.AdaptiveProof
public import EchoOT.ReceiverSwitch

/-!
# The true proof switch in the corrupt-receiver replay

The sender receives the first flight, reads the two MR19 entries, and constructs
the witness for its two actual ciphertexts. The generic proof call is followed by
the same echo, offer, encryption and terminal stages used in the ciphertext switches.
-/

public section

namespace EchoOT.ReceiverSwitch

open Finset
open ReceiverPrefix (Setup Key)
open ProofInterface (average)
open Cslib.Probability.PMF
open scoped BigOperators Classical

variable {q N n m ℓ g width : ℕ} [Fact q.Prime]
variable {Q V Z E L T U M Proof PC SC : Type}
variable [Fintype Q] [Fintype Z] [Fintype E] [Fintype L] [Fintype T]

namespace Replay

variable (R : EchoReplay q N n m ℓ g width Q Z E L T Proof)

private def finishTail (packet : Packet q n m g Proof) (e : E) (offer : Option L)
    (notice : PayloadNotice (Cipher q n ℓ g)) : AdaptiveProof.Tail (Address q N Q) Z width :=
  .observe (R.suffix packet e offer notice) fun t => .terminal (R.accepts packet e offer notice t)

private noncomputable def echoTail (A : Setup q N n) (D : ZMod q) (p : Real.Branches (Key q N))
    (mode : Mode) (h mask : Bool) (packet : Packet q n m g Proof)
    (e : E) (choice : Option Bool) : AdaptiveProof.Tail (Address q N Q) Z width :=
  match choice with
  | none => R.finishTail packet e none (R.failedEchoNotice e)
  | some b => .observe (R.offers packet e) fun l =>
    match R.offer l with
    | none => R.finishTail packet e (some l) (R.missingOffer l).notice
    | some inputs => .sample (pairLaw A D p g h mask (payloadMessages mode b 0 inputs))
      fun c => R.finishTail packet e (some l) (.sent c)

private theorem echoTail_score (A : Setup q N n) (D : ZMod q) (p : Real.Branches (Key q N))
    (mode : Mode) (h mask : Bool) (packet : Packet q n m g Proof)
    (e : E) (choice : Option Bool) (G : Address q N Q → BitVec width) (ψ : Wires q N Q Z width) :
    (R.echoTail A D p mode h mask packet e choice).score G ψ =
      R.afterEcho A D p mode h mask G packet e choice ψ := by
  cases choice with
  | none => rfl
  | some b =>
    simp only [echoTail, AdaptiveProof.Tail.score, afterEcho]
    apply sum_congr rfl
    intro l _
    cases R.offer l <;> rfl

/-- A continuation starts with the actual public packet. Its internal sender state
keeps the common challenge, which the echo schedule does not receive. -/
noncomputable def commonTail (A : Setup q N n) (D : ZMod q) (p : Real.Branches (Key q N))
    (packet : Packet q n m g Proof) (visible : Bits m) : AdaptiveProof.Tail (Address q N Q) Z width :=
  .observe (R.echoes packet) fun e =>
    R.echoTail A D p .common false false packet e (echoChoice .common false visible visible (R.echo e))

theorem commonTail_score (A : Setup q N n) (D : ZMod q) (p : Real.Branches (Key q N))
    (packet : Packet q n m g Proof) (visible hidden : Bits m)
    (G : Address q N Q → BitVec width) (ψ : Wires q N Q Z width) :
    (R.commonTail A D p packet visible).score G ψ =
      ∑ e, R.afterEcho A D p .common false false G packet e
        (echoChoice .common false visible hidden (R.echo e))
        (MeasuredQueries.branch G ψ (R.echoes packet) e) := by
  simp only [commonTail, AdaptiveProof.Tail.score, echoTail_score]
  apply sum_congr rfl
  intro e _
  cases R.echo e <;> rfl

end Replay

/-- Read exactly the two addresses of an issued first flight. No entry is read for an
absent or colliding packet, and the trusted script has no write permission. -/
@[expose] def commonRequest (A : Setup q N n) (D : ZMod q)
    (w : PackedWitness N m g) (first : ReceiverPrefix.FirstFlight q N) :
    ProofInterface.Action (Key q N) (Key q N) false
      (Option (ProofInterface.TrueRequest (packedRelation A D : Statement q N n m g → _))) :=
  match first with
  | none => .done none
  | some t =>
    if t false = t true then .done none
    else .read (t false) fun left => .read (t true) fun right =>
      .done (some (honestProofRequest A D t (fun b => t b + if b then left else right) w))

theorem commonRequest_within (A : Setup q N n) (D : ZMod q)
    (w : PackedWitness N m g) (first : ReceiverPrefix.FirstFlight q N) :
    (commonRequest A D w first).within 2 := by
  cases first with
  | none => trivial
  | some t =>
    by_cases equal : t false = t true <;>
      simp [commonRequest, equal, ProofInterface.Action.within]

theorem commonRequest_run (A : Setup q N n) (D : ZMod q) (w : PackedWitness N m g)
    (first : ReceiverPrefix.FirstFlight q N) (H : ReceiverPrefix.Table q N) :
    ((commonRequest A D w first).run H).1 =
      first.bind fun t => if t false = t true then none
        else some (honestProofRequest A D t (ReceiverPrefix.reconstructedKeys H t) w) := by
  cases first with
  | none => rfl
  | some t =>
    by_cases equal : t false = t true
    · simp [commonRequest, equal, ProofInterface.Action.run]
    · simp only [commonRequest, equal, ↓reduceIte, ProofInterface.Action.run, Option.bind]
      have keyLaw : (fun b => t b + if b then H (t false) else H (t true)) =
          ReceiverPrefix.reconstructedKeys H t := by
        funext b
        cases b <;> rfl
      rw [keyLaw]

section Test

variable [Fintype M] [Fintype U]
variable (pre : ProofInterface.Prefix (Key q N) Q V Z M width)
  (first : M → ReceiverPrefix.FirstFlight q N)
  (replay : M → EchoReplay q N n m ℓ g width Q Z E L T Proof)
  (noSecond : ProofInterface.Continuation (Key q N) Q Z M U (Statement q N n m g) Proof width)
  (A : Setup q N n) (D : ZMod q)

@[expose] noncomputable def adaptiveTest (w : PackedWitness N m g) :
    AdaptiveProof.Test (Key q N) Q V (Statement q N n m g) (PackedWitness N m g) Proof Z M width
      (packedRelation A D) where
  before := pre
  prepare := fun history => commonRequest A D w (first history)
  after := fun history issued =>
    match issued with
    | none => .observe (noSecond.schedule history none) fun u => .terminal (noSecond.accepts history none u)
    | some (I, π) => (replay history).commonTail A D I.2.1 (I.2.2, π) w.1

theorem adaptiveTest_within (w : PackedWitness N m g) (budget tail : ℕ)
    (allowance : MeasuredQueries.queries pre.schedule + 2 + tail ≤ budget)
    (tailBound : ∀ history issued,
      ((adaptiveTest pre first replay noSecond A D w).after history issued).within tail) :
    (adaptiveTest pre first replay noSecond A D w).within budget :=
  ⟨2, tail, allowance, fun history => commonRequest_within A D w (first history), tailBound⟩

variable [DecidableEq Q]
variable (S : ProofInterface.Scheme Q V (Statement q N n m g) (PackedWitness N m g) Proof PC SC)
  (H : ProofInterface.Tables (Key q N) Q V)

private theorem simulated_history (w : PackedWitness N m g) (tape : SC) (history : M) :
    AdaptiveProof.onHistory (adaptiveTest pre first replay noSecond A D w)
        (fun i _ => S.simulate i tape) H history =
      match first history with
      | none => noSecond.accept (H.encode pre.mr pre.proof) history none (pre.branch H history)
      | some t =>
        if t false = t true then
          noSecond.accept (H.encode pre.mr pre.proof) history none (pre.branch H history)
        else
          let p := ReceiverPrefix.reconstructedKeys H.1 t
          let c := fun b => PackedRegev.encrypt A D (p b) g w.1 (w.2 b)
          afterPacket (replay history) S pre.mr pre.proof A D H t false (pre.branch H history)
            .common false w.1 w.1 c tape := by
  simp only [AdaptiveProof.onHistory, adaptiveTest, commonRequest_run]
  cases first history with
  | none => rfl
  | some t =>
    by_cases equal : t false = t true
    · simp only [Option.bind, equal, ↓reduceIte]
      rfl
    · simp only [Option.bind, equal, ↓reduceIte, honestProofRequest,
        ProofInterface.Experiment.issue, afterPacket, simulatePacket, ProofInterface.simulateOn]
      exact Replay.commonTail_score (replay history) A D _ _ w.1 w.1 _ _

variable [Fintype SC]

private theorem common_score_tape (h : Bool) (t : Real.Branches (Key q N)) (ψ : Wires q N Q Z width)
    (R : EchoReplay q N n m ℓ g width Q Z E L T Proof) :
    run R S pre.mr pre.proof A D H t h ψ .common false false =
      average (uniformOfFintype (PackedWitness N m g)) fun w =>
        average S.simTape fun tape =>
          let p := ReceiverPrefix.reconstructedKeys H.1 t
          let c := fun b => PackedRegev.encrypt A D (p b) g w.1 (w.2 b)
          afterPacket R S pre.mr pre.proof A D H t false ψ .common false w.1 w.1 c tape := by
  rw [run_common_relabel R S pre.mr pre.proof A D H t h ψ false]
  unfold run
  let p := ReceiverPrefix.reconstructedKeys H.1 t
  rw [show uniformOfFintype (PackedWitness N m g) =
      (uniformOfFintype (Bits m)).bind (fun r =>
        (uniformOfFintype (Real.Branches (Coins N m g))).map (r, ·)) from
      (uniformOfFintype_prod (Bits m) (Real.Branches (Coins N m g))).symm]
  rw [AdaptiveProof.average_bind]
  apply congrArg (average (uniformOfFintype (Bits m)))
  funext visible
  have forget (hidden : Bits m) (c : Real.Branches (Cipher q n m g)) (tape : SC) :
      afterPacket R S pre.mr pre.proof A D H t false ψ .common false visible hidden c tape =
        afterPacket R S pre.mr pre.proof A D H t false ψ .common false visible visible c tape := by
    unfold afterPacket
    dsimp only
    apply sum_congr rfl
    intro e _
    cases R.echo e <;> rfl
  simp_rw [challengeMessages, forget, ProofInterface.average_const, pairLaw_unmasked, AdaptiveProof.average_map]

/-- At each table pair, the staged generic simulated proof game is exactly the common
endpoint of the ciphertext comparison. This holds on the original retained workspace. -/
theorem staged_simulated_eq (δ : ℚ) :
    (average (uniformOfFintype (PackedWitness N m g)) fun w =>
      AdaptiveProof.atTable (adaptiveTest pre first replay noSecond A D w)
        S.simTape (fun i _ => S.simulate i) H) =
      firstScore S pre first replay noSecond A D H δ .common := by
  unfold AdaptiveProof.atTable firstScore
  rw [AdaptiveProof.average_sum]
  apply sum_congr rfl
  intro history _
  simp_rw [simulated_history]
  unfold historyScore
  cases first history with
  | none => simp only [ProofInterface.average_const]
  | some t =>
    by_cases equal : t false = t true
    · simp only [equal, ↓reduceIte, ProofInterface.average_const]
    · simp only [equal, ↓reduceIte]
      exact (common_score_tape pre A D S H _ t (pre.branch H history) (replay history)).symm

variable [Fintype V] [Nonempty V] [Fintype PC]

/-- The real proof endpoint on the staged OT replay. The trace uses the same initial
table pair and two charged key reads as its simulated proof comparison. -/
@[expose] noncomputable def honestReplay : ℝ :=
  average (uniformOfFintype (PackedWitness N m g)) fun w =>
    AdaptiveProof.game (adaptiveTest pre first replay noSecond A D w) S.proverTape S.prove

theorem honestReplay_gap (δ : ℚ)
    (tests : AdaptiveProof.Admissible (Key q N) Q V (Statement q N n m g) (PackedWitness N m g)
      Proof width (packedRelation A D)) {εzk : ℝ}
    (secure : AdaptiveProof.ZeroKnowledge (packedRelation A D) S tests εzk)
    (admitted : ∀ w, tests.allows (adaptiveTest pre first replay noSecond A D w)) :
    |honestReplay pre first replay noSecond A D S -
      𝔼 H : ProofInterface.Tables (Key q N) Q V,
        firstScore S pre first replay noSecond A D H δ .common| ≤ εzk := by
  have equivalent :
      (𝔼 H : ProofInterface.Tables (Key q N) Q V,
        firstScore S pre first replay noSecond A D H δ .common) =
        average (uniformOfFintype (PackedWitness N m g)) (fun w =>
          AdaptiveProof.game (adaptiveTest pre first replay noSecond A D w)
            S.simTape (fun i _ => S.simulate i)) := by
    unfold AdaptiveProof.game
    simp_rw [← staged_simulated_eq pre first replay noSecond A D S]
    simp only [← AdaptiveProof.average_uniform]
    exact AdaptiveProof.average_comm (uniformOfFintype (ProofInterface.Tables (Key q N) Q V))
      (uniformOfFintype (PackedWitness N m g)) _
  rw [equivalent]
  unfold honestReplay
  exact ProofInterface.average_gap_le _ fun w =>
    secure (adaptiveTest pre first replay noSecond A D w) (admitted w)

end Test

section Sampled

variable [Fintype M] [Fintype U] [DecidableEq Q] [Fintype V] [Nonempty V]
variable [Fintype PC] [Fintype SC]
variable (schemeFor : Setup q N n → ProofInterface.Scheme Q V (Statement q N n m g)
    (PackedWitness N m g) Proof PC SC)
  (preFor : Setup q N n → ProofInterface.Prefix (Key q N) Q V Z M width)
  (firstFor : Setup q N n → M → ReceiverPrefix.FirstFlight q N)
  (replayFor : Setup q N n → M → EchoReplay q N n m ℓ g width Q Z E L T Proof)
  (noSecondFor : Setup q N n →
    ProofInterface.Continuation (Key q N) Q Z M U (Statement q N n m g) Proof width)
  (D : ZMod q) (δ : ℚ)

@[expose] noncomputable def honestScore : ℝ :=
  𝔼 A : Setup q N n, honestReplay (preFor A) (firstFor A) (replayFor A) (noSecondFor A) A D (schemeFor A)

/-- One finite hybrid from the genuine flight-two proof through the split simulated
endpoint. The exact staged replay equality connects the proof and ciphertext switches.
The only exceptional prefix term is the measured two-key event. -/
theorem honest_to_split_gap (hδ : 0 ≤ δ)
    (tests : (A : Setup q N n) → AdaptiveProof.Admissible (Key q N) Q V (Statement q N n m g)
      (PackedWitness N m g) Proof width (packedRelation A D)) {εzk : ℝ}
    (secure : ∀ A, AdaptiveProof.ZeroKnowledge (packedRelation A D) (schemeFor A) (tests A) εzk)
    (admitted : ∀ A w, (tests A).allows
      (adaptiveTest (preFor A) (firstFor A) (replayFor A) (noSecondFor A) A D w)) :
    |honestScore schemeFor preFor firstFor replayFor noSecondFor D -
      acceptScore schemeFor preFor firstFor replayFor noSecondFor D δ .split| ≤
        εzk + jointBadProbability preFor firstFor δ + switchCost m ℓ g δ := by
  let realGame := honestScore schemeFor preFor firstFor replayFor noSecondFor D
  let middle := acceptScore schemeFor preFor firstFor replayFor noSecondFor D δ .common
  let idealGame := acceptScore schemeFor preFor firstFor replayFor noSecondFor D δ .split
  have zk : |realGame - middle| ≤ εzk := by
    unfold realGame honestScore middle acceptScore
    rw [← expect_sub_distrib]
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun A _ => ?_)
    exact honestReplay_gap (preFor A) (firstFor A) (replayFor A) (noSecondFor A)
      A D (schemeFor A) δ (tests A) (secure A) (admitted A)
  have switches := acceptScore_gap schemeFor preFor firstFor replayFor noSecondFor D δ hδ
  simpa only [add_assoc] using (abs_sub_le realGame middle idealGame).trans (add_le_add zk switches)

end Sampled

end EchoOT.ReceiverSwitch
