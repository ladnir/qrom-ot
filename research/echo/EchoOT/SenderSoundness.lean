module

public import EchoOT.AdaptiveProof
public import EchoOT.DomainQuery
public import EchoOT.SenderProgramming
public import EchoOT.SenderSim
import all EchoOT.DomainQuery
import all EchoOT.Real
import all EchoOT.SenderSim

/-!
# Adaptive soundness in the corrupt-sender replay

The proof challenger supplies the same fresh proof table throughout. The receiver's MR19
tables can be selected adaptively from the measured history and the other fixed private
tapes. The reduction implements those tables locally, so the soundness observer keeps
every live proof query even on a superposition of domain labels. The accepted proof is
then followed by an echo, a measured payload schedule, and the same terminal observation.
-/

public section

namespace EchoOT.SenderSoundness

open Cslib.Quantum Finset
open scoped BigOperators Classical

abbrev Address (K Q : Type) := K ⊕ Q
abbrev Workspace (K Q Z : Type) (w : ℕ) [Fintype K] [Fintype Q] [Fintype Z] :=
  Hybrid.Registers (Address K Q) w Z

/-- At every query the current MR19 table is a function of the prior measured history.
It can depend on fixed private tapes and the base MR19 table. The proof table reaches
the observer through its coherent gate. -/
inductive Prefix (K Q Z : Type) (w : ℕ) [Fintype K] [Fintype Q] [Fintype Z] :
    (T : Type) → [Fintype T] → Type 1
  | start : Prefix K Q Z w Unit
  | localStep {T O : Type} [history : Fintype T] [outputs : Fintype O]
      (prior : Prefix K Q Z w T)
      (emit : Interaction.Activation O T (MeasuredQueries.Basis (Address K Q) w Z)) :
      Prefix K Q Z w (T × O)
  | slot {T O : Type} [history : Fintype T] [outputs : Fintype O]
      (prior : Prefix K Q Z w T) (mr : T → K → K)
      (prepare : T → Workspace K Q Z w →ₗᵢ[ℂ] Workspace K Q Z w)
      (emit : Interaction.Activation O T (MeasuredQueries.Basis (Address K Q) w Z)) :
      Prefix K Q Z w (T × O)

namespace Prefix

variable {K Q V Z : Type} {w : ℕ} [Fintype K] [Fintype Q] [Fintype Z]

@[expose] def queries {T : Type} [Fintype T] : Prefix K Q Z w T → ℕ
  | .start => 0
  | .localStep (history := _) (outputs := _) p _ => queries p
  | .slot (history := _) (outputs := _) p _ _ _ => queries p + 1

@[expose] noncomputable def branch {T : Type} [Fintype T]
    (mrCode : K ↪ BitVec w) (proofCode : V ↪ BitVec w) (G : Q → V)
    (ψ : Workspace K Q Z w) : Prefix K Q Z w T → T → Workspace K Q Z w
  | .start, () => ψ
  | .localStep (history := _) (outputs := _) p emit, (t, o) =>
    ClassicalPort.residual o (emit t (branch mrCode proofCode G ψ p t))
  | .slot (history := _) (outputs := _) p mr prepare emit, (t, o) =>
    ClassicalPort.residual o (emit t (Hybrid.queryGate
      (ProofInterface.Tables.encode (mr t, G) mrCode proofCode)
        (prepare t (branch mrCode proofCode G ψ p t))))

@[expose] def proofAddress : Address K Q → Option (Address K Q)
  | .inl _ => none
  | .inr q => some (.inr q)

@[expose] def localMR (mrCode : K ↪ BitVec w) (H : K → K) : Address K Q → BitVec w :=
  Sum.elim (mrCode ∘ H) (fun _ => 0)

omit [Fintype K] [Fintype Q] in
theorem table_eq (mrCode : K ↪ BitVec w) (proofCode : V ↪ BitVec w)
    (H H' : K → K) (G : Q → V) :
    DomainQuery.table proofAddress (localMR mrCode H) (ProofInterface.Tables.encode (H', G) mrCode proofCode) =
      ProofInterface.Tables.encode (H, G) mrCode proofCode := by
  funext a
  cases a <;> rfl

variable [DecidableEq K] [DecidableEq Q]

/-- Fold the known MR19 path into local gates. Each slot uses one proof-oracle call,
with an inert dummy target on the MR19 part of the superposition. -/
@[expose] noncomputable def lower {T : Type} [Fintype T] (dummy : K) (mrCode : K ↪ BitVec w) :
    Prefix K Q Z w T → MeasuredQueries.Schedule (Address K Q) w (DomainQuery.Logical (Address K Q) Z w) T
  | .start => .start
  | .localStep (history := _) (outputs := _) p emit =>
    .localStep (lower dummy mrCode p) (fun t => DomainQuery.liftEmit (emit t))
  | .slot (history := _) (outputs := _) p mr prep emit =>
    .slot (lower dummy mrCode p)
      (fun t => (DomainQuery.route (.inl dummy) proofAddress).comp (DomainQuery.liftOp (prep t)))
      (fun t => (DomainQuery.liftEmit (emit t)).comp
        (DomainQuery.finish (.inl dummy) proofAddress (localMR mrCode (mr t))))

theorem queries_lower {T : Type} [Fintype T] (dummy : K) (mrCode : K ↪ BitVec w)
    (p : Prefix K Q Z w T) :
    MeasuredQueries.queries (p.lower dummy mrCode) = p.queries := by
  induction p <;> simp_all [lower, queries, MeasuredQueries.queries]

theorem branch_lower {T : Type} [Fintype T] (dummy : K)
    (mrCode : K ↪ BitVec w) (proofCode : V ↪ BitVec w) (H : ProofInterface.Tables K Q V)
    (c : ℂ) (ψ : Workspace K Q Z w) (p : Prefix K Q Z w T) (t : T) :
    MeasuredQueries.branch (H.encode mrCode proofCode)
      (DomainQuery.attach (.inl dummy : Address K Q) c ψ) (p.lower dummy mrCode) t =
        DomainQuery.attach (.inl dummy : Address K Q) c (p.branch mrCode proofCode H.2 ψ t) := by
  induction p with
  | start => rfl
  | localStep p emit ih =>
    obtain ⟨t, o⟩ := t
    simp only [lower, branch, MeasuredQueries.branch, ih, DomainQuery.emit_attach]
  | slot p mr prep emit ih =>
    obtain ⟨t, o⟩ := t
    simp only [lower, branch, MeasuredQueries.branch, ih]
    let prior := p.branch mrCode proofCode H.2 ψ t
    let dummyAddress : Address K Q := .inl dummy
    let physical := H.encode mrCode proofCode
    let known := localMR (Q := Q) mrCode (mr t)
    change ClassicalPort.residual o (DomainQuery.liftEmit (emit t)
      (DomainQuery.finish dummyAddress proofAddress known
        (Hybrid.queryGate physical (DomainQuery.route dummyAddress proofAddress
          (DomainQuery.liftOp (prep t) (DomainQuery.attach dummyAddress c prior)))))) = _
    rw [DomainQuery.lift_attach, DomainQuery.signal, DomainQuery.emit_attach]
    rw [table_eq]

end Prefix

section Flight

variable {K : Type} [AddCommGroup K] {P : Real.Primitives K} {mr : K → K}

/-- On a valid dual-normal first flight, both decoders are available. The bit is private
to the honest receiver. The confirmation statement uses the keys at these exact addresses. -/
structure Keys (P : Real.Primitives K) (mr : K → K) where
  addresses : Real.Branches K
  choice : Bool
  secret : Real.Branches P.Secret
  distinct : addresses false ≠ addresses true

@[expose] def Keys.key (ctx : Keys P mr) (b : Bool) : K :=
  ctx.addresses b + mr (ctx.addresses (!b))

@[expose] def Keys.dualNormal (ctx : Keys P mr) : Prop :=
  ∀ b, ∃ e, ctx.key b = P.normalKey (ctx.secret b) e

@[expose] def Keys.statement (ctx : Keys P mr) (c : Real.Branches P.ChallengeCipher) :
    ProofInterface.Statement P :=
  (ctx.addresses, ctx.key, c)

/-- The prefix stops when the challenge was delivered, when a failure was delivered,
or when the caller finished without delivery. Only the first case submits a proof. -/
inductive Frame (P : Real.Primitives K) (mr : K → K)
  | withheld
  | abort
  | confirmation (ctx : Keys P mr) (ciphertext : Real.Branches P.ChallengeCipher) (proof : P.Proof)

@[expose] def Frame.submit : Frame P mr → Option (ProofInterface.Statement P × P.Proof)
  | .withheld | .abort => none
  | .confirmation ctx c π => some (ctx.statement c, π)

@[expose] def Frame.dualNormal : Frame P mr → Prop
  | .withheld | .abort => True
  | .confirmation ctx _ _ => ctx.dualNormal

/-- Move the same decoded frame to the actual MR19 table. Neither the delivered
packet nor the retained secrets depend on this retyping. -/
@[expose] def Frame.rebind (current : K → K) : Frame P mr → Frame P current
  | .withheld => .withheld
  | .abort => .abort
  | .confirmation ctx c π => .confirmation ⟨ctx.addresses, ctx.choice, ctx.secret, ctx.distinct⟩ c π

inductive PayloadFrame (P : Real.Primitives K)
  | withheld
  | abort
  | payload (ciphertext : Real.Branches P.MessageCipher)

inductive OutcomeMode
  | selected
  | extracted

/-- The extracted endpoint always computes the echo with secret zero. -/
@[expose] def echo (ctx : Keys P mr) (c : Real.Branches P.ChallengeCipher) (mode : OutcomeMode) :
    P.Challenge :=
  let b := match mode with | .selected => ctx.choice | .extracted => false
  P.decC (ctx.secret b) (c b)

/-- This is the only correctness premise of the soundness switch. It applies to every
encryption tape in a valid opening, even one chosen by a corrupt sender. -/
@[expose] def ChallengeCorrect (P : Real.Primitives K) : Prop :=
  ∀ s e r coins, P.decC s (P.encC (P.normalKey s e) r coins) = r

theorem echo_eq (correct : ChallengeCorrect P) (ctx : Keys P mr) (normalKeys : ctx.dualNormal)
    (c : Real.Branches P.ChallengeCipher)
    (opening : ProofInterface.language (ProofInterface.relation P) (ctx.statement c)) :
    echo ctx c .selected = echo ctx c .extracted := by
  obtain ⟨⟨r, coins⟩, valid⟩ := opening
  have dec (b : Bool) : P.decC (ctx.secret b) (c b) = r := by
    obtain ⟨e, normal⟩ := normalKeys b
    have packet : c b = P.encC (ctx.key b) r (coins b) := valid b
    have key : ctx.key b = P.normalKey (ctx.secret b) e := normal
    rw [packet, key, correct]
  exact (dec ctx.choice).trans (dec false).symm

/-- The corrupt-sender ideal input does not use the receiver's choice.
No validity or encryption witness is required for the two final ciphertexts. -/
@[expose] def extractedInput (P : Real.Primitives K) (sk : Real.Branches P.Secret) :
    PayloadFrame P → Option (Ideal.Input P.Message)
  | .withheld => none
  | .abort => some .abort
  | .payload t => some (.offer (P.decM (sk false) (t false)) (P.decM (sk true) (t true)))

@[expose] def lastOutput (P : Real.Primitives K) (sk : Real.Branches P.Secret) (b : Bool)
    (mode : OutcomeMode) (f : PayloadFrame P) : Option (Ideal.Output P.Message) :=
  match mode with
  | .selected =>
    match f with
    | .withheld => none
    | .abort => some .aborted
    | .payload t => some (.received (P.decM (sk b) (t b)))
  | .extracted =>
    (extractedInput P sk f).bind fun cmd =>
      let chosen := (Ideal.inputStep 1 (.choose b) (Ideal.initial P.Message {0})).2
      let received := (Ideal.inputStep 0 cmd chosen).2
      (Ideal.inputStep 1 .poll (Ideal.scheduleStep .release received).2).1

omit [AddCommGroup K] in
/-- The last packet is arbitrary. The honest receiver's final view agrees with the
actual ideal input, release, and poll through each of the three delivery cases. -/
theorem lastOutput_eq (P : Real.Primitives K) (sk : Real.Branches P.Secret) (b : Bool)
    (f : PayloadFrame P) :
    lastOutput P sk b .selected f = lastOutput P sk b .extracted f := by
  cases f <;> cases b <;> rfl

omit [AddCommGroup K] in
theorem lastOutput_deliver (P : Real.Primitives K) (sk : Real.Branches P.Secret) (b : Bool)
    (f : PayloadFrame P) :
    lastOutput P sk b .extracted f =
      match f with
      | .withheld => none
      | .abort => SenderSim.deliver P sk b none
      | .payload t => SenderSim.deliver P sk b (some t) := by
  cases f <;> rfl

variable {Q V SC : Type} [DecidableEq Q]
variable (S : ProofInterface.Scheme Q V (ProofInterface.Statement P) (ProofInterface.Witness P)
  P.Proof P.ProofCoins SC)

@[expose] def verify (proofTable : Q → V) (ctx : Keys P mr)
    (c : Real.Branches P.ChallengeCipher) (π : P.Proof) : Bool :=
  ((S.verify (ctx.statement c) π).run proofTable).1

/-- The public verifier checks the exact delivered instance on the current table.
Its reads do not change what subsequent verification or coherent calls observe. -/
theorem verify_preserves (H : ProofInterface.Tables K Q V) (ctx : Keys P H.1)
    (c : Real.Branches P.ChallengeCipher) (π : P.Proof) :
    H.run (S.verify (ctx.statement c) π) = (verify S H.2 ctx c π, H) := by
  apply Prod.ext
  · rfl
  · exact ProofInterface.Tables.run_readOnly _ _

theorem verify_eq_native (H : ProofInterface.Tables K Q V) (ctx : Keys P H.1)
    (c : Real.Branches P.ChallengeCipher) (π : P.Proof) :
    let A := ProofInterface.withTables P S H
    A.verify ctx.addresses (Real.keys A ctx.addresses) c π = verify S H.2 ctx c π :=
  ProofInterface.withTables_verify P S H ctx.addresses c π

/-- The selected echo is the actual honest receiver's action on the delivered
confirmation, with the verifier bound to the current table. -/
theorem receiver_confirmation_step [DecidableEq K] (H : ProofInterface.Tables K Q V)
    (ctx : Keys P H.1) (ρ : Real.ReceiverTape (ProofInterface.withTables P S H))
    (uses : ρ.secret = ctx.secret ctx.choice)
    (c : Real.Branches P.ChallengeCipher) (π : P.Proof) :
    let A := ProofInterface.withTables P S H
    Real.receiverStep A ρ (.waitChallenge ctx.choice ctx.addresses) (.incoming (.challenge c π)) =
      if verify S H.2 ctx c π then
        (.send (.echo (echo (P := P) ctx c .selected)), .waitPayloads ctx.choice)
      else (.abort, .closed) := by
  have verified := verify_eq_native S H ctx c π
  dsimp only at verified ⊢
  simp only [Real.receiverStep.eq_def, verified, uses, echo]
  rfl

/-- A delivered, well-shaped last packet goes straight to the total selected
decryption in the actual receiver. -/
theorem receiver_payload_step [DecidableEq K] (H : ProofInterface.Tables K Q V)
    (ctx : Keys P H.1) (ρ : Real.ReceiverTape (ProofInterface.withTables P S H))
    (uses : ρ.secret = ctx.secret ctx.choice) (c : Real.Branches P.MessageCipher) :
    let A := ProofInterface.withTables P S H
    Real.receiverStep A ρ (.waitPayloads ctx.choice) (.incoming (.payloads c)) =
      (.deliver (P.decM (ctx.secret ctx.choice) (c ctx.choice)), .closed) := by
  dsimp only
  simp only [Real.receiverStep.eq_def, uses]
  rfl

end Flight

section LinearScores

variable {A Z : Type} {w : ℕ} [Fintype A] [Fintype Z]

private theorem measured_smul {T : Type} [Fintype T] (p : MeasuredQueries.Schedule A w Z T)
    (H : A → BitVec w) (a : ℂ) (ψ : Hybrid.Registers A w Z) (t : T) :
    MeasuredQueries.branch H (a • ψ) p t = a • MeasuredQueries.branch H ψ p t := by
  induction p with
  | start => cases t; rfl
  | localStep p emit ih =>
    obtain ⟨t, o⟩ := t
    simp only [MeasuredQueries.branch, ih, map_smul]
  | slot p prepare emit ih =>
    obtain ⟨t, o⟩ := t
    simp only [MeasuredQueries.branch, ih, map_smul]

/-- A staged continuation can be evaluated on the live unnormalized residual. -/
theorem tail_score_smul (tail : AdaptiveProof.Tail A Z w) (H : A → BitVec w)
    (a : ℂ) (ψ : Hybrid.Registers A w Z) :
    tail.score H (a • ψ) = ‖a‖ ^ 2 * tail.score H ψ := by
  induction tail generalizing ψ with
  | terminal event => exact measureProb_smul _ _ _
  | observe p next ih =>
    simp only [AdaptiveProof.Tail.score, measured_smul, ih, mul_sum]
  | sample law next ih =>
    simp only [AdaptiveProof.Tail.score, ih, ProofInterface.average, mul_sum, mul_left_comm]

end LinearScores

section Replay

variable {K Q V Z T L SC : Type} [AddCommGroup K] [Fintype K] [Fintype Q] [Fintype Z] [Fintype L]
variable {P : Real.Primitives K} {w : ℕ}

inductive NoEcho
  | withheld
  | abort

/-- The received echo selects the next schedule. The terminal stage gets the same classically
delivered receiver result in either experiment and can continue making coherent queries.
No method receives the secret key pair or the proof oracle as a classical input. -/
structure Replay (P : Real.Primitives K) (Q Z T L : Type) (w : ℕ)
    [Fintype Q] [Fintype Z] [Fintype L] where
  noEcho : T → NoEcho → AdaptiveProof.Tail (Address K Q) Z w
  afterEcho : T → P.Challenge → MeasuredQueries.Schedule (Address K Q) w Z L
  last : T → L → PayloadFrame P
  terminal : T → L → Option (Ideal.Output P.Message) → AdaptiveProof.Tail (Address K Q) Z w

namespace Replay

variable (R : Replay P Q Z T L w) [DecidableEq Q]
variable (S : ProofInterface.Scheme Q V (ProofInterface.Statement P) (ProofInterface.Witness P)
    P.Proof P.ProofCoins SC)

@[expose] def continuation (proofTable : Q → V) (t : T) {mr : K → K}
    (f : Frame P mr) (mode : OutcomeMode) : AdaptiveProof.Tail (Address K Q) Z w :=
  match f with
  | .withheld => R.noEcho t .withheld
  | .abort => R.noEcho t .abort
  | .confirmation ctx c π =>
    if verify S proofTable ctx c π then
      .observe (R.afterEcho t (echo ctx c mode)) fun l =>
        R.terminal t l (lastOutput P ctx.secret ctx.choice mode (R.last t l))
    else R.noEcho t .abort

/-- The proof is verified on the current table, and the whole subsequent interaction
acts on the original residual vector. Proof verification leaves that table unchanged. -/
@[expose] noncomputable def atHistory
    (mrCode : K ↪ BitVec w) (proofCode : V ↪ BitVec w)
    (H : ProofInterface.Tables K Q V) (t : T) (f : Frame P H.1)
    (mode : OutcomeMode) (ψ : Workspace K Q Z w) : ℝ :=
  (R.continuation S H.2 t f mode).score (H.encode mrCode proofCode) ψ

theorem atHistory_smul (mrCode : K ↪ BitVec w) (proofCode : V ↪ BitVec w)
    (H : ProofInterface.Tables K Q V) (t : T) (f : Frame P H.1)
    (mode : OutcomeMode) (a : ℂ) (ψ : Workspace K Q Z w) :
    R.atHistory S mrCode proofCode H t f mode (a • ψ) =
      ‖a‖ ^ 2 * R.atHistory S mrCode proofCode H t f mode ψ :=
  tail_score_smul _ _ _ _

theorem atHistory_bounds (mrCode : K ↪ BitVec w) (proofCode : V ↪ BitVec w)
    (H : ProofInterface.Tables K Q V) (t : T) (f : Frame P H.1)
    (mode : OutcomeMode) (ψ : Workspace K Q Z w) :
    0 ≤ R.atHistory S mrCode proofCode H t f mode ψ ∧
      R.atHistory S mrCode proofCode H t f mode ψ ≤ ‖ψ‖ ^ 2 :=
  AdaptiveProof.Tail.score_bounds _ _ _

end Replay

variable [DecidableEq Q]
variable (S : ProofInterface.Scheme Q V (ProofInterface.Statement P) (ProofInterface.Witness P)
  P.Proof P.ProofCoins SC)

@[expose] def falseAccept (proofTable : Q → V) {mr : K → K} : Frame P mr → Prop
  | .withheld | .abort => False
  | .confirmation ctx c π =>
    verify S proofTable ctx c π = true ∧
      ¬ ProofInterface.language (ProofInterface.relation P) (ctx.statement c)

namespace Replay

variable (R : Replay P Q Z T L w)

/-- Withholding a packet, a delivered failure, and a rejected proof each take the same
path in both games. When a true proof is accepted, the echo and selected result agree. -/
theorem continuation_eq (correct : ChallengeCorrect P) (proofTable : Q → V)
    (t : T) {mr : K → K} (f : Frame P mr) (normal : f.dualNormal)
    (good : ¬ falseAccept S proofTable f) :
    R.continuation S proofTable t f .selected = R.continuation S proofTable t f .extracted := by
  cases f with
  | withheld => rfl
  | abort => rfl
  | confirmation ctx c π =>
    by_cases ok : verify S proofTable ctx c π = true
    · have valid : ProofInterface.language (ProofInterface.relation P) (ctx.statement c) := by
        by_contra bad
        exact good ⟨ok, bad⟩
      simp only [continuation, ok, ↓reduceIte, echo_eq correct ctx normal c valid, lastOutput_eq]
    · simp [continuation, ok]

theorem atHistory_gap (correct : ChallengeCorrect P)
    (mrCode : K ↪ BitVec w) (proofCode : V ↪ BitVec w)
    (H : ProofInterface.Tables K Q V) (t : T) (f : Frame P H.1) (normal : f.dualNormal)
    (ψ : Workspace K Q Z w) :
    |R.atHistory S mrCode proofCode H t f .selected ψ -
      R.atHistory S mrCode proofCode H t f .extracted ψ| ≤
        if falseAccept S H.2 f then ‖ψ‖ ^ 2 else 0 := by
  by_cases bad : falseAccept S H.2 f
  · rw [ite_eq_left bad]
    have l := R.atHistory_bounds S mrCode proofCode H t f .selected ψ
    have r := R.atHistory_bounds S mrCode proofCode H t f .extracted ψ
    exact abs_le.mpr ⟨by linarith [l.1, r.2], by linarith [l.2, r.1]⟩
  · simp only [atHistory, continuation_eq S R correct H.2 t f normal bad, sub_self, abs_zero,
      bad, ↓reduceIte, le_refl]

end Replay

end Replay

section Experiment

variable {K Q V Z T L SC : Type} [AddCommGroup K]
variable [Fintype K] [Fintype Q] [Fintype Z] [Fintype T] [Fintype L]
variable {w : ℕ} {P : Real.Primitives K}

/-- Condition on all independent setup, initial MR19 entries and normal-key tapes.
The proof oracle is freshly sampled inside the experiment. Both endpoints use one prefix,
one read-only verifier and the same echo-dependent interaction. -/
structure Trial (P : Real.Primitives K) (Q V Z T L : Type) (w : ℕ)
    [Fintype Q] [Fintype Z] [Fintype T] [Fintype L] where
  mrCode : K ↪ BitVec w
  proofCode : V ↪ BitVec w
  before : Prefix K Q Z w T
  state : Workspace K Q Z w
  unit : ‖state‖ = 1
  mr : T → K → K
  frame : (t : T) → Frame P (mr t)
  replay : Replay P Q Z T L w

namespace Trial

variable (X : Trial P Q V Z T L w) [DecidableEq Q]
variable (S : ProofInterface.Scheme Q V (ProofInterface.Statement P) (ProofInterface.Witness P)
    P.Proof P.ProofCoins SC)

@[expose] noncomputable def atTable (G : Q → V) (mode : OutcomeMode) : ℝ :=
  ∑ t, X.replay.atHistory S X.mrCode X.proofCode (X.mr t, G) t (X.frame t) mode
      (X.before.branch X.mrCode X.proofCode G X.state t)

@[expose] noncomputable def badAtTable (G : Q → V) : ℝ :=
  ∑ t, if falseAccept S G (X.frame t) then ‖X.before.branch X.mrCode X.proofCode G X.state t‖ ^ 2
    else 0

theorem atTable_gap (correct : ChallengeCorrect P) (normal : ∀ t, (X.frame t).dualNormal) (G : Q → V) :
    |X.atTable S G .selected - X.atTable S G .extracted| ≤ X.badAtTable S G := by
  unfold atTable badAtTable
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ =>
    X.replay.atHistory_gap S correct X.mrCode X.proofCode (X.mr t, G) t (X.frame t) (normal t) _)

variable [DecidableEq K]

abbrev SoundnessWork (K Q Z : Type) (w : ℕ) := DomainQuery.Logical (Address K Q) Z w

/-- Compile the post-programming MR19 accesses to history-dependent local gates.
The extra dummy address does not disclose any MR19 table answers. -/
@[expose] noncomputable def proofPrefix (dummy : K) :
    ProofInterface.Prefix K Q V (SoundnessWork K Q Z w) T w where
  mr := X.mrCode
  proof := X.proofCode
  schedule := X.before.lower dummy X.mrCode
  state := DomainQuery.attach (.inl dummy : Address K Q) (DomainQuery.scale w) X.state
  normalized := (DomainQuery.norm_attach _ _).trans X.unit

@[expose] noncomputable def soundnessTest (dummy : K) :
    ProofInterface.SoundnessTest K Q V (ProofInterface.Statement P) P.Proof
      (SoundnessWork K Q Z w) T w where
  pre := X.proofPrefix dummy
  submit := fun t => (X.frame t).submit

theorem soundnessTest_queries (dummy : K) :
    MeasuredQueries.queries (X.soundnessTest dummy).pre.schedule = X.before.queries :=
  Prefix.queries_lower _ _ _

variable [Fintype V]

@[expose] noncomputable def game (mode : OutcomeMode) : ℝ :=
  𝔼 G : Q → V, X.atTable S G mode

@[expose] noncomputable def badProbability : ℝ :=
  𝔼 G : Q → V, X.badAtTable S G

omit [DecidableEq K] in
theorem game_gap (correct : ChallengeCorrect P) (normal : ∀ t, (X.frame t).dualNormal) :
    |X.game S .selected - X.game S .extracted| ≤ X.badProbability S := by
  unfold game badProbability
  rw [← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le_expect fun G _ => X.atTable_gap S correct normal G)

/-- On this explicit observer the generic forgery event is exactly the weight of
delivered proofs that verify and assert a false common plaintext. The extra independent
MR19 table in the generic experiment integrates out. -/
theorem soundnessError_eq (dummy : K) :
    ProofInterface.Experiment.soundnessError (valid := ProofInterface.relation P) S
        (X.soundnessTest dummy).pre (X.soundnessTest dummy).submit =
      X.badProbability S := by
  classical
  unfold ProofInterface.Experiment.soundnessError ProofInterface.Experiment.score
  calc
    _ = 𝔼 H : ProofInterface.Tables K Q V, X.badAtTable S H.2 := by
      apply expect_congr rfl
      intro H _
      unfold badAtTable
      apply sum_congr rfl
      intro t _
      have residual : ‖(X.proofPrefix dummy).branch H t‖ =
          ‖X.before.branch X.mrCode X.proofCode H.2 X.state t‖ := by
        dsimp only [proofPrefix, ProofInterface.Prefix.branch]
        rw [Prefix.branch_lower, DomainQuery.norm_attach]
      simp only [soundnessTest, residual]
      cases X.frame t with
      | withheld | abort => simp [Frame.submit, falseAccept]
      | confirmation ctx ct π =>
        by_cases bad : ((S.verify (ctx.statement ct) π).run H.2).1 = true ∧
            ¬ ProofInterface.language (ProofInterface.relation P) (ctx.statement ct) <;>
          simp [Frame.submit, falseAccept, verify, bad]
    _ = _ := by
      unfold badProbability
      rw [← univ_product_univ, expect_product]
      simp only [Fintype.expect_const]

variable [Fintype P.ProofCoins] [Fintype SC]

/-- The corrupt sender loses only the adaptive soundness error. The simulator runs the
verifier and two decryption routines. It never decides language membership. -/
theorem selected_to_extracted (correct : ChallengeCorrect P) (normal : ∀ t, (X.frame t).dualNormal) (dummy : K)
    (tests : ProofInterface.Admissible K Q V (ProofInterface.Statement P) (ProofInterface.Witness P)
      P.Proof w (ProofInterface.relation P))
    {εcmp εsnd εzk : ℝ} (secure : ProofInterface.Satisfies (ProofInterface.relation P) S tests εcmp εsnd εzk)
    (admitted : tests.soundness (X.soundnessTest dummy)) :
    |X.game S .selected - X.game S .extracted| ≤ εsnd := by
  refine (X.game_gap S correct normal).trans ?_
  rw [← X.soundnessError_eq S dummy]
  exact secure.soundness (X.soundnessTest dummy) admitted

omit [Fintype V] [Fintype P.ProofCoins] in
/-- In the query-bounded class, proving the prefix slot count suffices for admission.
This class allows arbitrary local operations on the fixed MR19 views. A computational
admission still needs to implement each view without hardwiring a full random table. -/
theorem admitted_queryBudget (dummy : K) (qCmp qSnd qZk : ℕ)
    (budget : X.before.queries ≤ qSnd) :
    (ProofInterface.Admissible.queryBudgets (ProofInterface.relation P) qCmp qSnd qZk :
      ProofInterface.Admissible K Q V (ProofInterface.Statement P) (ProofInterface.Witness P)
        P.Proof w (ProofInterface.relation P)
    ).soundness (X.soundnessTest dummy) :=
  (X.soundnessTest_queries dummy).trans_le budget

end Trial

end Experiment

section FirstFlight

open SenderProgramming (Flight)
variable {K Q V Z M T L SC : Type} {w : ℕ} {P : Real.Primitives K}
variable [AddCommGroup K] [DecidableEq K] [Fintype K] [Fintype Q] [Fintype Z]
  [Fintype T] [Fintype L]

inductive Receipt (P : Real.Primitives K)
  | withheld
  | abort
  | delivered (ciphertext : Real.Branches P.ChallengeCipher) (proof : P.Proof)

@[expose] def Receipt.frame {mr : K → K} (ctx : Keys P mr) : Receipt P → Frame P mr
  | .withheld => .withheld
  | .abort => .abort
  | .delivered c π => .confirmation ctx c π

/-- After the first flight, the sender/environment jointly run until the delivered
confirmation boundary. The next schedule sees only the public addresses. The trusted
receiver retains its choice and decryption tape separately. -/
structure FlightReplay (P : Real.Primitives K) (Q Z M T L : Type) (w : ℕ)
    [Fintype Q] [Fintype Z] [Fintype T] [Fintype L] where
  noFirst : M → NoEcho → AdaptiveProof.Tail (Address K Q) Z w
  confirm : M → Real.Branches K → MeasuredQueries.Schedule (Address K Q) w Z T
  receive : M → T → Receipt P
  replay : M → Replay P Q Z T L w

namespace FlightReplay

variable (F : FlightReplay P Q Z M T L w) [DecidableEq Q]
variable (S : ProofInterface.Scheme Q V (ProofInterface.Statement P) (ProofInterface.Witness P)
    P.Proof P.ProofCoins SC)

/-- The private tape is oriented according to the receiver choice. The selected
continuation can use arbitrary data in the unselected slot. -/
@[expose] def tail (secrets : Bool → Real.Branches P.Secret) (mode : OutcomeMode)
    (H : ProofInterface.Tables K Q V) (m : M) (flight : Flight K) : AdaptiveProof.Tail (Address K Q) Z w :=
  match flight with
  | .waiting => F.noFirst m .withheld
  | .abort _ => F.noFirst m .abort
  | .sent b t =>
    if distinct : t false ≠ t true then
      let ctx : Keys P H.1 := ⟨t, b, secrets b, distinct⟩
      .observe (F.confirm m t) fun history =>
        (F.replay m).continuation S H.2 history ((F.receive m history).frame ctx) mode
    else F.noFirst m .abort

@[expose] def Normal (secrets : Bool → Real.Branches P.Secret) (mr : K → K) : Flight K → Prop
  | .waiting | .abort _ => True
  | .sent b t => t false ≠ t true →
    ∀ j, ∃ e, t j + mr (t (!j)) = P.normalKey (secrets b j) e

@[expose] noncomputable def badWeight (secrets : Bool → Real.Branches P.Secret)
    (mrCode : K ↪ BitVec w) (proofCode : V ↪ BitVec w) (H : ProofInterface.Tables K Q V)
    (m : M) (flight : Flight K) (ψ : Workspace K Q Z w) : ℝ :=
  match flight with
  | .waiting | .abort _ => 0
  | .sent b t =>
    if distinct : t false ≠ t true then
      let ctx : Keys P H.1 := ⟨t, b, secrets b, distinct⟩
      ∑ history, if falseAccept S H.2 ((F.receive m history).frame ctx) then
        ‖MeasuredQueries.branch (H.encode mrCode proofCode) ψ (F.confirm m t) history‖ ^ 2 else 0
    else 0

/-- This local estimate uses the actual programmed table and measured second flight.
It can be summed with the original first-flight Born weights. A soundness bound must
then cover the whole prefix before averaging the fresh proof table. -/
theorem tail_gap (correct : ChallengeCorrect P) (secrets : Bool → Real.Branches P.Secret)
    (mrCode : K ↪ BitVec w) (proofCode : V ↪ BitVec w) (H : ProofInterface.Tables K Q V)
    (m : M) (flight : Flight K) (ψ : Workspace K Q Z w)
    (normal : Normal (P := P) secrets H.1 flight) :
    |(F.tail S secrets .selected H m flight).score (H.encode mrCode proofCode) ψ -
      (F.tail S secrets .extracted H m flight).score (H.encode mrCode proofCode) ψ| ≤
      F.badWeight S secrets mrCode proofCode H m flight ψ := by
  cases flight with
  | waiting => simp [tail, badWeight]
  | abort b => simp [tail, badWeight]
  | sent b t =>
    by_cases distinct : t false ≠ t true
    · let ctx : Keys P H.1 := ⟨t, b, secrets b, distinct⟩
      have dual : ctx.dualNormal := normal distinct
      let f history := (F.receive m history).frame ctx
      let residual history := MeasuredQueries.branch (H.encode mrCode proofCode) ψ (F.confirm m t) history
      simp only [tail, badWeight, dite_eq_left distinct, AdaptiveProof.Tail.score]
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun history _ => ?_)
      have n : (f history).dualNormal := by
        dsimp only [f]
        cases F.receive m history with
        | withheld | abort => trivial
        | delivered c π => exact dual
      exact (F.replay m).atHistory_gap S correct mrCode proofCode H history (f history) n (residual history)
    · simp [tail, badWeight, distinct]

/-- Choosing a dummy unselected secret does not change the selected replay.
Only the split endpoint uses the other secret for the extracted payload input. -/
theorem selected_secret_eq_at (secrets other : Bool → Real.Branches P.Secret)
    (H : ProofInterface.Tables K Q V) (m : M) (flight : Flight K)
    (same : ∀ b t, flight = .sent b t → secrets b b = other b b) :
    F.tail S secrets .selected H m flight = F.tail S other .selected H m flight := by
  cases flight with
  | waiting => rfl
  | abort b => rfl
  | sent b t =>
    have sameSecret := same b t rfl
    by_cases distinct : t false ≠ t true
    · simp only [tail, dite_eq_left distinct]
      congr 1
      funext history
      cases F.receive m history with
      | withheld | abort => rfl
      | delivered c π =>
        have keyFormula (sk : Real.Branches P.Secret) (d : t false ≠ t true) :
            (⟨t, b, sk, d⟩ : Keys P H.1).key = fun j => t j + H.1 (t (!j)) := by
          funext j
          rfl
        by_cases check :
            ((S.verify (t, fun j => t j + H.1 (t (!j)), c) π).run H.2).1 = true <;>
          simp [Receipt.frame, Replay.continuation, verify, Keys.statement, keyFormula,
            echo, sameSecret, lastOutput, check]
    · simp [tail, distinct]

theorem selected_secret_eq (secrets other : Bool → Real.Branches P.Secret)
    (same : ∀ b, secrets b b = other b b) (H : ProofInterface.Tables K Q V)
    (m : M) (flight : Flight K) :
    F.tail S secrets .selected H m flight = F.tail S other .selected H m flight :=
  F.selected_secret_eq_at S secrets other H m flight fun b _ _ => same b

/-- Sum the local switch over all first-flight histories without renormalizing their
residuals or conditioning the proof table on the first-flight messages. -/
theorem sum_gap [Fintype M] (correct : ChallengeCorrect P)
    (secrets : Bool → Real.Branches P.Secret) (mrCode : K ↪ BitVec w) (proofCode : V ↪ BitVec w)
    (tables : M → ProofInterface.Tables K Q V) (flights : M → Flight K)
    (residual : M → Workspace K Q Z w)
    (normal : ∀ m, Normal (P := P) secrets (tables m).1 (flights m)) :
    |(∑ m, (F.tail S secrets .selected (tables m) m (flights m)).score
        ((tables m).encode mrCode proofCode) (residual m)) -
      ∑ m, (F.tail S secrets .extracted (tables m) m (flights m)).score
        ((tables m).encode mrCode proofCode) (residual m)| ≤
      ∑ m, F.badWeight S secrets mrCode proofCode (tables m) m (flights m) (residual m) := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ =>
    F.tail_gap S correct secrets mrCode proofCode (tables m) m (flights m) (residual m) (normal m))

end FlightReplay

end FirstFlight

end EchoOT.SenderSoundness
