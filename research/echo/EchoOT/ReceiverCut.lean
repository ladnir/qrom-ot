module

public import EchoOT.ProofDomains
import all EchoOT.Execution
import all EchoOT.LocalUC
import all EchoOT.Network
import all EchoOT.Real

/-!
# Cutting the corrupt receiver execution before the sender's proof

The side controller emits its native command before the cut. A successful cut identifies
the distinct address pair at the head of the receiver's log. Reconstruction reads its two
oracle entries. Resumption appends the second flight and returns the delivery reply on the
same activation. The continuation retains the command's unnormalized quantum branch.
-/

public section

namespace EchoOT.ReceiverCut

open LocalUC
open scoped BigOperators

abbrev corruption : Finset (Fin 2) := {1}

section NetworkCut

variable {K : Type} {P : Real.Primitives K}

structure Ready (P : Real.Primitives K) where
  addresses : Real.Branches K
  offer : Option (Real.Branches P.Message)
  distinct : addresses false ≠ addresses true

@[expose] def pending [DecidableEq K] (s : Network.State P) : Option (Ready P) :=
  match s.sender, s.fromReceiver[s.nextToSender]? with
  | .waitAddresses offer, some (.addresses t) =>
    if h : t false ≠ t true then some ⟨t, offer, h⟩ else none
  | _, _ => none

theorem pending_eq_some [DecidableEq K] (s : Network.State P) (c : Ready P)
    (h : pending s = some c) :
    s.sender = .waitAddresses c.offer ∧
      s.fromReceiver[s.nextToSender]? = some (.addresses c.addresses) := by
  unfold pending at h
  split at h
  · rename_i offer t sender queued
    split at h
    · cases h
      exact ⟨sender, queued⟩
    · contradiction
  · contradiction

@[expose] def finish (s : Network.State P) (c : Ready P)
    (ct : Real.Branches P.ChallengeCipher) (π : P.Proof) : Network.State P :=
  { s with
    sender := .waitEcho c.addresses c.offer
    fromSender := s.fromSender.push (.packet (.challenge ct π))
    nextToSender := s.nextToSender + 1 }

theorem deliver_eq_finish [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge]
    (s : Network.State P) (c : Ready P) (h : pending s = some c) :
    Network.netStep corruption .deliverToSender s =
      (.ok, finish s c (Real.challengeCiphertexts P c.addresses s.senderTape)
        (Real.proofFor P c.addresses s.senderTape)) := by
  obtain ⟨sender, queued⟩ := pending_eq_some s c h
  simp [Network.netStep, Network.deliverToSender, queued, corruption, Network.senderActivate,
    sender, Real.distinct_addresses_accepted P s.senderTape c.addresses c.offer c.distinct,
    finish]

end NetworkCut

section Reconstruction

variable {O : Oracle} {n : Nat} {K : Type} [AddCommGroup K] {P : Real.Primitives K}
variable (Q : OracleRoutines O n P)

/-- The two MR19 reads supply both keys for ciphertext preparation and the proof. -/
@[expose] def prepareKeys (t : Real.Branches K) : Reads O n (Real.Branches K) :=
  .lookup (Q.address (t false)) fun atFalse =>
    .lookup (Q.address (t true)) fun atTrue =>
      .done fun b => if b then t true + Q.decodeKey (t false) atFalse
                     else t false + Q.decodeKey (t true) atTrue

@[expose] def readCount {X : Type} (H : O.Table n) : Reads O n X → ℕ
  | .done _ => 0
  | .lookup a next => 1 + readCount H (next (H a))

@[simp] theorem prepareKeys_count (t : Real.Branches K) (H : O.Table n) :
    readCount H (prepareKeys Q t) = 2 := rfl

@[simp] theorem prepareKeys_run (t : Real.Branches K) (H : O.Table n) :
    (prepareKeys Q t).run H = Real.keys (Q.bind H) t := by
  funext b
  cases b <;> rfl

/-- The prepared request uses the actual ciphertexts and common witness. Both components
reuse the keys from the two counted reads. -/
@[expose] def prepareRequest (H : O.Table n) (t : Real.Branches K)
    (σ : Real.SenderTape (Q.bind H)) : ProofInterface.TrueRequest (ProofInterface.relation (Q.bind H)) :=
  let keys := (prepareKeys Q t).run H
  let ct := fun b => (Q.bind H).encC (keys b) σ.challenge (σ.challengeCoins b)
  ⟨((t, keys, ct), (σ.challenge, σ.challengeCoins)), fun _ => rfl⟩

theorem prepareRequest_eq_honestRequest (H : O.Table n) (t : Real.Branches K)
    (σ : Real.SenderTape (Q.bind H)) :
    prepareRequest Q H t σ = ProofInterface.honestRequest (Q.bind H) t σ := by
  apply Subtype.ext
  simp only [prepareRequest, ProofInterface.honestRequest, prepareKeys_run]
  rfl

/-- Both the honest verifier and coherent continuations can use `H` as their current table. -/
theorem verify_current (H : O.Table n) (t : Real.Branches K)
    (ct : Real.Branches P.ChallengeCipher) (π : P.Proof) :
    (Q.bind H).verify t (Real.keys (Q.bind H) t) ct π =
      (Q.verify t ((prepareKeys Q t).run H) ct π).run H := by
  rw [prepareKeys_run]
  rfl

end Reconstruction

section ProofDomains

variable {K A V Pad : Nat → Type} (L : ProofDomains.Family K A V Pad)
variable [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
  [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]

/-- When the endpoint is rebound to the post-proof table, the same generic verifier
reads that table's proof component and sees keys reconstructed from its MR19 component. -/
theorem verify_layout (n : Nat) [AddCommGroup (K n)] [DecidableEq (A n)]
    (P : Real.Primitives (K n)) {SimTape : Type}
    (S : ProofInterface.Scheme (A n) (V n) (ProofInterface.Statement P) (ProofInterface.Witness P)
      P.Proof P.ProofCoins SimTape) (current : L.oracle.Table n)
    (t : Real.Branches (K n)) (ct : Real.Branches P.ChallengeCipher) (π : P.Proof) :
    let bound := (L.routines n P S).bind current
    bound.verify t (Real.keys bound t) ct π =
      ((S.verify (t, fun b => t b + (L.tables n current).1 (t (!b)), ct) π).run
        (L.tables n current).2).1 := by
  change (L.readProgram n (S.verify (t, Real.keys ((L.routines n P S).bind current) t, ct) π)).run
    current = _
  have keys : Real.keys ((L.routines n P S).bind current) t =
      fun b => t b + (L.tables n current).1 (t (!b)) := by
    funext b
    change t b + L.mrAnswer n (t (!b)) (current (L.mrAddress n (t (!b)))) = _
    rw [← L.mr_table_apply]
  rw [L.readProgram_run, keys]

end ProofDomains

namespace Rebind

variable {O : Oracle} {n : Nat} {K : Type} {P : Real.Primitives K}
variable (Q : OracleRoutines O n P) (old current : O.Table n)

def senderState : Real.SenderState (Q.bind old) → Real.SenderState (Q.bind current)
  | .waitAddresses offer => .waitAddresses offer
  | .waitEcho t offer => .waitEcho t offer
  | .waitOffer t => .waitOffer t
  | .closed => .closed

def receiverState : Real.ReceiverState (Q.bind old) → Real.ReceiverState (Q.bind current)
  | .waitChoice => .waitChoice
  | .waitChallenge b t => .waitChallenge b t
  | .waitPayloads b => .waitPayloads b
  | .closed => .closed

def senderWire : Network.SenderWire (Q.bind old) → Network.SenderWire (Q.bind current)
  | .packet (.challenge ct π) => .packet (.challenge ct π)
  | .packet (.payloads ct) => .packet (.payloads ct)
  | .abort => .abort

def receiverWire : Real.FromReceiver (Q.bind old) → Real.FromReceiver (Q.bind current)
  | .addresses t => .addresses t
  | .echo v => .echo v

/-- Retype all carried data under the current table. Packet contents, logs, cursors,
private tapes, pending inputs and the output slot are kept verbatim. -/
@[expose] def state (s : Network.State (Q.bind old)) : Network.State (Q.bind current) where
  receiverTape := ⟨s.receiverTape.secret, s.receiverTape.error, s.receiverTape.opposite⟩
  senderTape := ⟨s.senderTape.challenge, s.senderTape.challengeCoins, s.senderTape.proofCoins,
    s.senderTape.messageCoins⟩
  sender := senderState Q old current s.sender
  receiver := receiverState Q old current s.receiver
  fromSender := s.fromSender.map (senderWire Q old current)
  fromReceiver := s.fromReceiver.map (receiverWire Q old current)
  nextToSender := s.nextToSender
  nextToReceiver := s.nextToReceiver
  senderAborted := s.senderAborted
  output := s.output

@[simp] theorem state_same (s : Network.State (Q.bind old)) : state Q old old s = s := by
  have send (w) : senderWire Q old old w = w := by
    cases w with
    | packet p => cases p <;> rfl
    | abort => rfl
  have receive (w) : receiverWire Q old old w = w := by cases w <;> rfl
  have sender (a) : senderState Q old old a = a := by cases a <;> rfl
  have receiver (a) : receiverState Q old old a = a := by cases a <;> rfl
  cases s
  simp only [state, sender, receiver, Array.map_id'' send, Array.map_id'' receive]

theorem state_trans (s : Network.State (Q.bind old)) (later : O.Table n) :
    state Q current later (state Q old current s) = state Q old later s := by
  have send : senderWire Q current later ∘ senderWire Q old current = senderWire Q old later := by
    funext w
    cases w with
    | packet p => cases p <;> rfl
    | abort => rfl
  have receive : receiverWire Q current later ∘ receiverWire Q old current =
      receiverWire Q old later := by funext w; cases w <;> rfl
  have sender (a) : senderState Q current later (senderState Q old current a) =
      senderState Q old later a := by cases a <;> rfl
  have receiver (a) : receiverState Q current later (receiverState Q old current a) =
      receiverState Q old later a := by cases a <;> rfl
  cases s
  simp only [state, sender, receiver, Array.map_map, send, receive]

/-- The coherent read gate and the retyped endpoint share the updated table. -/
@[expose] def cursor (s : Cursor O n (Network.State (Q.bind old))) :
    Cursor O n (Network.State (Q.bind current)) where
  endpoint := state Q old current s.endpoint
  table := current
  next := s.next
  mail := s.mail
  envLeft := s.envLeft
  sideLeft := s.sideLeft

@[simp] theorem cursor_same (s : Cursor O n (Network.State (Q.bind old))) (shared : s.table = old) :
    cursor Q old old s = s := by
  cases s
  simp_all only [cursor, state_same]

end Rebind

section BornMass

variable {O : Oracle} {n : Nat} {T R : Type} [Fintype R]
variable (Z A : Controller O)

private theorem envBranch_smul (x : Word) (H : O.Table n) (o : Z.Outcome n x)
    (a : ℂ) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    envBranch Z A x H o (a • v) = a • envBranch Z A x H o v := by
  simp only [envBranch, Controller.branch, map_smul]

private theorem sideBranch_smul (x : Word) (H : O.Table n) (o : A.Outcome n x)
    (a : ℂ) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    sideBranch Z A x H o (a • v) = a • sideBranch Z A x H o v := by
  simp only [sideBranch, Controller.branch, map_smul]

private theorem accept_smul (M : Endpoint O n T) (pub : Word) (a : ℂ)
    (s : Cursor O n T) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    accept Z A M pub s (a • v) = ‖a‖ ^ 2 * accept Z A M pub s v := by
  refine LocalUC.accept.induct Z A M pub
    (fun s v => accept Z A M pub s (a • v) = ‖a‖ ^ 2 * accept Z A M pub s v)
    ?_ ?_ ?_ ?_ s v
  · intro s v owner left
    simp [accept_environment Z A M pub s _ owner, left]
  · intro s v owner left x ih
    simp only [accept_environment Z A M pub s _ owner, left, ↓reduceIte, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    rw [envBranch_smul]
    cases act : envStep M s (EnvAction.decode (List.ofFn o)) with
    | done b => cases b <;> simp [norm_smul, mul_pow]
    | resume t => exact ih o t act
  · intro s v owner left ih
    simpa only [accept_side Z A M pub s _ owner, left, ↓reduceIte] using ih
  · intro s v owner left x ih
    simp only [accept_side Z A M pub s _ owner, left, ↓reduceIte, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro o _
    rw [sideBranch_smul]
    exact ih o

theorem conditional_norm (v : EuclideanSpace ℂ (Joint Z A n R)) (nonzero : ‖v‖ ≠ 0) :
    ‖(((‖v‖ : ℝ) : ℂ)⁻¹) • v‖ = 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
    inv_mul_cancel₀ nonzero]

/-- The residual continuation has the same score as the normalized conditional continuation
times its actual Born weight. A zero-weight residual contributes zero. -/
theorem accept_born (M : Endpoint O n T) (pub : Word) (s : Cursor O n T)
    (v : EuclideanSpace ℂ (Joint Z A n R)) :
    accept Z A M pub s v = ‖v‖ ^ 2 * accept Z A M pub s ((((‖v‖ : ℝ) : ℂ)⁻¹) • v) := by
  by_cases zero : ‖v‖ = 0
  · obtain ⟨nonneg, bound⟩ := LocalUC.accept_bounds Z A M pub s v
    simp only [zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at bound ⊢
    exact le_antisymm bound nonneg
  · rw [accept_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
      inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 zero), one_mul]

end BornMass

section NativeCut

variable {O : Oracle} (I : Instance O) (n : Nat) (pub : I.Public n)
variable {H : O.Table n}

abbrev Bound := (I.routines n pub).bind H

abbrev NativeCursor := Cursor O n (Network.State (Bound I n pub (H := H)))

@[expose] def locate (s : NativeCursor I n pub (H := H)) (action : SideAction) :
    Option (Ready (Bound I n pub (H := H))) :=
  letI := I.eqKey n
  match action with
  | .schedule w =>
    match (I.realQuery n pub).decode w with
    | some .deliverToSender => pending s.endpoint
    | _ => none
  | _ => none

@[expose] def finishCursor (s : NativeCursor I n pub (H := H))
    (c : Ready (Bound I n pub (H := H))) (ct : Real.Branches (Bound I n pub (H := H)).ChallengeCipher)
    (π : (Bound I n pub (H := H)).Proof) : NativeCursor I n pub (H := H) :=
  { s with
    endpoint := finish s.endpoint c ct π
    sideLeft := s.sideLeft - 1
    mail := .reply (true :: (I.realReply n pub).encode .ok) }

/-- Resume on the table current after proof generation. The classical continuation is
instantiated with that same table in `resumeAccept`. -/
@[expose] def resumeCursor (s : NativeCursor I n pub (H := H))
    (c : Ready (Bound I n pub (H := H))) (ct : Real.Branches (Bound I n pub (H := H)).ChallengeCipher)
    (π : (Bound I n pub (H := H)).Proof) (current : O.Table n) :
    NativeCursor I n pub (H := current) :=
  Rebind.cursor (I.routines n pub) H current (finishCursor I n pub s c ct π)

@[simp] theorem resumeCursor_same (s : NativeCursor I n pub (H := H))
    (c : Ready (Bound I n pub (H := H))) (ct : Real.Branches (Bound I n pub (H := H)).ChallengeCipher)
    (π : (Bound I n pub (H := H)).Proof) (shared : s.table = H) :
    resumeCursor I n pub s c ct π H = finishCursor I n pub s c ct π :=
  Rebind.cursor_same _ _ _ shared

@[simp] theorem resumeCursor_table (s : NativeCursor I n pub (H := H))
    (c : Ready (Bound I n pub (H := H))) (ct : Real.Branches (Bound I n pub (H := H)).ChallengeCipher)
    (π : (Bound I n pub (H := H)).Proof) (current : O.Table n) :
    (resumeCursor I n pub s c ct π current).table = current := rfl

theorem sideStep_eq_finish (s : NativeCursor I n pub (H := H)) (action : SideAction)
    (c : Ready (Bound I n pub (H := H))) (h : locate I n pub s action = some c) :
    letI := I.group n
    sideStep (I.real n corruption pub H) s action = finishCursor I n pub s c
      (Real.challengeCiphertexts (Bound I n pub (H := H)) c.addresses s.endpoint.senderTape)
      (Real.proofFor (Bound I n pub (H := H)) c.addresses s.endpoint.senderTape) := by
  let _ := I.group n
  let _ := I.eqKey n
  let _ : DecidableEq (Bound I n pub (H := H)).Challenge := I.eqChallenge n pub
  cases action <;> simp only [locate] at h <;> try contradiction
  rename_i w
  split at h
  · rename_i decoded
    simp [LocalUC.sideStep, LocalUC.Instance.real, decoded, LocalUC.call, LocalUC.acknowledge,
      LocalUC.encodeReply, LocalUC.OracleRoutines.command, LocalUC.OracleRoutines.realQuery,
      LocalUC.OracleRoutines.reply, LocalUC.OracleRoutines.realReply, Execution.real,
      Execution.route, deliver_eq_finish s.endpoint c h, finishCursor]
  · contradiction

variable (Z A : Controller O) {R : Type} [Fintype R]

noncomputable def resumeAccept (s : NativeCursor I n pub (H := H))
    (c : Ready (Bound I n pub (H := H))) (ct : Real.Branches (Bound I n pub (H := H)).ChallengeCipher)
    (π : (Bound I n pub (H := H)).Proof) (current : O.Table n)
    (residual : EuclideanSpace ℂ (Joint Z A n R)) : ℝ :=
  accept Z A (I.real n corruption pub current) (I.publicWord n corruption pub)
    (resumeCursor I n pub s c ct π current) residual

theorem resumeAccept_born (s : NativeCursor I n pub (H := H))
    (c : Ready (Bound I n pub (H := H))) (ct : Real.Branches (Bound I n pub (H := H)).ChallengeCipher)
    (π : (Bound I n pub (H := H)).Proof) (current : O.Table n)
    (residual : EuclideanSpace ℂ (Joint Z A n R)) :
    resumeAccept I n pub Z A s c ct π current residual = ‖residual‖ ^ 2 *
      resumeAccept I n pub Z A s c ct π current ((((‖residual‖ : ℝ) : ℂ)⁻¹) • residual) :=
  accept_born Z A _ _ _ _

/-- The contribution of each native outcome retains its residual state. Cutting the successful
delivery branch adds no scheduler action or measurement. The honest prover uses the prepared
statement, witness and sender tape. -/
theorem accept_side_atCut (s : NativeCursor I n pub (H := H))
    (v : EuclideanSpace ℂ (Joint Z A n R)) (owner : s.next = .side) (left : s.sideLeft ≠ 0)
    (shared : s.table = H) :
    letI := I.group n
    let M := I.real n corruption pub H
    let publicSetup := I.publicWord n corruption pub
    let x := A.read n (LocalUC.frame publicSetup s.mail)
    accept Z A M publicSetup s v =
      ∑ o : A.Outcome n x,
        let action := SideAction.decode (List.ofFn o)
        let residual := sideBranch Z A x s.table o v
        match locate I n pub s action with
        | none => accept Z A M publicSetup (sideStep M s action) residual
        | some c =>
          let Q := I.routines n pub
          let req := prepareRequest Q H c.addresses s.endpoint.senderTape
          let π := (Q.prove req.val.1.1 req.val.1.2.1 req.val.1.2.2 req.val.2.1 req.val.2.2
            s.endpoint.senderTape.proofCoins).run H
          resumeAccept I n pub Z A s c req.val.1.2.2 π H residual := by
  dsimp only
  rw [LocalUC.accept_side Z A _ _ _ _ owner, ite_eq_right left]
  apply Finset.sum_congr rfl
  intro o _
  split
  · rfl
  · rename_i c h
    rw [sideStep_eq_finish I n pub _ _ c h]
    simp only [resumeAccept, prepareRequest_eq_honestRequest, ProofInterface.honestRequest,
      Real.proofFor_eq]
    congr 1
    exact (resumeCursor_same I n pub s c _ _ shared).symm

end NativeCut

end EchoOT.ReceiverCut
