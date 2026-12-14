module

public import EchoOT.HonestSimulationPacked
import all EchoOT.LocalUC
import all EchoOT.Execution
import all EchoOT.Real

/-!
# Oracle instructions of the honest LWE observer

The observer receives the target key from the LWE challenge. The hidden
opposite address and sender coins are independent of the live table.
The routed program learns its packet values only by querying that table.
-/

public section

namespace EchoOT.HonestSimulation.Decision

open LocalUC

variable {O : Oracle} {n : ℕ}

@[expose] def bindRead {X Y : Type} (next : X → Reads O n Y) : Reads O n X → Reads O n Y
  | .done x => next x
  | .lookup a follow => .lookup a fun value => bindRead next (follow value)

theorem bindRead_run {X Y : Type} (H : O.Table n) (next : X → Reads O n Y) (read : Reads O n X) :
    (bindRead next read).run H = (next (read.run H)).run H := by
  induction read with
  | done => rfl
  | lookup a follow ih => exact ih (H a)

@[expose] def count {X : Type} (H : O.Table n) : Reads O n X → ℕ
  | .done _ => 0
  | .lookup a follow => 1 + count H (follow (H a))

theorem count_bindRead {X Y : Type} (H : O.Table n) (next : X → Reads O n Y) (read : Reads O n X) :
    count H (bindRead next read) = count H read + count H (next (read.run H)) := by
  induction read with
  | done => simp [bindRead, count, Reads.run]
  | lookup a follow ih => simp [bindRead, count, Reads.run, ih, Nat.add_assoc]

variable {K : Type} [AddCommGroup K] {P : Real.Primitives K}
variable (Q : OracleRoutines O n P) (key opposite : K)

@[expose] def addressRead (b : Bool) : Reads O n (Real.Branches K) :=
  .lookup (Q.address opposite) fun answer =>
    .done (SenderLWE.label b (key - Q.decodeKey opposite answer) opposite)

@[expose] def keyRead (b : Bool) : Reads O n (Real.Branches K × Real.Branches K) :=
  .lookup (Q.address opposite) fun old =>
    let chosen := key - Q.decodeKey opposite old
    .lookup (Q.address chosen) fun fresh =>
      .done (SenderLWE.label b chosen opposite, SenderLWE.label b key (opposite + Q.decodeKey chosen fresh))

theorem addressRead_exact (H : O.Table n) (b : Bool) :
    (addressRead Q key opposite b).run H = addressesFrom (Q.bind H).H b key opposite := by
  simp only [addressRead, Reads.run, addressesFrom, OracleRoutines.bind]

theorem keyRead_exact (H : O.Table n) (b : Bool) :
    let t := addressesFrom (Q.bind H).H b key opposite
    (keyRead Q key opposite b).run H = (t, Real.keys (Q.bind H) t) := by
  dsimp only
  refine Prod.ext rfl ?_
  funext j
  exact (Completeness.reconstructed key opposite b (Q.bind H).H j).symm

theorem addressRead_count (H : O.Table n) (b : Bool) : count H (addressRead Q key opposite b) = 1 := rfl

theorem keyRead_count (H : O.Table n) (b : Bool) : count H (keyRead Q key opposite b) = 2 := rfl

variable (σ : Real.SenderTape P)

@[expose] def challengeRead (b : Bool) : Reads O n (Real.Branches P.ChallengeCipher × P.Proof) :=
  bindRead (fun (t,k) =>
    let c := fun j => P.encC (k j) σ.challenge (σ.challengeCoins j)
    bindRead (fun π => .done (c,π)) (Q.prove t k c σ.challenge σ.challengeCoins σ.proofCoins))
    (keyRead Q key opposite b)

@[expose] def payloadRead (b : Bool) (msg : Real.Branches P.Message) :
    Reads O n (Real.Branches P.MessageCipher) :=
  bindRead (fun (_,k) => .done (fun j => P.encM (k j) (msg j) (σ.messageCoins j)))
    (keyRead Q key opposite b)

theorem challengeRead_exact (H : O.Table n) (b : Bool) :
    let t := addressesFrom (Q.bind H).H b key opposite
    let s := Q.senderTape H σ
    (challengeRead Q key opposite σ b).run H =
      (Real.challengeCiphertexts (Q.bind H) t s, Real.proofFor (Q.bind H) t s) := by
  unfold challengeRead
  dsimp only
  rw [bindRead_run, keyRead_exact, bindRead_run]
  rfl

theorem payloadRead_exact (H : O.Table n) (b : Bool) (msg : Real.Branches P.Message) :
    let t := addressesFrom (Q.bind H).H b key opposite
    (payloadRead Q key opposite σ b msg).run H =
      Real.messageCiphertexts (Q.bind H) t (Q.senderTape H σ) msg := by
  unfold payloadRead
  dsimp only
  rw [bindRead_run, keyRead_exact]
  rfl

theorem challengeRead_count (H : O.Table n) (b : Bool) (nProof : ℕ)
    (proofCap : ∀ t k c, count H (Q.prove t k c σ.challenge σ.challengeCoins σ.proofCoins) ≤ nProof) :
    count H (challengeRead Q key opposite σ b) ≤ 2 + nProof := by
  unfold challengeRead
  rw [count_bindRead, keyRead_count, keyRead_exact, count_bindRead]
  simpa only [count, Nat.add_zero] using Nat.add_le_add_left (proofCap _ _ _) 2

theorem payloadRead_count (H : O.Table n) (b : Bool) (msg : Real.Branches P.Message) :
    count H (payloadRead Q key opposite σ b msg) = 2 := by
  unfold payloadRead
  rw [count_bindRead, keyRead_count, keyRead_exact]
  rfl

@[expose] def realTape (H : O.Table n) (default : P.Message) (s : Replay P.Message) :
    Packets (Q.bind H) :=
  let t := addressesFrom (Q.bind H).H (s.choice.getD false) key opposite
  let (l,r) := s.offer.getD (default,default)
  simulatorPackets t (Q.senderTape H σ)
    (Real.messageCiphertexts (Q.bind H) t (Q.senderTape H σ) (Ideal.select l r))

@[expose] def wireRead (default : P.Message) (s : Replay P.Message) :
    Network.Query P → Reads O n (Network.Reply P)
  | .readReceiver index =>
    match index with
    | 0 =>
      if started (Ideal.readiness s.ideal) then
        bindRead (fun t => .done (.receiverPacket (some (.addresses t))))
          (addressRead Q key opposite (s.choice.getD false))
      else .done (.receiverPacket none)
    | 1 => .done (.receiverPacket (if s.phase.sentThird then some (.echo σ.challenge) else none))
    | _ => .done (.receiverPacket none)
  | .readSender index =>
    match index with
    | 0 =>
      if s.phase.sentSecond then
        bindRead (fun (c,π) => .done (.senderPacket (some (.packet (.challenge c π)))))
          (challengeRead Q key opposite σ (s.choice.getD false))
      else .done (.senderPacket none)
    | 1 =>
      if s.phase.payloadPossible && ready (Ideal.readiness s.ideal) then
        let (l,r) := s.offer.getD (default,default)
        bindRead (fun c => .done (.senderPacket (some (.packet (.payloads c)))))
          (payloadRead Q key opposite σ (s.choice.getD false) (Ideal.select l r))
      else .done (.senderPacket none)
    | _ => .done (.senderPacket none)
  | .injectSender _ | .injectReceiver _ => .done .denied
  | .deliverToSender =>
    .done (match s.phase with
      | .first => if started (Ideal.readiness s.ideal) then .ok else .unavailable
      | .third => .ok
      | _ => .unavailable)
  | .deliverToReceiver =>
    .done (match s.phase with
      | .second => .ok
      | .fourth => if ready (Ideal.readiness s.ideal) then .ok else .unavailable
      | _ => .unavailable)

theorem wireRead_exact (H : O.Table n) (default : P.Message) (s : Replay P.Message)
    (q : Network.Query P) :
    (wireRead Q key opposite σ default s q).run H =
      Q.realReply H (wireStep (realTape Q key opposite σ H default s) (Ideal.readiness s.ideal)
        s.phase (Q.realQuery H q)).1 := by
  cases q with
  | readReceiver i =>
    rcases i with _ | _ | i
    · by_cases started : started (Ideal.readiness s.ideal) <;>
        simp [wireRead, wireStep, OracleRoutines.realQuery, OracleRoutines.realReply, realTape,
          simulatorPackets, started, bindRead_run, addressRead_exact, Reads.run]
    · cases h : s.phase.sentThird <;>
        simp [wireRead, wireStep, OracleRoutines.realQuery, OracleRoutines.realReply, realTape,
          simulatorPackets, h, Reads.run, OracleRoutines.senderTape]
    · rfl
  | readSender i =>
    rcases i with _ | _ | i
    · by_cases started : s.phase.sentSecond <;>
        simp [wireRead, wireStep, OracleRoutines.realQuery, OracleRoutines.realReply, realTape,
          simulatorPackets, started, bindRead_run, challengeRead_exact, Reads.run]
    · by_cases ready : s.phase.payloadPossible && ready (Ideal.readiness s.ideal)
      · cases h : s.offer.getD (default,default) with
        | mk l r =>
          simp [wireRead, wireStep, OracleRoutines.realQuery, OracleRoutines.realReply, realTape,
            simulatorPackets, ready, bindRead_run, payloadRead_exact, Reads.run, h]
          rfl
      · simp [wireRead, wireStep, OracleRoutines.realQuery, OracleRoutines.realReply, ready, Reads.run]
    · rfl
  | injectSender m | injectReceiver m =>
    cases m <;> simp [wireRead, wireStep, OracleRoutines.realQuery, OracleRoutines.realReply, Reads.run]
  | deliverToSender | deliverToReceiver =>
    cases h : s.phase <;> cases v : Ideal.readiness s.ideal <;>
      simp [wireRead, wireStep, OracleRoutines.realQuery, OracleRoutines.realReply, h, v, started, ready, Reads.run]

theorem wireRead_count (H : O.Table n) (default : P.Message) (s : Replay P.Message)
    (q : Network.Query P) (nProof : ℕ)
    (proofCap : ∀ t k c, count H (Q.prove t k c σ.challenge σ.challengeCoins σ.proofCoins) ≤ nProof) :
    count H (wireRead Q key opposite σ default s q) ≤ 2 + nProof := by
  cases q with
  | readReceiver i =>
    rcases i with _ | _ | i
    · by_cases h : started (Ideal.readiness s.ideal) <;>
        simp [wireRead, h, count_bindRead, addressRead_count, count]
      omega
    · simp [wireRead, count]
    · simp [wireRead, count]
  | readSender i =>
    rcases i with _ | _ | i
    · by_cases h : s.phase.sentSecond
      · simpa [wireRead, h, count_bindRead, count] using
          challengeRead_count Q key opposite σ H (s.choice.getD false) nProof proofCap
      · simp [wireRead, h, count]
    · by_cases h : s.phase.payloadPossible && ready (Ideal.readiness s.ideal)
      · cases v : s.offer.getD (default,default)
        simp [wireRead, h, v, count_bindRead, payloadRead_count, count]
      · simp [wireRead, h, count]
    · simp [wireRead, count]
  | injectSender _ | injectReceiver _ | deliverToSender | deliverToReceiver =>
    simp [wireRead, count]

@[expose] def routeRead (default : P.Message) (s : Replay P.Message) :
    Execution.Command (Ideal.Input P.Message) (Network.Query P) →
      Reads O n (Execution.Reply (Ideal.Output P.Message) (Network.Reply P) × Replay P.Message)
  | .honestParty i x =>
    .done (Prod.map Execution.Reply.party id (s.party i x))
  | .corruptParty _ _ =>
    .done (.party none,s)
  | .network q =>
    bindRead (fun r => .done (.network r, s.deliver q)) (wireRead Q key opposite σ default s q)

theorem routeRead_exact (H : O.Table n) (default : P.Message) (s : Replay P.Message)
    (q : Execution.Command (Ideal.Input P.Message) (Network.Query P)) :
    (routeRead Q key opposite σ default s q).run H =
      Prod.map (Q.reply H) id
        (replayRoute (realTape Q key opposite σ H default) s (Q.command H q)) := by
  cases q with
  | honestParty i x =>
    unfold routeRead Reads.run OracleRoutines.command replayRoute Execution.route
    simp only [Finset.notMem_empty, ↓reduceIte]
    change Prod.map Execution.Reply.party id (s.party i x) =
      Prod.map (Q.reply H) id (Prod.map Execution.Reply.party id (s.party i x))
    cases s.party i x; rfl
  | corruptParty i x => rfl
  | network q =>
    simp only [routeRead, bindRead_run, Reads.run, wireRead_exact, OracleRoutines.command,
      replayRoute, Execution.route, Replay.wire, Prod.map_apply, id_eq, OracleRoutines.reply]
    cases q with
    | readSender _ | readReceiver _ => rfl
    | deliverToSender | deliverToReceiver =>
      simp only [OracleRoutines.realQuery]
      cases s <;> try rfl
      all_goals
        rename_i _ m
        rcases m with _ | ⟨l,r⟩ <;> rfl
    | injectSender m | injectReceiver m =>
      cases m <;> simp only [OracleRoutines.realQuery] <;> rfl

section Preprocess

/-- Values shared across both possible receiver choices. Two oracle lookups
determine all labelled addresses and keys, since the labels only swap. -/
structure KeyCache (K : Type) where
  chosenAddress : K
  oppositeKey : K

@[expose] def cacheKeys : Reads O n (KeyCache K) :=
  .lookup (Q.address opposite) fun old =>
    let t := key - Q.decodeKey opposite old
    .lookup (Q.address t) fun fresh => .done ⟨t, opposite + Q.decodeKey t fresh⟩

@[expose] def KeyCache.addresses (cache : KeyCache K) (opposite : K) (b : Bool) : Real.Branches K :=
  SenderLWE.label b cache.chosenAddress opposite

@[expose] def KeyCache.keys (cache : KeyCache K) (key : K) (b : Bool) : Real.Branches K :=
  SenderLWE.label b key cache.oppositeKey

theorem cacheKeys_exact (H : O.Table n) (b : Bool) :
    let state := (cacheKeys Q key opposite).run H
    (state.addresses opposite b, state.keys key b) = (keyRead Q key opposite b).run H := by
  rfl

theorem cacheKeys_count (H : O.Table n) : count H (cacheKeys Q key opposite) = 2 := rfl

/-- Both possible confirmations can be computed before the first activation.
Their contents stay private until the corresponding log entry can be read. -/
structure Cache (P : Real.Primitives K) where
  keys : KeyCache K
  firstProof : P.Proof
  secondProof : P.Proof

@[expose] def proveCached (state : KeyCache K) (b : Bool) : Reads O n P.Proof :=
  let addresses := state.addresses opposite b
  let keys := state.keys key b
  let c := fun j => P.encC (keys j) σ.challenge (σ.challengeCoins j)
  Q.prove addresses keys c σ.challenge σ.challengeCoins σ.proofCoins

@[expose] def preprocess : Reads O n (Cache P) :=
  bindRead (fun keys =>
    bindRead (fun p₀ =>
      bindRead (fun p₁ => .done ⟨keys,p₀,p₁⟩) (proveCached Q key opposite σ keys true))
      (proveCached Q key opposite σ keys false)) (cacheKeys Q key opposite)

theorem preprocess_count (H : O.Table n) (cap : ℕ)
    (proofCap : ∀ t k c, count H (Q.prove t k c σ.challenge σ.challengeCoins σ.proofCoins) ≤ cap) :
    count H (preprocess Q key opposite σ) ≤ 2 + 2 * cap := by
  unfold preprocess
  simp only [count_bindRead, cacheKeys_count, count, Nat.add_zero]
  have f := proofCap (((cacheKeys Q key opposite).run H).addresses opposite false)
    (((cacheKeys Q key opposite).run H).keys key false)
    (fun j => P.encC (((cacheKeys Q key opposite).run H).keys key false j) σ.challenge (σ.challengeCoins j))
  have t := proofCap (((cacheKeys Q key opposite).run H).addresses opposite true)
    (((cacheKeys Q key opposite).run H).keys key true)
    (fun j => P.encC (((cacheKeys Q key opposite).run H).keys key true j) σ.challenge (σ.challengeCoins j))
  change count H (proveCached Q key opposite σ ((cacheKeys Q key opposite).run H) false) ≤ cap at f
  change count H (proveCached Q key opposite σ ((cacheKeys Q key opposite).run H) true) ≤ cap at t
  omega

@[expose] def Cache.packets (cache : Cache P) (key opposite : K) (σ : Real.SenderTape P)
    (default : P.Message) (s : Replay P.Message) : Packets P :=
  let b := s.choice.getD false
  let t := cache.keys.addresses opposite b
  let p := cache.keys.keys key b
  let (l,r) := s.offer.getD (default,default)
  ⟨t, (fun j => P.encC (p j) σ.challenge (σ.challengeCoins j)),
    (if b then cache.secondProof else cache.firstProof),
    σ.challenge, fun j => P.encM (p j) (Ideal.select l r j) (σ.messageCoins j)⟩

@[expose] def retypePacket (H : O.Table n) (packets : Packets P) : Packets (Q.bind H) :=
  ⟨packets.addresses, packets.challenge, packets.proof, packets.echo, packets.payloads⟩

theorem preprocess_exact (H : O.Table n) (default : P.Message) (s : Replay P.Message) :
    retypePacket Q H (((preprocess Q key opposite σ).run H).packets key opposite σ default s) =
      realTape Q key opposite σ H default s := by
  let b := s.choice.getD false
  let keys := (cacheKeys Q key opposite).run H
  let t := addressesFrom (Q.bind H).H b key opposite
  have a : keys.addresses opposite b = t := by
    exact congrArg Prod.fst ((cacheKeys_exact Q key opposite H b).trans (keyRead_exact Q key opposite H b))
  have k : keys.keys key b = Real.keys (Q.bind H) t := by
    exact congrArg Prod.snd ((cacheKeys_exact Q key opposite H b).trans (keyRead_exact Q key opposite H b))
  have pf : (proveCached Q key opposite σ keys b).run H = Real.proofFor (Q.bind H) t (Q.senderTape H σ) := by
    unfold proveCached
    rw [a,k]
    rfl
  unfold preprocess
  simp only [bindRead_run, Reads.run, Cache.packets, realTape, simulatorPackets]
  change retypePacket Q H
    ⟨keys.addresses opposite b, (fun j => P.encC (keys.keys key b j) σ.challenge (σ.challengeCoins j)),
      (if b then (proveCached Q key opposite σ keys true).run H
        else (proveCached Q key opposite σ keys false).run H),
      σ.challenge, _⟩ = _
  have chosenProof : (if b then (proveCached Q key opposite σ keys true).run H
        else (proveCached Q key opposite σ keys false).run H) = (proveCached Q key opposite σ keys b).run H := by
    cases b <;> rfl
  rw [chosenProof, pf, a, k]
  rfl

omit [AddCommGroup K] in
theorem wire_retype (H : O.Table n) (packets : Packets P) (view : Ideal.Readiness)
    (phase : Phase) (q : Network.Query P) :
    Q.realReply H (wireStep (retypePacket Q H packets) view phase (Q.realQuery H q)).1 =
      (wireStep packets view phase q).1 := by
  cases q with
  | readSender i =>
    rcases i with _ | _ | i
    · by_cases h : phase.sentSecond <;> simp [wireStep, OracleRoutines.realQuery, OracleRoutines.realReply, h, retypePacket]
    · by_cases h : phase.payloadPossible && ready view <;>
        simp [wireStep, OracleRoutines.realQuery, OracleRoutines.realReply, h, retypePacket]
    · rfl
  | readReceiver i =>
    rcases i with _ | _ | i
    · by_cases h : started view <;> simp [wireStep, OracleRoutines.realQuery, OracleRoutines.realReply, h, retypePacket]
    · by_cases h : phase.sentThird <;> simp [wireStep, OracleRoutines.realQuery, OracleRoutines.realReply, h, retypePacket]
    · rfl
  | deliverToSender | deliverToReceiver => cases phase <;> cases view <;> rfl
  | injectSender msg | injectReceiver msg => cases msg <;> rfl

omit [AddCommGroup K] in
theorem deliver_retype (H : O.Table n) (s : Replay P.Message) (q : Network.Query P) :
    Replay.deliver (P := Q.bind H) s (Q.realQuery H q) = Replay.deliver (P := P) s q := by
  cases q with
  | readSender _ | readReceiver _ => rfl
  | deliverToSender | deliverToReceiver =>
    simp only [OracleRoutines.realQuery]
    cases s <;> try rfl
    all_goals
      rename_i _ m
      rcases m with _ | ⟨l,r⟩ <;> rfl
  | injectSender msg | injectReceiver msg => cases msg <;> rfl

omit [AddCommGroup K] in
theorem route_retype (H : O.Table n) (tape : Replay P.Message → Packets P)
    (s : Replay P.Message) (q : Execution.Command (Ideal.Input P.Message) (Network.Query P)) :
    replayRoute tape s q =
      Prod.map (Q.reply H) id (replayRoute (fun u => retypePacket Q H (tape u)) s (Q.command H q)) := by
  cases q with
  | honestParty i x =>
    unfold OracleRoutines.command replayRoute Execution.route
    simp only [Finset.notMem_empty, ↓reduceIte]
    change Prod.map Execution.Reply.party id (s.party i x) =
      Prod.map (Q.reply H) id (Prod.map Execution.Reply.party id (s.party i x))
    cases s.party i x; rfl
  | corruptParty _ _ => rfl
  | network q =>
    simp only [OracleRoutines.command, replayRoute, Execution.route, Replay.wire, Prod.map_apply, id_eq, deliver_retype]
    exact congrArg (fun r : Network.Reply P => (Execution.Reply.network r, s.deliver q))
      (wire_retype Q H (tape s) (Ideal.readiness s.ideal) s.phase q).symm

end Preprocess

section CachedEndpoint

variable (I : Instance O) (pub : I.Public n)

/-- Once the confirmation data are stored, any typed native scheduler can
use this ordinary read-only endpoint. Its command and reply codecs are the
actual public codecs, and its route does not receive the oracle. -/
@[expose] def cachedEndpoint (cache : Cache (I.primitives n pub)) (k a : I.K n)
    (tape : Real.SenderTape (I.primitives n pub)) (default : (I.primitives n pub).Message) :
    Endpoint O n (Replay (I.primitives n pub).Message) where
  In := Ideal.Input (I.primitives n pub).Message
  Out := Ideal.Output (I.primitives n pub).Message
  NetQ := Network.Query (I.primitives n pub)
  NetR := Network.Reply (I.primitives n pub)
  partyInput := I.partyInput n pub
  partyOutput := I.partyOutput n pub
  networkQuery := I.realQuery n pub
  networkReply := I.realReply n pub
  route := replayRoute (cache.packets k a tape default)
  writes := none

theorem cachedEndpoint_eq (k a : I.K n) (tape : Real.SenderTape (I.primitives n pub))
    (default : (I.primitives n pub).Message) (H : O.Table n) :
    let _ := I.group n
    let Q := I.routines n pub
    let cache := (preprocess Q k a tape).run H
    cachedEndpoint I pub cache k a tape default =
      packetEndpoint I n pub H (realTape Q k a tape H default) := by
  dsimp only
  let _ := I.group n
  let Q := I.routines n pub
  let cache := (preprocess Q k a tape).run H
  let packets := cache.packets k a tape default
  have law : (fun s => retypePacket Q H (packets s)) = realTape Q k a tape H default :=
    funext (preprocess_exact Q k a tape H default)
  unfold cachedEndpoint packetEndpoint withRoute replayAt
  dsimp only [Instance.real]
  congr 1
  funext s q
  exact (route_retype Q H packets s q).trans
    (congrArg (fun t => Prod.map (Q.reply H) id (replayRoute t s (Q.command H q))) law)

end CachedEndpoint

end EchoOT.HonestSimulation.Decision
