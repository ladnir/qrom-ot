module

public import EchoOT.ReceiverMachine
public import EchoOT.ReceiverSwitch
public import EchoOT.ProofDomains
import all EchoOT.Execution

/-!
# Packed Echo OT on the online corrupt-receiver ports

The packed primitives and the replay use the same ciphertext types and
encryption. The online machine consumes the actual address and echo commands,
keeps the table installed by the proof simulator, and releases only the
selected ideal message.
-/

public section

namespace EchoOT.PackedReceiverMachine

open ReceiverPrefix (Setup Key)
open ReceiverSwitch (Bits Cipher Coins)
open Cslib.Probability.PMF

variable {q N n m ℓ g : Nat} [Fact q.Prime]
variable {Q V Proof PC SC : Type}

/-- The honest receiver algorithms are parameters of the packed comparison.
Their correctness is a separate protocol property. -/
structure ReceiverAlgorithms (q N n m ℓ g : Nat) where
  Secret : Type
  Error : Type
  normalKey : Secret → Error → Key q N
  decryptChallenge : Secret → Cipher q n m g → Bits m
  decryptMessage : Secret → Cipher q n ℓ g → Bits ℓ

abbrev Scheme (Q V Proof PC SC : Type) (q N n m g : Nat) :=
  ProofInterface.Scheme Q V (ReceiverSwitch.Statement q N n m g)
    (ReceiverSwitch.PackedWitness N m g) Proof PC SC

/-- Use the replay's packed encryption on both message lengths. The proof
algorithms receive their declared input at the supplied table. -/
abbrev primitives [DecidableEq Q] (A : Setup q N n) (D : ZMod q)
    (R : ReceiverAlgorithms q N n m ℓ g) (S : Scheme Q V Proof PC SC q N n m g)
    (H : ProofInterface.Tables (Key q N) Q V) : Real.Primitives (Key q N) where
  Secret := R.Secret
  Error := R.Error
  Challenge := Bits m
  Message := Bits ℓ
  ChallengeCipher := Cipher q n m g
  MessageCipher := Cipher q n ℓ g
  ChallengeCoins := Coins N m g
  MessageCoins := Coins N ℓ g
  Proof := Proof
  ProofCoins := PC
  H := H.1
  normalKey := R.normalKey
  encC := fun p r Y => PackedRegev.encrypt A D p g r Y
  decC := R.decryptChallenge
  encM := fun p r Y => PackedRegev.encrypt A D p g r Y
  decM := R.decryptMessage
  prove := fun t p c r Y ρ => ((S.prove (t,p,c) (r,Y) ρ).run H.2).1
  verify := fun t p c π => ((S.verify (t,p,c) π).run H.2).1

section Commands

variable [DecidableEq Q]
variable (A : Setup q N n) (D : ZMod q) (R : ReceiverAlgorithms q N n m ℓ g)
  (S : Scheme Q V Proof PC SC q N n m g) (base : ProofInterface.Tables (Key q N) Q V)

@[expose] def tape (echoes : Real.Branches (Bits m)) (challengeCoins : Real.Branches (Coins N m g))
    (proofCoins : SC) (payloadCoins : Real.Branches (Coins N ℓ g)) : ReceiverMachine.Tape (primitives A D R S base) SC :=
  ⟨echoes, challengeCoins, proofCoins, payloadCoins⟩

variable (coins : ReceiverMachine.Tape (primitives A D R S base) SC)

@[expose] def challengeCipher (p : Real.Branches (Key q N)) : Real.Branches (Cipher q n m g) :=
  fun b => PackedRegev.encrypt A D (p b) g (coins.echoes b) (coins.challengeCoins b)

@[expose] def payloadCipher (p : Real.Branches (Key q N)) (b : Bool)
    (offer : Real.Branches (Bits ℓ)) : Real.Branches (Cipher q n ℓ g) :=
  fun j => PackedRegev.encrypt A D (p j) g
    (ReceiverSwitch.payloadMessages .split b 0 offer j) (coins.payloadCoins j)

/-- The genuine delivery program emits the replay packet and retains exactly
the table returned by the replay's witness-free proof call. -/
theorem deliver_addresses (s : ReceiverMachine.State (primitives A D R S base)) (start : s.phase = .addresses)
    (t : Real.Branches (Key q N)) (distinct : t false ≠ t true)
    (H : ProofInterface.Tables (Key q N) Q V) (i : Ideal.State (Bits ℓ)) :
    let p := ReceiverPrefix.reconstructedKeys H.1 t
    let f := ReceiverSwitch.simulatePacket S H t (challengeCipher A D R S base coins p) coins.proofCoins
    (ReceiverMachine.deliver (primitives A D R S base) S coins (0 : Bits ℓ) s (.addresses t)).run H i =
      ({ s with
         phase := .echo p
         fromSender := s.fromSender.push (.packet (.challenge f.1.1 f.1.2)) }, f.2, i) := by
  dsimp only [ReceiverSwitch.simulatePacket, ReceiverPrefix.reconstructedKeys, challengeCipher]
  exact ReceiverMachine.receive_addresses (primitives A D R S base) S coins (0 : Bits ℓ) s start t distinct H i

/-- At the scheduler port the command consumes the FIFO cell and returns
its ordinary delivery acknowledgment in the same activation. -/
theorem net_deliver_addresses (s : ReceiverMachine.State (primitives A D R S base)) (start : s.phase = .addresses)
    (t : Real.Branches (Key q N)) (distinct : t false ≠ t true)
    (queued : s.fromReceiver[s.nextToSender]? = some (.addresses t))
    (H : ProofInterface.Tables (Key q N) Q V) (i : Ideal.State (Bits ℓ)) :
    let p := ReceiverPrefix.reconstructedKeys H.1 t
    let f := ReceiverSwitch.simulatePacket S H t (challengeCipher A D R S base coins p) coins.proofCoins
    (ReceiverMachine.netStep (primitives A D R S base) S coins (0 : Bits ℓ) s .deliverToSender).run H i =
      ((.ok, { s with
               phase := .echo p
               nextToSender := s.nextToSender + 1
               fromSender := s.fromSender.push (.packet (.challenge f.1.1 f.1.2)) }), f.2, i) := by
  dsimp only
  rw [ReceiverMachine.netStep, ReceiverMachine.Program.run_bind]
  simp only [ReceiverMachine.sync, start, ReceiverMachine.Program.run, queued,
    ReceiverMachine.Program.run_bind]
  rw [deliver_addresses A D R S base coins
    { s with phase := .addresses, nextToSender := s.nextToSender + 1 } rfl t distinct H i]

/-- The replay's payload ciphertexts agree pointwise with the machine's
encryption of the ideal receiver reply and zero on the other branch. -/
theorem finish_payload (s : ReceiverMachine.State (primitives A D R S base)) (p : Real.Branches (Key q N))
    (b : Bool) (offer : Real.Branches (Bits ℓ)) :
    ReceiverMachine.finish (primitives A D R S base) coins (0 : Bits ℓ) s p b (offer b) =
      { s with
        phase := .closed
        fromSender := s.fromSender.push (.packet (.payloads (payloadCipher A D R S base coins p b offer))) } := by
  have same (j : Bool) : (if j then (SplitEcho.payloads b 0 (offer b)).2
      else (SplitEcho.payloads b 0 (offer b)).1) = ReceiverSwitch.payloadMessages .split b 0 offer j := by
    cases b <;> cases j <;> rfl
  unfold payloadCipher
  simp only [ReceiverMachine.finish, same]

theorem malformed_echo (s : ReceiverMachine.State (primitives A D R S base)) (p : Real.Branches (Key q N))
    (wait : s.phase = .echo p) (t : Real.Branches (Key q N))
    (H : ProofInterface.Tables (Key q N) Q V) (i : Ideal.State (Bits ℓ)) :
    (ReceiverMachine.deliver (primitives A D R S base) S coins (0 : Bits ℓ) s (.addresses t)).run H i = (ReceiverMachine.abort (primitives A D R S base) s,H,i) := by
  simp [ReceiverMachine.deliver, wait, ReceiverMachine.Program.run]

/-- With no queued flight the simulator makes no ideal request and emits
no abort. A later command can still deliver the first echo. -/
theorem missing_echo (s : ReceiverMachine.State (primitives A D R S base)) (p : Real.Branches (Key q N))
    (wait : s.phase = .echo p) (empty : s.fromReceiver[s.nextToSender]? = none)
    (H : ProofInterface.Tables (Key q N) Q V) (i : Ideal.State (Bits ℓ)) :
    (ReceiverMachine.netStep (primitives A D R S base) S coins (0 : Bits ℓ) s .deliverToSender).run H i = ((.unavailable,s),H,i) := by
  rw [ReceiverMachine.netStep, ReceiverMachine.Program.run_bind]
  simp [ReceiverMachine.sync, wait, ReceiverMachine.Program.run, empty]

/-- During the echo phase the scheduler executes the typed received packet.
The actual delivery advances the FIFO exactly once on either result. -/
theorem net_deliver_echo_phase (s : ReceiverMachine.State (primitives A D R S base))
    (p : Real.Branches (Key q N)) (wait : s.phase = .echo p)
    (packet : Real.FromReceiver (primitives A D R S base))
    (queued : s.fromReceiver[s.nextToSender]? = some packet)
    (H : ProofInterface.Tables (Key q N) Q V) (i : Ideal.State (Bits ℓ)) :
    let advanced := { s with nextToSender := s.nextToSender + 1 }
    let (next,G,j) := (ReceiverMachine.deliver (primitives A D R S base) S coins
      (0 : Bits ℓ) advanced packet).run H i
    (ReceiverMachine.netStep (primitives A D R S base) S coins (0 : Bits ℓ) s .deliverToSender).run H i =
      ((.ok,next),G,j) := by
  rw [ReceiverMachine.netStep, ReceiverMachine.Program.run_bind]
  simp [ReceiverMachine.sync, wait, queued, ReceiverMachine.Program.run, ReceiverMachine.Program.run_bind]

theorem echo_replay_choice (h : Bool) (visible hidden : Bits m) (x : Bits m)
    (sameEchoes : coins.echoes = ReceiverSwitch.challengeMessages .split h visible hidden) :
    ReceiverSwitch.echoChoice .split h visible hidden (some x) =
      SplitEcho.extract (coins.echoes false) (coins.echoes true) x := by
  rw [sameEchoes]
  rfl

theorem invalid_or_tied_echo (s : ReceiverMachine.State (primitives A D R S base)) (p : Real.Branches (Key q N))
    (wait : s.phase = .echo p) (x : Bits m) (h : Bool) (visible hidden : Bits m)
    (sameEchoes : coins.echoes = ReceiverSwitch.challengeMessages .split h visible hidden)
    (rejected : ReceiverSwitch.echoChoice .split h visible hidden (some x) = none)
    (H : ProofInterface.Tables (Key q N) Q V) (i : Ideal.State (Bits ℓ)) :
    (ReceiverMachine.deliver (primitives A D R S base) S coins (0 : Bits ℓ) s (.echo x)).run H i = (ReceiverMachine.abort (primitives A D R S base) s,H,i) := by
  rw [echo_replay_choice A D R S base coins h visible hidden x sameEchoes] at rejected
  exact ReceiverMachine.reject_echo (primitives A D R S base) S coins (0 : Bits ℓ) s p wait x rejected H i

/-- If the offer is already registered, delivering the echo releases and
consumes the selected ideal reply before the payload becomes observable. -/
theorem echo_with_offer (s : ReceiverMachine.State (primitives A D R S base)) (p : Real.Branches (Key q N))
    (wait : s.phase = .echo p) (x : Bits m) (b : Bool)
    (unique : SplitEcho.extract (coins.echoes false) (coins.echoes true) x = some b)
    (H : ProofInterface.Tables (Key q N) Q V) (offer : Real.Branches (Bits ℓ)) :
    let initial := Ideal.initial (Bits ℓ) {1}
    let offered := (Ideal.inputStep 0 (.offer (offer false) (offer true)) initial).2
    let ready := (Ideal.inputStep 1 (.choose b) offered).2
    let released := (Ideal.scheduleStep .release ready).2
    (ReceiverMachine.deliver (primitives A D R S base) S coins (0 : Bits ℓ) s (.echo x)).run H offered =
      ({ s with
         phase := .closed
         fromSender := s.fromSender.push (.packet (.payloads (payloadCipher A D R S base coins p b offer))) },
        H, (Ideal.inputStep 1 .poll released).2) := by
  dsimp only
  have value : Ideal.select (offer false) (offer true) b = offer b := by cases b <;> rfl
  rw [ReceiverMachine.echo_after_offer (primitives A D R S base) S coins (0 : Bits ℓ) s p wait x b unique H (offer false) (offer true),
    value, finish_payload A D R S base coins]

/-- A late offer uses the same selected plaintexts, coins and table as an
early offer. The intervening state retains the registered choice. -/
theorem late_offer (s : ReceiverMachine.State (primitives A D R S base)) (p : Real.Branches (Key q N))
    (wait : s.phase = .echo p) (x : Bits m) (b : Bool)
    (unique : SplitEcho.extract (coins.echoes false) (coins.echoes true) x = some b)
    (H : ProofInterface.Tables (Key q N) Q V) (offer : Real.Branches (Bits ℓ)) :
    let initial := Ideal.initial (Bits ℓ) {1}
    let chosen := (Ideal.inputStep 1 (.choose b) initial).2
    let pending := {s with phase := .pending p b}
    let ready := (Ideal.inputStep 0 (.offer (offer false) (offer true)) chosen).2
    let released := (Ideal.scheduleStep .release ready).2
    (ReceiverMachine.deliver (primitives A D R S base) S coins (0 : Bits ℓ) s (.echo x)).run H initial = (pending,H,chosen) ∧
      (ReceiverMachine.sync (primitives A D R S base) coins (0 : Bits ℓ) pending).run H ready =
        ({ s with
           phase := .closed
           fromSender := s.fromSender.push (.packet (.payloads (payloadCipher A D R S base coins p b offer))) },
          H, (Ideal.inputStep 1 .poll released).2) := by
  dsimp only
  constructor
  · exact ReceiverMachine.echo_before_offer (primitives A D R S base) S coins (0 : Bits ℓ) s p wait x b unique H
  · have value : Ideal.select (offer false) (offer true) b = offer b := by cases b <;> rfl
    change (ReceiverMachine.sync (primitives A D R S base) coins (0 : Bits ℓ) {s with phase := .pending p b}).run H
      (Ideal.waitingForRelease {1} (offer false) (offer true) b) = _
    rw [ReceiverMachine.sync_after_offer (primitives A D R S base) coins (0 : Bits ℓ)
      { s with phase := .pending p b } p b rfl (offer false) (offer true) H,
      value, finish_payload A D R S base coins]
    rfl

/-- The first network command after an offered payload runs against the
already appended payload and the consumed ideal state. There is no extra
scheduler activation between synchronization and the command. -/
theorem net_after_sync_closed (s next : ReceiverMachine.State (primitives A D R S base))
    (H G : ProofInterface.Tables (Key q N) Q V) (i j : Ideal.State (Bits ℓ))
    (synced : (ReceiverMachine.sync (primitives A D R S base) coins (0 : Bits ℓ) s).run H i = (next,G,j))
    (closed : next.phase = .closed) (cmd : Network.Query (primitives A D R S base)) :
    (ReceiverMachine.netStep (primitives A D R S base) S coins (0 : Bits ℓ) s cmd).run H i =
      (ReceiverMachine.netStep (primitives A D R S base) S coins (0 : Bits ℓ) next cmd).run G j := by
  simp only [ReceiverMachine.netStep, ReceiverMachine.Program.run_bind, synced]
  simp only [ReceiverMachine.sync, closed, ReceiverMachine.Program.run]

section ReplayNotices

variable {Z E L T : Type} {width : Nat} [Fintype Q] [Fintype Z] [Fintype E] [Fintype L] [Fintype T]
variable (replay : ReceiverSwitch.EchoReplay q N n m ℓ g width Q Z E L T Proof)

/-- A history without a delivered echo may keep the sender waiting. The
replay's missing notice and the concrete queue state agree in this case. -/
theorem replay_missing_echo (s : ReceiverMachine.State (primitives A D R S base))
    (p : Real.Branches (Key q N)) (wait : s.phase = .echo p) (empty : s.fromReceiver[s.nextToSender]? = none)
    (H : ProofInterface.Tables (Key q N) Q V) (i : Ideal.State (Bits ℓ))
    (e : E) (missing : replay.echo e = none) (idle : replay.missingEcho e = .idle) :
    replay.failedEchoNotice e = .waiting ∧
      (ReceiverMachine.netStep (primitives A D R S base) S coins (0 : Bits ℓ) s .deliverToSender).run H i =
        ((.unavailable,s),H,i) := by
  exact ⟨by simp [ReceiverSwitch.Replay.failedEchoNotice, missing, idle, ReceiverSwitch.Missing.notice],
    missing_echo A D R S base coins s p wait empty H i⟩

/-- A delivered packet in the wrong phase emits an abort and still returns
the delivery acknowledgment. This is a different replay outcome from absence. -/
theorem replay_malformed_echo (s : ReceiverMachine.State (primitives A D R S base))
    (p : Real.Branches (Key q N)) (wait : s.phase = .echo p) (t : Real.Branches (Key q N))
    (queued : s.fromReceiver[s.nextToSender]? = some (.addresses t))
    (H : ProofInterface.Tables (Key q N) Q V) (i : Ideal.State (Bits ℓ))
    (e : E) (missing : replay.echo e = none) (invalid : replay.missingEcho e = .abort) :
    replay.failedEchoNotice e = .abort ∧
      (ReceiverMachine.netStep (primitives A D R S base) S coins (0 : Bits ℓ) s .deliverToSender).run H i =
        ((.ok, ReceiverMachine.abort (primitives A D R S base)
          { s with nextToSender := s.nextToSender + 1 }),H,i) := by
  constructor
  · simp [ReceiverSwitch.Replay.failedEchoNotice, missing, invalid, ReceiverSwitch.Missing.notice]
  · rw [net_deliver_echo_phase A D R S base coins s p wait _ queued H i]
    rw [malformed_echo A D R S base coins { s with nextToSender := s.nextToSender + 1 } p wait t H i]

end ReplayNotices

end Commands

section Laws

variable [DecidableEq Q]
variable (A : Setup q N n) (D : ZMod q) (R : ReceiverAlgorithms q N n m ℓ g)
  (S : Scheme Q V Proof PC SC q N n m g) (base : ProofInterface.Tables (Key q N) Q V)

/-- Sample the whole online simulator tape before it processes any packet.
No analysis branch is part of this sampler or the simulator state. -/
noncomputable def draw : PMF (ReceiverMachine.Tape (primitives A D R S base) SC) :=
  (uniformOfFintype (Real.Branches (Bits m))).bind fun echoes =>
    (uniformOfFintype (Real.Branches (Coins N m g))).bind fun challengeCoins =>
      S.simTape.bind fun proofCoins =>
        (uniformOfFintype (Real.Branches (Coins N ℓ g))).map (tape A D R S base echoes challengeCoins proofCoins)

/-- Relabeling the two independent echoes from the replay yields the online
simulator's original joint tape distribution. -/
theorem draw_split (h : Bool) : draw A D R S base =
    ((uniformOfFintype (Bits m × Bits m)).map (ReceiverSwitch.branchValuesEquiv (Bits m) h)).bind
      fun echoes =>
        (uniformOfFintype (Real.Branches (Coins N m g))).bind fun challengeCoins =>
          S.simTape.bind fun proofCoins =>
            (uniformOfFintype (Real.Branches (Coins N ℓ g))).map
              (tape A D R S base echoes challengeCoins proofCoins) := by
  rw [uniformOfFintype_map_equiv, draw]

/-- The challenge ciphertext law for fixed sampled echoes is exactly the
unmasked endpoint law used by the replay. -/
theorem challenge_law (p : Real.Branches (Key q N)) (h : Bool) (echoes : Real.Branches (Bits m))
    (proofCoins : SC) (payloadCoins : Real.Branches (Coins N ℓ g)) :
    (uniformOfFintype (Real.Branches (Coins N m g))).map
      (fun coins => challengeCipher A D R S base (tape A D R S base echoes coins proofCoins payloadCoins) p) =
      ReceiverSwitch.pairLaw A D p g h false echoes := by
  rw [ReceiverSwitch.pairLaw_unmasked]
  rfl

theorem payload_law (p : Real.Branches (Key q N)) (h b : Bool) (offer : Real.Branches (Bits ℓ))
    (echoes : Real.Branches (Bits m)) (challengeCoins : Real.Branches (Coins N m g)) (proofCoins : SC) :
    (uniformOfFintype (Real.Branches (Coins N ℓ g))).map
      (fun coins => payloadCipher A D R S base (tape A D R S base echoes challengeCoins proofCoins coins) p b offer) =
      ReceiverSwitch.pairLaw A D p g h false (ReceiverSwitch.payloadMessages .split b 0 offer) := by
  rw [ReceiverSwitch.pairLaw_unmasked]
  rfl

end Laws

namespace Native

open Cslib LocalUC

variable {K A V Pad : Nat → Type} (layout : ProofDomains.Family K A V Pad)
variable [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]

theorem proof_write (n : Nat) [DecidableEq (A n)]
    (H : layout.oracle.Table n) (a : A n) (v : V n) :
    layout.tables n (layout.oracle.write n H (layout.proofAddress n a) ((layout.proofAnswer n a).symm v)) =
      ((layout.tables n H).1, Function.update (layout.tables n H).2 a v) := by
  apply Prod.ext
  · exact layout.proof_write_preserves_mr n H a _
  · funext b
    simp only [layout.proof_table_apply]
    by_cases equal : b = a
    · subst b
      simp
    · have other : layout.proofAddress n b ≠ layout.proofAddress n a := by
        intro h
        exact equal (Sum.inl.inj (Sum.inr.inj ((layout n).label.symm.injective h)))
      rw [Oracle.write_other _ _ _ _ _ other, Function.update_of_ne equal, ← layout.proof_table_apply]

/-- Interpret proof accesses in the native dependent table. The program can
write only into the proof domain. -/
@[expose] def proofRun (n : Nat) {X : Type} {write : Bool} (H : layout.oracle.Table n) :
    ProofInterface.Action (A n) (V n) write X → X × layout.oracle.Table n
  | .done x => (x,H)
  | .read a next =>
    let v := layout.proofAnswer n a (H (layout.proofAddress n a))
    proofRun n H (next v)
  | .program _ a v next =>
    let G := layout.oracle.write n H (layout.proofAddress n a) ((layout.proofAnswer n a).symm v)
    proofRun n G next

theorem proofRun_projects (n : Nat) [DecidableEq (A n)] {X : Type} {write : Bool}
    (H : layout.oracle.Table n) (p : ProofInterface.Action (A n) (V n) write X) :
    Prod.map id (layout.tables n) (proofRun layout n H p) = ProofInterface.Tables.run (layout.tables n H) p := by
  induction p generalizing H with
  | done => rfl
  | read a next ih =>
    simp only [proofRun, ← layout.proof_table_apply, ProofInterface.Tables.run, ProofInterface.Action.run]
    exact ih _ _
  | program _ a v next ih =>
    rw [proofRun, ih, proof_write]
    rfl

/-- Drive one simulator program against the actual static receiver-corruption
router. Internal calls retain the updated table and never expose private
functionality state to a program continuation. -/
@[expose] def run (n : Nat) {M X : Type} (H : layout.oracle.Table n) (i : Ideal.State M) :
    ReceiverMachine.Program (K n) (A n) (V n) M X → X × layout.oracle.Table n × Ideal.State M
  | .done x => (x,H,i)
  | .mr k next => run n H i (next (layout.mrAnswer n k (H (layout.mrAddress n k))))
  | .proof p next =>
    let (answer,G) := proofRun layout n H p
    run n G i (next answer)
  | .choose b next =>
    let (_,j) := Execution.ideal M {1} i (.corruptParty 1 (.choose b))
    run n H j next
  | .release next =>
    let (reply,j) := Execution.ideal M {1} i (.network .release)
    let r := match reply with
      | .network r => r
      | .party _ => .waiting
    run n H j (next r)
  | .poll next =>
    let (reply,j) := Execution.ideal M {1} i (.corruptParty 1 .poll)
    let r := match reply with
      | .party v => v
      | .network _ => none
    run n H j (next r)

/-- The native driver agrees with the replay-facing interpreter for every
program and every ideal state, including failure paths and retained tables. -/
theorem run_projects (n : Nat) [DecidableEq (A n)] {M X : Type}
    (H : layout.oracle.Table n) (i : Ideal.State M) (p : ReceiverMachine.Program (K n) (A n) (V n) M X) :
    (let (x,G,j) := run layout n H i p; (x,layout.tables n G,j)) = p.run (layout.tables n H) i := by
  induction p generalizing H i with
  | done => rfl
  | mr k next ih =>
    simp only [run, ← layout.mr_table_apply, ReceiverMachine.Program.run]
    exact ih _ _ _
  | proof p next ih =>
    have h := proofRun_projects layout n H p
    generalize hq : proofRun layout n H p = res at h ⊢
    obtain ⟨answer,G⟩ := res
    simp only [Prod.map, id_eq] at h
    rw [run, hq, ReceiverMachine.Program.run, ← h]
    exact ih answer G i
  | choose b next ih =>
    simp [run, ReceiverMachine.Program.run, Execution.ideal, Execution.route]
    exact ih H _
  | release next ih =>
    simp only [run, ReceiverMachine.Program.run, Execution.ideal, Execution.route]
    exact ih _ _ _
  | poll next ih =>
    simp [run, ReceiverMachine.Program.run, Execution.ideal, Execution.route]
    exact ih _ _ _

/-- Execute the same program with the pinned library's probabilistic ideal
machine at each functionality access. Its three handlers are deterministic. -/
def runProb (n : Nat) {M X : Type} (H : layout.oracle.Table n) (i : Ideal.State M) :
    ReceiverMachine.Program (K n) (A n) (V n) M X →
      ProbOracleComp OracleSpec.empty (X × layout.oracle.Table n × Ideal.State M)
  | .done x => pure (x,H,i)
  | .mr k next => runProb n H i (next (layout.mrAnswer n k (H (layout.mrAddress n k))))
  | .proof p next =>
    let (answer,G) := proofRun layout n H p
    runProb n G i (next answer)
  | .choose b next => do
    let (_,j) ← Execution.native (Ideal.functionality M).toProtocol n {1} i (.corruptParty 1 (.choose b))
    runProb n H j next
  | .release next => do
    let (reply,j) ← Execution.native (Ideal.functionality M).toProtocol n {1} i (.network .release)
    let r := match reply with
      | .network r => r
      | .party _ => .waiting
    runProb n H j (next r)
  | .poll next => do
    let (reply,j) ← Execution.native (Ideal.functionality M).toProtocol n {1} i (.corruptParty 1 .poll)
    let r := match reply with
      | .party v => v
      | .network _ => none
    runProb n H j (next r)

theorem runProb_eq (n : Nat) {M X : Type} (H : layout.oracle.Table n) (i : Ideal.State M)
    (p : ReceiverMachine.Program (K n) (A n) (V n) M X) :
    runProb layout n H i p = pure (run layout n H i p) := by
  induction p generalizing H i with
  | done => rfl
  | mr k next ih => exact ih _ _ _
  | proof p next ih =>
    rw [runProb, run]
    generalize proofRun layout n H p = result
    obtain ⟨answer,G⟩ := result
    exact ih _ _ _
  | choose b next ih =>
    rw [runProb, Execution.native_ideal_step, run]
    exact ih H (Execution.ideal M {1} i (.corruptParty 1 (.choose b))).2
  | release next ih =>
    rw [runProb, Execution.native_ideal_step, run]
    exact ih _ _ _
  | poll next ih =>
    rw [runProb, Execution.native_ideal_step, run]
    exact ih _ _ _

theorem runProb_projects (n : Nat) [DecidableEq (A n)] {M X : Type}
    (H : layout.oracle.Table n) (i : Ideal.State M) (p : ReceiverMachine.Program (K n) (A n) (V n) M X) :
    (fun (out,G,j) => (out,layout.tables n G,j)) <$> runProb layout n H i p =
      pure (p.run (layout.tables n H) i) := by
  rw [runProb_eq, ← run_projects layout n H i p]
  rfl

end Native

end EchoOT.PackedReceiverMachine
