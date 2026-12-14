module

public import EchoOT.HonestSimulationReplay
public import EchoOT.HonestSimulationContext
import all EchoOT.Execution
import all EchoOT.LocalUC

/-!
# Honest replay at the native ports

The real handler and the ideal handler with a wire replica share the
environment's party codec and the adversary's real wire codec. Neither
adapter gives the adversary the ideal scheduler's readiness reply.
-/

public section

namespace EchoOT.HonestSimulation

open LocalUC

variable {K : Type} {P : Real.Primitives K}

/-- Synthesize the public transcript from two labelled addresses and sender
coins. The final payload is supplied by the independent uniform sampler. -/
@[expose] def simulatorPackets [AddCommGroup K] (t : Real.Branches K) (σ : Real.SenderTape P)
    (payload : Real.Branches P.MessageCipher) : Packets P :=
  ⟨t, Real.challengeCiphertexts P t σ, Real.proofFor P t σ, σ.challenge, payload⟩

@[expose] def replayRoute (packets : Replay P.Message → Packets P) :=
  Execution.route (∅ : Finset (Fin 2))
    (fun i x s => Replay.party s i x)
    (fun q s => Replay.wire (packets s) s q)

abbrev Replica (M : Type) := Ideal.State M × Phase

@[expose] def Replica.ofReplay {M : Type} (s : Replay M) : Replica M := (s.ideal, s.phase)

@[expose] def replicaRoute (packets : Packets P) (s : Replica P.Message)
    (q : Execution.Command (Ideal.Input P.Message) (Network.Query P)) :
    Execution.Reply (Ideal.Output P.Message) (Network.Reply P) × Replica P.Message :=
  match q with
  | .honestParty i x =>
    let (out, next) := Ideal.inputStep i x s.1
    (.party out, next, s.2)
  | .corruptParty _ _ => (.party none, s)
  | .network q =>
    let (reply, phase, ideal) := simulateNetwork packets s.2 q s.1
    (.network reply, ideal, phase)

theorem replicaRoute_eq (packets : Packets P) (s : Replay P.Message)
    (q : Execution.Command (Ideal.Input P.Message) (Network.Query P)) :
    replicaRoute packets (Replica.ofReplay s) q =
      Prod.map id Replica.ofReplay (replayRoute (fun _ => packets) s q) := by
  cases q with
  | corruptParty i x => simp [replicaRoute, replayRoute, Execution.route]
  | honestParty i x =>
    have io := s.party_ideal i x
    have phase := s.party_phase i x
    cases ev : s.party i x with
    | mk reply next =>
      rw [ev] at io phase
      simp [replicaRoute, replayRoute, Execution.route, Replica.ofReplay, ev, io, ← phase]
  | network q =>
    simp [replicaRoute, replayRoute, Execution.route, Replica.ofReplay, s.wire_ideal packets q]
    cases s.wire packets q; rfl

theorem realRoute_eq_of_tape [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge]
    (ρ : Real.ReceiverTape P) (σ : Real.SenderTape P)
    (distinct : ∀ b, Real.addresses P ρ b false ≠ Real.addresses P ρ b true)
    (correct : CorrectTape ρ σ) (default : P.Message) (s : Replay P.Message)
    (q : Execution.Command (Ideal.Input P.Message) (Network.Query P)) :
    Execution.real P ∅ (s.real ρ σ) q =
      Prod.map id (Replay.real ρ σ) (replayRoute (replayPackets ρ σ default) s q) := by
  cases q with
  | corruptParty i x => simp [Execution.real, replayRoute, Execution.route]
  | honestParty i x =>
    simp [Execution.real, replayRoute, Execution.route, party_real ρ σ distinct]
    cases s.party i x; rfl
  | network q =>
    simp [Execution.real, replayRoute, Execution.route, wire_real_of_tape ρ σ distinct correct default]
    cases s.wire (replayPackets ρ σ default s) q; rfl

section Endpoint

variable {O : Oracle} (I : Instance O) (n : ℕ) (pub : I.Public n) (H : O.Table n)

abbrev PrimitivesAt := (I.routines n pub).bind H

@[expose] def replayAt (packets : Replay (PrimitivesAt I n pub H).Message → Packets (PrimitivesAt I n pub H)) :
    Route (U := Replay (PrimitivesAt I n pub H).Message) (I.real n ∅ pub H) :=
  let Q := I.routines n pub
  fun s q => Prod.map (Q.reply H) id (replayRoute packets s (Q.command H q))

@[expose] def replicaAt (packets : Packets (PrimitivesAt I n pub H)) :
    Route (U := Replica (PrimitivesAt I n pub H).Message) (I.real n ∅ pub H) :=
  let Q := I.routines n pub
  fun s q => Prod.map (Q.reply H) id (replicaRoute packets s (Q.command H q))

/-- The exact native endpoint obtained when the side uses the simulated wire
interface. Its program-writing port stays disabled for the emulated adversary. -/
@[expose] def replicaEndpoint (packets : Packets (PrimitivesAt I n pub H)) :
    Endpoint O n (Replica (PrimitivesAt I n pub H).Message) :=
  withRoute (I.real n ∅ pub H) (replicaAt I n pub H packets)

theorem replicaEndpoint_route (packets : Packets (PrimitivesAt I n pub H))
    (s : Replay (PrimitivesAt I n pub H).Message) (q : Execution.Command _ _) :
    (replicaEndpoint I n pub H packets).route (Replica.ofReplay s) q =
      Prod.map id Replica.ofReplay (replayAt I n pub H (fun _ => packets) s q) := by
  unfold replicaEndpoint withRoute replicaAt replayAt
  dsimp only
  rw [replicaRoute_eq]
  cases replayRoute (fun _ => packets) s ((I.routines n pub).command H q); rfl

theorem realEndpoint_route_of_tape (ρ : Real.ReceiverTape (PrimitivesAt I n pub H))
    (σ : Real.SenderTape (PrimitivesAt I n pub H)) (default : (PrimitivesAt I n pub H).Message) :
    let _ := I.group n
    let _ := I.eqKey n
    let _ : DecidableEq (PrimitivesAt I n pub H).Challenge := I.eqChallenge n pub
    ∀ (_distinct : ∀ b, Real.addresses _ ρ b false ≠ Real.addresses _ ρ b true)
      (_correct : CorrectTape ρ σ) (s : Replay (PrimitivesAt I n pub H).Message)
      (q : Execution.Command _ _),
      (I.real n ∅ pub H).route (s.real ρ σ) q =
        Prod.map id (Replay.real ρ σ) (replayAt I n pub H (replayPackets ρ σ default) s q) := by
  dsimp only
  let _ := I.group n
  let _ := I.eqKey n
  let _ : DecidableEq (PrimitivesAt I n pub H).Challenge := I.eqChallenge n pub
  intro distinct correct s q
  unfold Instance.real replayAt
  dsimp only
  rw [realRoute_eq_of_tape ρ σ distinct correct default]
  cases replayRoute (replayPackets ρ σ default) s ((I.routines n pub).command H q); rfl

variable (Z A : Controller O) {R : Type} [Fintype R]

/-- Identifies the native runner with the input-independent wire replica
when the tape consists of simulated packets. The relation preserves every
remaining environment and adversary activation and its coherent oracle. -/
theorem replica_accept (packets : Packets (PrimitivesAt I n pub H))
    (s : Cursor O n (Replay (PrimitivesAt I n pub H).Message))
    (ψ : EuclideanSpace ℂ (Joint Z A n R)) :
    accept Z A (replicaEndpoint I n pub H packets) (I.publicWord n ∅ pub)
        (cursorMap Replica.ofReplay s) ψ =
      accept Z A (withRoute (I.real n ∅ pub H) (replayAt I n pub H (fun _ => packets)))
        (I.publicWord n ∅ pub) s ψ :=
  accept_map _ _ _ (replicaEndpoint_route I n pub H packets) Z A _ s ψ

/-- Identifies all live native continuations of the good real branch with
the same replay using the actual input-dependent packets. -/
theorem real_accept_of_tape (ρ : Real.ReceiverTape (PrimitivesAt I n pub H))
    (σ : Real.SenderTape (PrimitivesAt I n pub H)) (default : (PrimitivesAt I n pub H).Message)
    (s : Cursor O n (Replay (PrimitivesAt I n pub H).Message))
    (ψ : EuclideanSpace ℂ (Joint Z A n R)) :
    let _ := I.group n
    let _ := I.eqKey n
    ∀ (_distinct : ∀ b, Real.addresses _ ρ b false ≠ Real.addresses _ ρ b true)
      (_correct : CorrectTape ρ σ),
      accept Z A (I.real n ∅ pub H) (I.publicWord n ∅ pub) (cursorMap (Replay.real ρ σ) s) ψ =
        accept Z A (withRoute (I.real n ∅ pub H) (replayAt I n pub H (replayPackets ρ σ default)))
          (I.publicWord n ∅ pub) s ψ := by
  intro _ _ distinct correct
  exact accept_map _ _ _ (realEndpoint_route_of_tape I n pub H ρ σ default distinct correct) Z A _ s ψ

theorem real_accept (ρ : Real.ReceiverTape (PrimitivesAt I n pub H))
    (σ : Real.SenderTape (PrimitivesAt I n pub H)) (default : (PrimitivesAt I n pub H).Message)
    (s : Cursor O n (Replay (PrimitivesAt I n pub H).Message))
    (ψ : EuclideanSpace ℂ (Joint Z A n R)) :
    let _ := I.group n
    let _ := I.eqKey n
    ∀ (_distinct : ∀ b, Real.addresses _ ρ b false ≠ Real.addresses _ ρ b true)
      (_correct : Real.Correct (PrimitivesAt I n pub H)),
      accept Z A (I.real n ∅ pub H) (I.publicWord n ∅ pub) (cursorMap (Replay.real ρ σ) s) ψ =
        accept Z A (withRoute (I.real n ∅ pub H) (replayAt I n pub H (replayPackets ρ σ default)))
          (I.publicWord n ∅ pub) s ψ := by
  intro _ _ distinct correct
  exact real_accept_of_tape I n pub H Z A ρ σ default s ψ distinct (CorrectTape.ofCorrect ρ σ correct)

end Endpoint

end EchoOT.HonestSimulation
