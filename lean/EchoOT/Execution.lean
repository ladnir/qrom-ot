module

public import EchoOT.Interaction
public import EchoOT.Network
public import EchoOT.CircuitPort

/-!
# Quantum callers at the OT's classical ports

Fix the honest tapes and the oracle table. A finite caller emits a classical
command at each activation. Direct inputs reach honest roles, an adversarial
party command reaches a corrupt role, and network commands go to the
authenticated scheduler. The ideal backend uses the same party routing rules.
-/

public section

namespace EchoOT.Execution

inductive Command (In Net : Type) where
  | honestParty (i : Fin 2) (input : In)
  | corruptParty (i : Fin 2) (input : In)
  | network (command : Net)

inductive Reply (Out Net : Type) where
  | party (out : Option Out)
  | network (reply : Net)

def route {In Out NQ NR T : Type} (C : Finset (Fin 2))
    (party : Fin 2 → In → T → Option Out × T) (net : NQ → T → NR × T)
    (state : T) (cmd : Command In NQ) : Reply Out NR × T :=
  match cmd with
  | .honestParty i x =>
    if i ∈ C then (.party none, state) else Prod.map Reply.party id (party i x state)
  | .corruptParty i x =>
    if i ∈ C then Prod.map Reply.party id (party i x state) else (.party none, state)
  | .network q => Prod.map Reply.network id (net q state)

def real {K : Type} [AddCommGroup K] [DecidableEq K] (P : Real.Primitives K)
    [DecidableEq P.Challenge] (C : Finset (Fin 2)) :=
  route C (Network.partyStep (P := P) C) (Network.netStep C)

def ideal (M : Type) (C : Finset (Fin 2)) :=
  route C (Ideal.inputStep (M := M)) Ideal.scheduleStep

section Native

open Cslib Cslib.Crypto.Protocols.UC

/-- Run the same activation through cslib's actual corruption router. -/
def native {In Out NQ NR : Type} (π : Protocol 2 In Out NQ NR)
    (κ : Nat) (C : Finset (Fin 2)) (s : (π κ C).State) (command : Command In NQ) :
    ProbOracleComp OracleSpec.empty (Reply Out NR × (π κ C).State) :=
  let M := corruptRouter C (π κ C)
  match command with
  | .honestParty i x =>
    Prod.map Reply.party id <$> (M.handle (.inl (i,x))).run s
  | .corruptParty i x =>
    Prod.map (Sum.elim Reply.party Reply.network) id <$> (M.handle (.inr (.inl (i,x)))).run s
  | .network q =>
    Prod.map (Sum.elim Reply.party Reply.network) id <$> (M.handle (.inr (.inr q))).run s

variable {K : Type} [AddCommGroup K] [DecidableEq K] (P : Real.Primitives K)
  [DecidableEq P.Challenge] (draw : Nat → ProbComp (Real.ReceiverTape P × Real.SenderTape P))

theorem native_real_step (κ : Nat) (C : Finset (Fin 2)) (s : Network.State P)
    (command : Command (Ideal.Input P.Message) (Network.Query P)) :
    native (Network.protocol P draw) κ C s command = pure (real P C s command) := by
  cases command with
  | honestParty i x | corruptParty i x =>
    by_cases h : i ∈ C <;>
      simp [native, real, route, corruptRouter, Network.protocol, h, Prod.map, StateT.run] <;> rfl
  | network q =>
    simp [native, real, route, corruptRouter, Network.protocol, Prod.map, StateT.run]
    rfl

theorem native_ideal_step (M : Type) (κ : Nat) (C : Finset (Fin 2)) (s : Ideal.State M)
    (command : Command (Ideal.Input M) Ideal.Schedule) :
    native (Ideal.functionality M).toProtocol κ C s command = pure (ideal M C s command) := by
  cases command with
  | honestParty i x | corruptParty i x =>
    by_cases h : i ∈ C <;> simp [native, ideal, route, corruptRouter,
      IdealFunctionality.toProtocol, Ideal.functionality, h, Prod.map, StateT.run] <;> rfl
  | network q =>
    simp [native, ideal, route, corruptRouter, IdealFunctionality.toProtocol,
      Ideal.functionality, Prod.map, StateT.run]
    rfl

end Native

/-- An encoded finite command alphabet permits finite-width quantum
activations even when a high-level command has an unbounded index.
The caller sees only the previous public reply and its private workspace. -/
noncomputable def experiment {In Out NQ NR T Token W : Type}
    [Fintype Token] [Fintype W] (server : T → Command In NQ → Reply Out NR × T)
    (decode : Token → Command In NQ) (test : Reply Out NR → Finset W)
    (steps : List (Interaction.Activation Token (Reply Out NR) W))
    (state : T) (ψ : EuclideanSpace ℂ W) : ℝ :=
  Interaction.accept (fun s q => server s (decode q)) test steps state (.party none) ψ

/-- On normalized input every interaction with either backend has a valid
acceptance probability, including schedules chosen from quantum measurements. -/
theorem normalized_experiment {In Out NQ NR T Token W : Type} [Fintype Token] [Fintype W]
    (server : T → Command In NQ → Reply Out NR × T) (decode : Token → Command In NQ)
    (test : Reply Out NR → Finset W) (steps : List (Interaction.Activation Token (Reply Out NR) W))
    (s : T) (ψ : EuclideanSpace ℂ W) (unit : ‖ψ‖ = 1) :
    0 ≤ experiment server decode test steps s ψ ∧ experiment server decode test steps s ψ ≤ 1 := by
  simpa only [experiment, unit, one_pow] using Interaction.probability_bounds
    (fun s q => server s (decode q)) test steps s (.party none) ψ

section Circuits

open Cslib.Quantum

variable {In Out NQ NR T : Type}
variable (server : T → Command In NQ → Reply Out NR × T)
variable (F G : UniformOracleCircuitFamily) (κ : Nat) (firstWord : List Bool)
variable (decode : CircuitPort.Reply F κ firstWord → Command In NQ)
variable (encode : Reply Out NR → List Bool)

/-- The first circuit's measured output supplies a command. Its actual
server reply supplies the classical input to the second native circuit. -/
def nextWord (s : T) (o : CircuitPort.Reply F κ firstWord) : List Bool :=
  encode (server s (decode o)).1

/-- One session's oracle on length-tagged binary query and response registers. -/
abbrev EncodedOracle := (q r : Nat) → (Fin q → Bool) → (Fin r → Bool)

def tableAt (F : UniformOracleCircuitFamily) (κ : Nat) (word : List Bool)
    (H : EncodedOracle) : CircuitPort.Table F κ word :=
  H (CircuitPort.Description F κ word).queryWidth (CircuitPort.Description F κ word).responseWidth

/-- Two native circuit activations around an OT port preserve total weight.
The retained quantum wires are relabelled by a wire permutation, and the
second circuit's input can depend on the measured command via the reply.
Both circuits query the same session table at their declared widths. -/
theorem successive_circuits
    (s : T) (H : EncodedOracle)
    (wires : ∀ word, {j // ¬ ∃ i, CircuitPort.replyWires F κ firstWord i = j} ≃
      Fin (CircuitPort.Description G κ word).quantumInputWidth)
    (ψ : EuclideanSpace ℂ (CircuitPort.InputLabel F κ firstWord)) :
    (∑ o, let word := nextWord server F κ firstWord decode encode s o
      let carry := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Equiv.arrowCongr (wires word) (Equiv.refl Bool))
      ∑ k, ‖CircuitPort.branch G κ word (tableAt G κ word H) k
        (carry (CircuitPort.branch F κ firstWord (tableAt F κ firstWord H) o ψ))‖ ^ 2) = ‖ψ‖ ^ 2 := by
  let first := CircuitPort.activation F κ firstWord (tableAt F κ firstWord H) ψ
  calc
    _ = ∑ o, (ClassicalPort.emit first o).1 := by
      apply Finset.sum_congr rfl
      intro o _
      dsimp only
      let word := nextWord server F κ firstWord decode encode s o
      let carry := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Equiv.arrowCongr (wires word) (Equiv.refl Bool))
      let v := carry (CircuitPort.branch F κ firstWord (tableAt F κ firstWord H) o ψ)
      change (∑ k, (ClassicalPort.emit (CircuitPort.activation G κ word (tableAt G κ word H) v) k).1) = _
      rw [ClassicalPort.sum_weight, LinearIsometry.norm_map]
      exact congrArg (fun a : ℝ => a ^ 2) (carry.norm_map _)
    _ = _ := (ClassicalPort.sum_weight first).trans (by simp [first])

end Circuits

end EchoOT.Execution
