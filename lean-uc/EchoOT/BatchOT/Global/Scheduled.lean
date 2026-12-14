import EchoOT.BatchOT.Global.ScheduledGate
import EchoOT.BatchOT.Global.FixedTables
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup

/-! # Adaptive executions of the four-port batch OT oracle

Condition on one sample of the native FS initializer. Its tables determine both
the four local hash commands and the target part of the public oracle. The
environment has a direct global-setup port in CSLib, including before either
party receives input. The two experiments below use the same initialization
and differ only in the operation performed on the wires lent to that port. -/

noncomputable section
namespace EchoOT.BatchOT.Global.Scheduled

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq FS SessionRouting FourPort

abbrev PublicSpec (_ : Unit) := Unit
abbrev PublicWires (width : ℕ) (_ : ℕ) (_ : Unit) := Fin width

/-- A read-only global setup. It applies the given operation on the caller's
lent wires. Its only classical return value is unit. -/
def publicSetup {width : ℕ} (U : Gate width) :
    QGlobalSetup (PublicWires width) PublicSpec :=
  fun _ => {
    State := Unit
    init := pure ()
    handle := fun _ _ => do
      let _ ← ProbOracleComp.query (.inl ⟨width, Function.Embedding.inr, .unitary U⟩)
      pure ((), ()) }

/-- Preserve native device instructions when extending a closed FS handler
with the public oracle import. -/
private def liftClosed {V : Type} {width : ℕ} :
    (q : QOp V ⊕ (Σ _ : Empty, Empty ↪ V)) →
      ProbOracleComp (QPorts V (fun _ : Unit => Fin width) PublicSpec)
        ((QPorts V (fun _ : Empty => Empty) OracleSpec.empty) q)
  | .inl op => ProbOracleComp.query (spec := QPorts V (fun _ : Unit => Fin width) PublicSpec)
      (.inl op)
  | .inr ⟨i, _⟩ => nomatch i

variable {P : Params} {Sid : Type} {a b : ℕ} [DecidableEq Sid]

/-- Native party and network activations conditional on the initial FS state.
The party handler includes both input and poll. The network handler includes
deliveries, reads, injections and all four local hashes. -/
def conditioned (width : ℕ) (initial : FS.State P) :
    QGlobalProtocol 2 (BatchInput P) (OTOutput P.Output) (FS.Query P) (Option (FS.Message P))
      (PublicWires width) PublicSpec (fun _ => Empty) (fun _ => LP P) (fun _ => FS.lend P) :=
  fun _ C => {
    State := FS.State P
    init := pure initial
    handle := fun q st => ProbOracleComp.simulate liftClosed
      (((FixedTables.native C initial).handle q).run st) }

variable (L : Layout P Sid a b) (sid : Sid) (foreign : Word a → Word b)

/-- The setup gate depends on just the four immutable tables. Two native FS
states with the same tables may have different coins, inputs, and mailboxes. -/
theorem gate_eq_of_tables {s t : FS.State P} (h : FixedTables.ofState s = FixedTables.ofState t) :
    scheduledGate L s sid foreign = scheduledGate L t sid foreign := by
  have ans (k : HashPort) : k.answer P s = k.answer P t := by
    cases k with
    | main => exact congrArg (mainFun P) (congrArg FixedTables.Tables.main h)
    | bind => exact congrArg (bindFun P) (congrArg FixedTables.Tables.bind h)
    | first =>
      change onBits (α := P.Flight1) _ = onBits (α := P.Flight1) _
      rw [show s.H.first = t.H.first from congrArg FixedTables.Tables.first h]
    | challenge =>
      simp only [HashPort.answer]
      rw [show s.H.challenge = t.H.challenge from congrArg FixedTables.Tables.challenge h]
  simp only [scheduledGate_eq_xorGate]
  congr 1
  funext x
  unfold direct
  split
  · rfl
  · rw [ans]

/-- At any stopping prefix of the native protocol, recomputing the routed
operation from the live OT state gives the original public operation. -/
theorem gate_after_native_prefix (C : Finset (Fin 2)) (initial : FS.State P)
    {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts W (Sum.elim (LP P) (FS.lend P))
      (protocolSpec 2 (BatchInput P) (OTOutput P.Output) (FS.Query P) (Option (FS.Message P)))) α)
    (ρ : DeviceState (Wires.card W) Ref Unit)
    {x} (hx : x ∈ ((FixedTables.native C initial).runState Z ρ).support) :
    scheduledGate L x.2 sid foreign = scheduledGate L initial sid foreign :=
  gate_eq_of_tables L sid foreign (FixedTables.native_runState_tables C initial Z ρ x hx)

abbrev Adv (P : Params) (width : ℕ) (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) :=
  QGlobalExecAdversary 2 (BatchInput P) (OTOutput P.Output) (FS.Query P) (Option (FS.Message P))
    AdvQ AdvR (PublicWires width) PublicSpec (fun _ => LP P) (fun _ => FS.lend P) LAdv

variable {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type}
variable (A : Adv P (a+b) AdvQ AdvR LAdv) (C : Finset (Fin 2)) (κ : ℕ)

/-- Every possible result of one direct environment hash has exactly the
old classical state of the adversary, the batch OT protocol and the setup.
This holds in particular with empty mailboxes before the first party input. -/
theorem public_call_state {W : Type} (U : Gate (a+b)) (initial : FS.State P)
    (e : Sum.elim (Sum.elim (LP P) (LAdv κ)) (PublicWires (a+b) κ) (.inr ()) ↪ W)
    (st : ((qgExecMachine (publicSetup U) (conditioned (a+b) initial) A κ C).host W).State)
    {out} (h : out ∈ OracleComp.support
      ((((qgExecMachine (publicSetup U) (conditioned (a+b) initial) A κ C).host W).handle
          (.inr ⟨.inr (), e⟩)).run st)) :
    out.2 = st := by
  rw [qgExecMachine_host_setup (publicSetup U) (conditioned (a+b) initial) A κ C () e st] at h
  obtain ⟨v, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
  exact Prod.ext rfl (@Subsingleton.elim Unit _ _ _)

/-- The closed scheduled machines coincide for each initial sample. The
environment can access the public port independently of the adversary. -/
theorem machine_eq (initial : FS.State P) :
    qgExecMachine (publicSetup (scheduledGate L initial sid foreign))
        (conditioned (a+b) initial) A κ C =
    qgExecMachine (publicSetup (xorGate (direct L initial sid foreign)))
        (conditioned (a+b) initial) A κ C := by
  rw [scheduledGate_eq_xorGate]

/-- An arbitrary adaptive program may stop at any prefix and return any
observable. The initial query wires may be entangled with a finite reference.
The environment may measure a hash answer before choosing a party, network
or global action. -/
theorem run_withReference (initial : FS.State P) {W Ref α : Type} [Wires W]
    [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts W
      (Sum.elim (Sum.elim (LP P) (LAdv κ)) (PublicWires (a+b) κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR ⊕ₒ PublicSpec)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (qgExecMachine (publicSetup (scheduledGate L initial sid foreign))
      (conditioned (a+b) initial) A κ C).run Z ρ =
    (qgExecMachine (publicSetup (xorGate (direct L initial sid foreign)))
      (conditioned (a+b) initial) A κ C).run Z ρ := by
  rw [machine_eq]

abbrev Env (P : Params) (width : ℕ) (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) :=
  QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR
    (PublicWires width) PublicSpec (fun _ => LP P) LAdv

/-- Equality also holds jointly with the final classical state, so the
delivery phase and both mailboxes can be inspected at any stopping prefix. -/
theorem runState_withReference (initial : FS.State P) {W Ref α : Type} [Wires W]
    [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts W
      (Sum.elim (Sum.elim (LP P) (LAdv κ)) (PublicWires (a+b) κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR ⊕ₒ PublicSpec)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (qgExecMachine (publicSetup (scheduledGate L initial sid foreign))
      (conditioned (a+b) initial) A κ C).runState Z ρ =
    (qgExecMachine (publicSetup (xorGate (direct L initial sid foreign)))
      (conditioned (a+b) initial) A κ C).runState Z ρ := by
  exact congrArg (fun U : Gate (a+b) =>
    (show PMF (α × (((A κ C).State × FS.State P) × Unit)) from
      (qgExecMachine (publicSetup U) (conditioned (a+b) initial) A κ C).runState Z ρ))
    (scheduledGate_eq_xorGate L initial sid foreign)

/-- Average the pointwise execution identity over the exact native FS sampler.
Each side draws it once, before any activation. Foreign answers stay fixed for
the run; the equality therefore also survives averaging over those answers. -/
theorem sampled_qgExec [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    (enc : ProbComp P.EncCoins) (keys : ProbComp P.KeyCoins)
    (Z : Env P (a+b) AdvQ AdvR LAdv) (z : List Bool) :
    ((FS.protocol P enc keys κ C).init.eval.bind fun initial =>
      qgExec (publicSetup (scheduledGate L initial sid foreign)) (conditioned (a+b) initial)
        A C Z κ z) =
    ((FS.protocol P enc keys κ C).init.eval.bind fun initial =>
      qgExec (publicSetup (xorGate (direct L initial sid foreign))) (conditioned (a+b) initial)
        A C Z κ z) := by
  exact congrArg (fun G : FS.State P → Gate (a+b) =>
    (show ProbComp (FS.State P) from (FS.protocol P enc keys κ C).init).eval.bind fun st =>
      qgExec (publicSetup (G st)) (conditioned (a+b) st) A C Z κ z)
    (funext (fun st => scheduledGate_eq_xorGate L st sid foreign))

end EchoOT.BatchOT.Global.Scheduled
