import EchoOT.BatchOT.Global.ReceiverRuntimeHybrid
import EchoOT.BatchOT.Global.AuthReceiverReplayMatch
import EchoOT.BatchOT.Global.AuthenticatedReceiver

/-! # The absorbed caller and the legacy public schedule -/

noncomputable section
namespace EchoOT.BatchOT.Global.AuthReceiverReplayCaller

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Caller outside Inside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open EchoOT.BatchOTq AuthenticatedLayout AuthenticatedAbsorb AuthReceiverReplay Programmable SessionRouting
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid W AQ AR : Type} [Session Sid] {LA : ℕ → AQ → Type}

abbrev Command (P : Params) := (Fin 2 × BatchInput P) ⊕ AuthenticatedReceiver.Control P
abbrev LocalL (P : Params) (k : ℕ) := Sum.elim (ReceiverReal.PL P k) (AuthenticatedReceiver.Lend P k)
abbrev LocalR (P : Params) := execSpec 2 (BatchInput P) (OTOutput P.Output)
  (AuthenticatedReceiver.Control P) (AuthenticatedReceiver.Return P)

abbrev LegacyCommand (P : Params) := (Fin 2 × BatchInput P) ⊕ Schedule P
abbrev LegacyL (P : Params) (k : ℕ) :=
  Sum.elim (ReceiverReal.PL P k) (ReceiverReal.NL P k)
abbrev LegacyR (P : Params) := execSpec 2 (BatchInput P) (OTOutput P.Output)
  (Schedule P) (Option (FS.Message P))

abbrev ScopedCaller (P : Params) (t : Sid) (C : Finset (Fin 2)) (AQ AR : Type)
    (LA : ℕ → AQ → Type) :=
  QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) AQ AR
    (fun k => Inside (outside (held t 2) Position.party C) (SetupL P Sid k))
    (Inside (outside (held t 2) Position.party C) (SetupR P)) (ReceiverReal.PL P) LA

theorem joint_permitted (t : Sid) (C : Finset (Fin 2))
    (A : AuthenticatedReceiver.RealAdv P t AQ AR LA) (Z : ScopedCaller P t C AQ AR LA)
    (k : ℕ) (z : List Bool) :
    ProbOracleComp.QueriesSatisfy (AuthReceiverReplayMatch.permitted t C) (joint A C Z k z) := by
  refine ProbOracleComp.QueriesSatisfy.mono (joint_scoped A C Z k z) ?_
  rintro (_ | ⟨_ | ⟨_,_⟩,_⟩) h <;> exact h

/-- Independent external budgets for direct evaluations and submitted write entries. -/
def evalCost : Quantum.ProgrammableRO.Request (Value (P := P)) → ℕ
  | .eval => 1
  | .program _ => 0

def writeCost : Quantum.ProgrammableRO.Request (Value (P := P)) → ℕ
  | .eval => 0
  | .program w => w.length

theorem joint_budget (t : Sid) (C : Finset (Fin 2))
    (A : AuthenticatedReceiver.RealAdv P t AQ AR LA) (Z : ScopedCaller P t C AQ AR LA)
    (k : ℕ) (z : List Bool) (calls writes : AQ → ℕ) {Q Qw : ℕ}
    (ha : ∀ q st, OracleComp.IsCostBounded (portCost (direct (evalCost (P := P))))
      (((A.machine k C).handle q).run st) (calls q))
    (hw : ∀ q st, OracleComp.IsCostBounded (portCost (direct (writeCost (P := P))))
      (((A.machine k C).handle q).run st) (writes q))
    (za : OracleComp.IsCostBounded (portCost (includingAdv (evalCost (P := P)) calls)) (Z k z) Q)
    (zw : OracleComp.IsCostBounded (portCost (includingAdv (writeCost (P := P)) writes)) (Z k z) Qw) :
    OracleComp.IsCostBounded (portCost inputCost) (joint A C Z k z) (Q + Qw) := by
  have h := (joint_cost A C Z k z _ calls ha za).add (joint_cost A C Z k z _ writes hw zw)
  refine h.of_le ?_
  rintro (_ | _ | ⟨_ | ⟨_, _ | _⟩, _⟩) <;> simp [portCost, inputCost, direct, evalCost, writeCost]

/-- Drop a routed party request in the legacy environment, which exposes
only the ordinary party port and network schedule. -/
def narrowCall (k : ℕ) :
    (q : QOp W ⊕ (Σ j, Sum.elim (LocalL P k) (PublicLend (A P Sid) (B P)) j ↪ W)) →
      ProbOracleComp (Ports P Sid W (LegacyL P k) (LegacyR P)) (Ports P Sid W (LocalL P k) (LocalR P) q)
  | .inl op => ProbOracleComp.query (spec := Ports P Sid W (LegacyL P k) (LegacyR P)) (.inl op)
  | .inr ⟨.inl (.inl x),e⟩ =>
    ProbOracleComp.query (spec := Ports P Sid W (LegacyL P k) (LegacyR P)) (.inr ⟨.inl (.inl x),e⟩)
  | .inr ⟨.inl (.inr (.inl _)),_⟩ => pure (.inl none)
  | .inr ⟨.inl (.inr (.inr q)),e⟩ =>
    Sum.inr <$> ProbOracleComp.query (spec := Ports P Sid W (LegacyL P k) (LegacyR P))
      (.inr ⟨.inl (.inr q),e⟩)
  | .inr ⟨.inr .eval,e⟩ =>
    ProbOracleComp.query (spec := Ports P Sid W (LegacyL P k) (LegacyR P)) (.inr ⟨.inr .eval,e⟩)

def narrow {α : Type} (k : ℕ) (Y : ProbOracleComp (Ports P Sid W (LocalL P k) (LocalR P)) α) :=
  ProbOracleComp.simulate (narrowCall k) Y

theorem narrow_cost {α : Type} (k : ℕ) (Y : ProbOracleComp (Ports P Sid W (LocalL P k) (LocalR P)) α)
    {q : ℕ} (h : OracleComp.IsCostBounded (portCost outputCost) Y q) :
    OracleComp.IsCostBounded (portCost outputCost) (narrow k Y) q := by
  rw [narrow, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine h.interpret fun v => ?_
  rcases v with n | op | ⟨((p | (r | schedule)) | ⟨⟩), e⟩
  · change OracleComp.IsCostBounded _ (ProbOracleComp.sample (ProbComp.unifFin n)) 0
    rw [ProbOracleComp.sample_eq_liftLeft, ProbComp.unifFin, OracleComp.liftLeft_query]
    exact OracleComp.IsCostBounded.query _
  · exact OracleComp.IsCostBounded.query _
  · exact OracleComp.IsCostBounded.query _
  · exact .pure _ 0
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  · exact OracleComp.IsCostBounded.query _

variable [DecidableEq Sid]

/-- The bounded absorbed caller compiled over the public setup, with only
party and scheduler requests left. -/
def compile (t : Sid) (C : Finset (Fin 2)) (A : AuthenticatedReceiver.RealAdv P t AQ AR LA)
    (Z : ScopedCaller P t C AQ AR LA) (k : ℕ) (z : List Bool) :=
  narrow k (((machine (P := P) (L := LocalL P k) (R := LocalR P) t).host
    ((joint A C Z).Reg k)).link (joint A C Z k z))

theorem compile_cost (t : Sid) (C : Finset (Fin 2))
    (A : AuthenticatedReceiver.RealAdv P t AQ AR LA) (Z : ScopedCaller P t C AQ AR LA)
    (k : ℕ) (z : List Bool) {b : ℕ}
    (h : OracleComp.IsCostBounded (portCost inputCost) (joint A C Z k z) b) :
    OracleComp.IsCostBounded (portCost outputCost) (compile t C A Z k z) b :=
  narrow_cost _ _ (link_cost t _ h)

/-- Lift a legacy classical step to the larger interface. A routed party
request has no effect on the old protocol. -/
def liftStep {σ : Type} (step : ∀ j, σ → PMF (LegacyR P j × σ)) :
    ∀ j, σ → PMF (LocalR P j × σ)
  | .inl p, s => step (.inl p) s
  | .inr (.inl _), s => PMF.pure (.inl none,s)
  | .inr (.inr q), s => (step (.inr q) s).map (Prod.map Sum.inr id)

omit [DecidableEq Sid] in
theorem run_narrow {α σ Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (base : σ → Word (A P Sid) → Word (B P)) (step : ∀ j, σ → PMF (LegacyR P j × σ)) (k : ℕ)
    (Y : ProbOracleComp (Ports P Sid W (LocalL P k) (LocalR P)) α) (s : Runtime W Ref σ) :
    ProbOracleComp.runWith (oldHandler (L := LegacyL P k) base step) (narrow k Y) s =
      ProbOracleComp.runWith (oldHandler (L := LocalL P k) base (liftStep step)) Y s := by
  rw [narrow, ProbOracleComp.runWith_simulate]
  congr 1
  funext q x
  rcases q with op | ⟨(p | p | q) | ⟨⟩,e⟩
  · exact ProbOracleComp.runWith_query _ _ _
  · exact ProbOracleComp.runWith_query _ _ _
  · obtain ⟨s,ρ⟩ := x
    simp [narrowCall, ProbOracleComp.runWith_pure, oldHandler, liftStep]
  · simp [narrowCall, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, oldHandler,
      liftStep, PMF.map_comp, Function.comp_def]
  · exact ProbOracleComp.runWith_query _ _ _
/-- Package the compiled program as the legacy environment. Its advice is
the original advice extended by idle adversary and replay registers. -/
def environment (t : Sid) (C : Finset (Fin 2)) (A : AuthenticatedReceiver.RealAdv P t AQ AR LA)
    (Z : ScopedCaller P t C AQ AR LA) : ReceiverRuntimeHybrid.Env P Sid where
  Reg k := ((joint A C Z).Reg k) ⊕ Scratch P Sid
  prog := compile t C A Z
  init k z := zeroExtend ((joint A C Z).init k z) (Wires.card (Scratch P Sid))

theorem environment_cost (t : Sid) (C : Finset (Fin 2))
    (A : AuthenticatedReceiver.RealAdv P t AQ AR LA) (Z : ScopedCaller P t C AQ AR LA)
    (k : ℕ) (z : List Bool) (calls writes : AQ → ℕ) {Q Qw : ℕ}
    (ha : ∀ q st, OracleComp.IsCostBounded (portCost (direct (evalCost (P := P))))
      (((A.machine k C).handle q).run st) (calls q))
    (hw : ∀ q st, OracleComp.IsCostBounded (portCost (direct (writeCost (P := P))))
      (((A.machine k C).handle q).run st) (writes q))
    (za : OracleComp.IsCostBounded (portCost (includingAdv (evalCost (P := P)) calls)) (Z k z) Q)
    (zw : OracleComp.IsCostBounded (portCost (includingAdv (writeCost (P := P)) writes)) (Z k z) Qw) :
    OracleComp.IsCostBounded (portCost outputCost) (environment t C A Z k z) (Q + Qw) :=
  compile_cost t C A Z k z (joint_budget t C A Z k z calls writes ha hw za zw)
/-- The legacy environment has the complete output law of the original
authenticated caller whenever the endpoint activation kernels couple. -/
theorem environment_run (t : Sid) (C : Finset (Fin 2))
    (A : AuthenticatedReceiver.RealAdv P t AQ AR LA) (Z : ScopedCaller P t C AQ AR LA)
    (k : ℕ) (z : List Bool) {σ τ : Type}
    {pub : σ → Bank P Sid} {step : ∀ j, σ → PMF (LegacyR P j × σ)}
    {native : ∀ j, τ × Bank P Sid → PMF (LocalR P j × τ × Bank P Sid)}
    {I : σ → τ → Prop}
    (K : AuthReceiverReplayMatch.ClassicalCoupling t pub (liftStep step) native I)
    (s : σ) (u : τ) (g : Bank P Sid) (hi : I s u)
    (hg : agrees t ([] : Cache P Sid) (pub s) g) :
    (ProbOracleComp.runWith (oldHandler (L := LegacyL P k) (bankAnswer ∘ pub) step)
      (environment t C A Z k z) (s,(environment t C A Z).init k z)).map Prod.fst =
    (ProbOracleComp.runWith (AuthReceiverReplayMatch.nativeHandler native)
      (joint A C Z k z) ((u,g),(joint A C Z).init k z)).map Prod.fst := by
  change (ProbOracleComp.runWith _ (narrow k _) _).map Prod.fst = _
  erw [run_narrow]
  exact AuthReceiverReplayMatch.run_native K _ (joint_permitted t C A Z k z) s u g _ hi hg
end EchoOT.BatchOT.Global.AuthReceiverReplayCaller
