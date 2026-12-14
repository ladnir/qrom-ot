import EchoOT.BatchOT.Global.AuthenticatedShadow
import EchoOT.BatchOT.Global.AuthenticatedSetupSteps
import EchoOT.BatchOT.Global.ReceiverSimPacket

/-! # The salt prefix of the native authenticated ideal receiver

The private simulator memories in the prefix differ only in their salts. The
ideal OT state and the current authenticated setup state are common to the
whole family. The first effective keys message ends the prefix.
-/

noncomputable section
namespace EchoOT.BatchOT.Global.AuthenticatedIdealPrefix

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact AuthenticatedLayout AuthenticatedShadow
open ReceiverRuntime (Schedule triggerKeys quietStep quietStep_phase withSalt
  quietStep_withSalt triggerKeys_withSalt step_quiet)

variable {P : Params} {Sid : Type}

abbrev State (P : Params) (Sid : Type) :=
  (ReceiverRuntime.Memory P × BatchState P) × Setup P Sid

abbrev Input (P : Params) := (Fin 2 × BatchInput P) ⊕ AuthenticatedReceiver.Control P

/-- All prefix branches have the same ideal OT and authenticated setup state. -/
def family (m : ReceiverRuntime.Memory P) (ot : BatchState P)
    (g : Setup P Sid) (n : P.Salt) : State P Sid := ((withSalt m n, ot), g)

/-- A family in the waiting phase can still receive its first keys message. -/
def allowed (f : P.Salt → State P Sid) (g : Setup P Sid) : Prop :=
  ∃ m ot, m.core.phase = .wait1 ∧ f = family m ot g

/-- Only an effective keys message activates the first salt-dependent branch. -/
def stop : Input P → State P Sid → Bool
  | .inr (.inr q), s => (triggerKeys q s.1.1).isSome
  | _, _ => false

/-- The current writable bank agrees in every branch. -/
theorem bank_agreement {f : P.Salt → State P Sid} {g : Setup P Sid} (h : allowed f g) (n : P.Salt) :
    (f n).2 = g := by
  obtain ⟨_, _, _, rfl⟩ := h
  rfl

variable [Session Sid] [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed]
  [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]

/-- The complete native execution, including stamped setup calls and both arms
of the routed adversary interface. -/
abbrev core (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ) :=
  qgExecMachine (nativeSetup P Sid) (AuthenticatedForward.boundProtocol (P := P) sid)
    (Quantum.GlobalPort.routeAccess (AuthenticatedReceiver.core (P := P) sid encS)) k {1}

/-- The external party interface routes an honest input to the ideal OT and
refuses a corrupted party's direct input. Neither case observes the salt. -/
theorem handle_party (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ)
    (i : Fin 2) (x : BatchInput P) (s : State P Sid) :
    (((core sid encS k).handle (.inl (.inl (i, x)))).run s) =
      if i ∈ ({1} : Finset (Fin 2)) then pure (none, s)
      else let r := inputStep i x s.1.2
        pure (r.1, ((s.1.1, r.2), s.2)) := by
  rcases s with ⟨⟨m, ot⟩, g⟩
  rcases fin_two_cases i with rfl | rfl <;> rfl

/-- A routed adversary party input is ignored by the ideal receiver simulator. -/
theorem handle_routed_input (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ)
    (i : Fin 2) (x : BatchInput P) (s : State P Sid) :
    (((core sid encS k).handle (.inl (.inr (.inl (i, x))))).run s) =
      pure (.inl none, s) := by
  rcases s with ⟨⟨m, ot⟩, g⟩
  rcases fin_two_cases i with rfl | rfl <;> rfl

/-- Before a trigger, a schedule command updates only the simulator memory. -/
theorem handle_quiet (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ)
    (q : Schedule P) (s : State P Sid) (phase : s.1.1.core.phase = .wait1)
    (quiet : triggerKeys q s.1.1 = none) :
    (((core sid encS k).handle (.inl (.inr (.inr q)))).run s) =
      let r := quietStep q s.1.1
      pure (.inr r.1, ((r.2, s.1.2), s.2)) := by
  rcases s with ⟨⟨m, ot⟩, g⟩
  unfold core qgExecMachine
  erw [QMachine.comp_handle_run_below, QMachine.comp_handle_run_below,
    QMachine.gLiftAdversary_handle_adv]
  have h :
      ((((Quantum.GlobalPort.routeAccess (AuthenticatedReceiver.core sid encS)) k {1}).handle
        (.inr q)).run m) =
        pure (.inr (quietStep q m).1, (quietStep q m).2) := by
    change ProbOracleComp.simulate _ ((fun (r, m') => (Sum.inr r, m')) <$>
      ProbOracleComp.simulate (AuthenticatedForward.redirect sid {1}) (ReceiverRuntime.step sid encS q m)) = _
    rw [step_quiet sid encS q m phase quiet]
    rfl
  erw [h]
  rfl

/-- Every ordinary call has a common prefix reply and state transition until
the first effective keys message. -/
theorem prefix_steps (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ) :
    PrefixSteps (core sid encS k) allowed stop := by
  intro f g hf i
  obtain ⟨m, ot, hw, rfl⟩ := hf
  rcases i with ⟨i, x⟩ | (⟨i, x⟩ | q)
  · right
    by_cases hi : i ∈ ({1} : Finset (Fin 2))
    · refine ⟨none, family m ot g, ⟨m, ot, hw, rfl⟩, fun n => ⟨rfl, ?_⟩⟩
      rw [handle_party, ite_eq_left hi]
      rfl
    · refine ⟨(inputStep i x ot).1, family m (inputStep i x ot).2 g,
        ⟨m, _, hw, rfl⟩, fun n => ⟨rfl, ?_⟩⟩
      rw [handle_party, ite_eq_right hi]
      rfl
  · right
    refine ⟨.inl none, family m ot g, ⟨m, ot, hw, rfl⟩, fun n => ⟨rfl, ?_⟩⟩
    exact handle_routed_input sid encS k i x _
  · cases h : triggerKeys q m with
    | none =>
      right
      let r := quietStep q m
      refine ⟨.inr r.1, family r.2 ot g, ⟨r.2, ot, quietStep_phase q m hw, rfl⟩,
        fun n => ⟨?_, ?_⟩⟩
      · simp [stop, family, h]
      · rw [handle_quiet sid encS k q _ hw (by simpa only [family, triggerKeys_withSalt] using h)]
        simp only [family, quietStep_withSalt, r]
        rfl
    | some v =>
      left
      intro n
      simp [stop, family, h]

/-- Accepted foreign writes and denied requests both advance the shared setup
exactly as the native program handler, with no dependence on the private salt. -/
theorem write_steps (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ) :
    WriteSteps (core sid encS k) allowed := by
  intro f g hf c w
  obtain ⟨m, ot, hw, rfl⟩ := hf
  exact ⟨family m ot (g.program c w).2, ⟨m, ot, hw, rfl⟩, fun n =>
    AuthenticatedSetupSteps.handle_program (AuthenticatedForward.boundProtocol (P := P) sid)
      (Quantum.GlobalPort.routeAccess (AuthenticatedReceiver.core sid encS)) k {1}
      c w (withSalt m n, ot) g⟩

/-- The coherent public gate observes the current effective bank. -/
theorem public_gate (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ) :
    Gate (core sid encS k) Prod.snd := by
  rintro c ⟨u,g⟩
  exact AuthenticatedSetupSteps.handle_eval (AuthenticatedForward.boundProtocol (P := P) sid)
    (Quantum.GlobalPort.routeAccess (AuthenticatedReceiver.core sid encS)) k {1} c u g

structure Draw (P : Params) (Sid : Type) where
  bank : Sid → FixedTables.Tables P
  mem : ReceiverCore.Memory P

/-- The actual setup and private memory coins. -/
def coins (encS : ProbComp P.EncCoins) : ProbComp (Draw P Sid) := do
  let bank ← Programmable.independentTables P Sid
  let mem ← (ReceiverCore.controller encS).init
  return ⟨bank, mem⟩

def table (d : Draw P Sid) : Setup P Sid := ⟨readTables d.bank, ProgrammableRO.empty⟩

def states (d : Draw P Sid) := family ⟨{d.mem with phase := .wait1}, none⟩ {} (table d)

omit [Session Sid] [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed]
  [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem start (d : Draw P Sid) : allowed (states d) (table d) :=
  ⟨⟨{d.mem with phase := .wait1}, none⟩, {}, rfl, rfl⟩

private theorem init_eval_wait (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ) :
    (core sid encS k).init.eval = (Programmable.independentTables P Sid).eval.bind fun T =>
      (ReceiverCore.controller encS).init.eval.map (fun m =>
        ((⟨{m with phase := .wait1}, none⟩, ({} : BatchState P)),
          (⟨readTables T, ProgrammableRO.empty⟩ : Setup P Sid))) := by
  erw [qgExecMachine_init]
  change ((do
      let g ← (nativeSetup P Sid k).init
      let ot ← pure ({} : BatchState P)
      let mem ← (fun m => (⟨m, none⟩ : ReceiverRuntime.Memory P)) <$> (ReceiverCore.controller encS).init
      pure ((mem, ot), g)) : ProbComp (State P Sid)).eval = _
  rw [ProbComp.eval_bind, native_init, PMF.bind_map]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.map, Function.comp_def]
  apply congrArg (PMF.bind _)
  funext T
  erw [ProbComp.eval_map, PMF.bind_map]
  simp only [ReceiverCore.controller, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind, Function.comp_def]
  rfl

/-- The native ideal execution's private salt can be sampled last, independently
of the authenticated setup and the other simulator coins. -/
theorem init_law (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ) :
    (core sid encS k).init.eval = (coins (Sid := Sid) encS).eval.bind fun d =>
      (Cslib.Probability.PMF.uniformOfFintype P.Salt).map (states d) := by
  rw [init_eval_wait]
  simp only [coins, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, states, table]
  apply congrArg (PMF.bind _)
  funext T
  exact ReceiverSimPacket.init_resalt encS (fun m => PMF.pure
    (((⟨{m with phase := .wait1}, none⟩ : ReceiverRuntime.Memory P), ({} : BatchState P)),
      (⟨readTables T, ProgrammableRO.empty⟩ : Setup P Sid)))

end EchoOT.BatchOT.Global.AuthenticatedIdealPrefix
