import QromOT.Global.Authenticated.Shadow
import QromOT.Global.Authenticated.SetupSteps
import QromOT.Security.Receiver.Bind.Uniform

/-! # The real sender's prefix before its first response -/

noncomputable section
namespace QromOT.BatchOT.Global.AuthenticatedRealPrefix

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open QromOT.BatchOT QromOT.BatchOTq AuthenticatedLayout AuthenticatedShadow
open ReceiverRuntime (Schedule)
open ReceiverRealReads (Memory)

variable {P : Params} {Sid : Type}

/-- Replace just the salt in the sender's tape. -/
def withSalt (m : Memory P) (η : P.Salt) : Memory P := { m with coins := { m.coins with η := η } }

private def starts (m : Memory P) : Bool :=
  match m.fromReceiver, m.sender, m.sentPayload with
  | some (.keys _), none, false => true
  | _, _, _ => false

/-- Detect the first invocation of the sender's response code from the native network schedule. -/
def scheduleStop (q : Schedule P) (m : Memory P) : Bool :=
  match q with
  | .deliver i => if i = 0 then starts m else false
  | .inject i msg => if i = 1 then starts { m with fromReceiver := some msg } else false
  | .read _ => false

private theorem starts_keys (m : Memory P) (h : starts m = true) :
    ∃ K, m.fromReceiver = some (.keys K) ∧ m.sender = none ∧ m.sentPayload = false := by
  unfold starts at h
  split at h
  · exact ⟨_, by assumption, by assumption, by assumption⟩
  · contradiction

/-- A stop invokes exactly the original salted response code and records its packet. A sender
delivery uses the pending keys, and a receiver injection uses the keys it just supplied. -/
theorem schedule_trigger [Nonempty P.Seed] (dflt : P.Table) (q : Schedule P) (m : Memory P)
    (h : scheduleStop q m = true) :
    ∃ K, ReceiverReal.schedule dflt q m = (do
      let r ← ReceiverRealReads.response dflt m.coins K
      let msg := some (.response r.1)
      pure (msg, {m with sender := some r, fromSender := msg, fromReceiver := some (.keys K)})) := by
  cases q with
  | read i => contradiction
  | deliver i =>
    fin_cases i
    · obtain ⟨K, hk, hs, hp⟩ := starts_keys m (by simpa [scheduleStop] using h)
      refine ⟨K, ?_⟩
      simp [ReceiverReal.schedule, ReceiverRealReads.senderStep, hk, hs, hp]
    · contradiction
  | inject i msg =>
    fin_cases i
    · contradiction
    · obtain ⟨K, hk, hs, hp⟩ := starts_keys {m with fromReceiver := some msg}
        (by simpa [scheduleStop] using h)
      change some msg = some (.keys K) at hk
      change m.sender = none at hs
      change m.sentPayload = false at hp
      have hmsg := Option.some.inj hk
      subst msg
      exact ⟨K, by simp [ReceiverReal.schedule, ReceiverRealReads.senderStep, hs, hp]⟩

private theorem scheduleStop_withSalt (q : Schedule P) (m : Memory P) (η : P.Salt) :
    scheduleStop q (withSalt m η) = scheduleStop q m := by
  cases q <;> rfl

/-- Classical transition on the prefix. A nontriggering injection can fill the mailbox, and a
read can inspect either mailbox. No prefix action inspects the private tape. -/
private def quiet (q : Schedule P) (m : Memory P) : Option (FS.Message P) × Memory P :=
  match q with
  | .read i => ((if i = 0 then m.fromSender else m.fromReceiver), m)
  | .inject i msg => (none, if i = 1 then { m with fromReceiver := some msg } else m)
  | .deliver _ => (none, m)

private theorem quiet_withSalt (q : Schedule P) (m : Memory P) (η : P.Salt) :
    quiet q (withSalt m η) = Prod.map id (withSalt · η) (quiet q m) := by
  cases q with
  | read i => rfl
  | deliver i => rfl
  | inject i msg => by_cases hi : i = 1 <;> simp [quiet, hi, withSalt]

private theorem quiet_preserve (q : Schedule P) (m : Memory P) :
    (quiet q m).2.sender = m.sender ∧ (quiet q m).2.sentPayload = m.sentPayload := by
  cases q with
  | read i => exact ⟨rfl, rfl⟩
  | deliver i => exact ⟨rfl, rfl⟩
  | inject i msg => by_cases hi : i = 1 <;> simp [quiet, hi]

private theorem schedule_quiet [Nonempty P.Seed] (dflt : P.Table) (q : Schedule P) (m : Memory P)
    (h : scheduleStop q m = false) (hs : m.sender = none) (hp : m.sentPayload = false) :
    ReceiverReal.schedule dflt q m = pure (quiet q m) := by
  cases q with
  | read i => rfl
  | deliver i =>
    fin_cases i
    · cases hm : m.fromReceiver with
      | none => simp [ReceiverReal.schedule, ReceiverRealReads.senderStep, quiet, hm]
      | some msg =>
        cases msg <;> simp_all [scheduleStop, starts, ReceiverReal.schedule,
          ReceiverRealReads.senderStep, quiet]
    · rfl
  | inject i msg =>
    fin_cases i
    · rfl
    · cases msg <;> simp_all [scheduleStop, starts, ReceiverReal.schedule,
        ReceiverRealReads.senderStep, quiet]

private def partyResult (i : Fin 2) (x : BatchInput P) (m : Memory P) :
    Option (OTOutput P.Output) × Memory P :=
  if i = 0 then ReceiverRealReads.party i x m else (none, m)

private theorem partyResult_withSalt (i : Fin 2) (x : BatchInput P) (m : Memory P) (η : P.Salt) :
    partyResult i x (withSalt m η) = Prod.map id (withSalt · η) (partyResult i x m) := by
  fin_cases i <;> cases x <;> cases hm : m.pairs <;>
    simp [partyResult, ReceiverRealReads.party, withSalt, hm]

private theorem partyResult_preserve (i : Fin 2) (x : BatchInput P) (m : Memory P) :
    (partyResult i x m).2.sender = m.sender ∧ (partyResult i x m).2.sentPayload = m.sentPayload := by
  fin_cases i <;> cases x <;> cases hm : m.pairs <;>
    simp [partyResult, ReceiverRealReads.party, hm]

variable [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

abbrev LocalQuery (P : Params) := (Fin 2 × BatchInput P) ⊕ AuthenticatedReceiver.Control P
abbrev LocalReply (P : Params) := execSpec 2 (BatchInput P) (OTOutput P.Output)
  (AuthenticatedReceiver.Control P) (AuthenticatedReceiver.Return P)

/-- The actual real receiver-case protocol with the target's authenticated positions installed. -/
abbrev protocol (s : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) :=
  Quantum.GlobalPort.bindTarget (D := held s 2) (LG := SetupL P Sid) (B := SetupR P)
    (AuthenticatedReal.protocol s encS keyS)

abbrev relay (P : Params) (s : Sid) := Quantum.GlobalPort.routeAccess (AuthenticatedReceiver.relay P s)

/-- The full native execution machine, including the shared setup below the relay and sender. -/
abbrev machine (s : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (k : ℕ) :=
  qgExecMachine (nativeSetup P Sid) (protocol s encS keyS) (relay P s) k {1}

variable (s : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (k : ℕ)

abbrev State := (machine s encS keyS k).State

/-- Put the sender memory and the live setup into the actual machine's state. -/
abbrev state (m : Memory P) (g : Setup P Sid) : State s encS keyS k := (((), m), g)

/-- All branches share their sender memory apart from the private salt. No sender response has
been recorded and the payload branch has never been reached. -/
def allowed (f : P.Salt → State s encS keyS k) (g : Setup P Sid) : Prop :=
  ∃ m : Memory P, m.sender = none ∧ m.sentPayload = false ∧
    ∀ η, f η = state s encS keyS k (withSalt m η) g

/-- The setup state includes all accepted writes to date. -/
abbrev bank (st : State s encS keyS k) : Setup P Sid := st.2

theorem bank_agrees {f : P.Salt → State s encS keyS k} {g : Setup P Sid}
    (h : allowed s encS keyS k f g) (η : P.Salt) : bank s encS keyS k (f η) = g := by
  obtain ⟨m, _, _, hf⟩ := h
  rw [hf η]

/-- Stop at the activation that first consumes the sender's salt. In the native schedule this
is a sender delivery with pending keys, or a receiver injection supplying the keys. -/
def stop (q : LocalQuery P) (st : State s encS keyS k) : Bool :=
  match q with
  | .inr (.inr a) => scheduleStop a st.1.2
  | _ => false

-- Definitional reduction traverses the two native compositions and the corruption router.
set_option maxHeartbeats 1000000 in
private theorem handle_party (i : Fin 2) (x : BatchInput P) (m : Memory P) (g : Setup P Sid) :
    (((machine s encS keyS k).handle (.inl (.inl (i, x)))).run (state s encS keyS k m g)) =
      pure ((partyResult i x m).1, state s encS keyS k (partyResult i x m).2 g) := by
  fin_cases i <;> cases x <;> cases hm : m.pairs <;> rfl

private theorem handle_routedParty (i : Fin 2) (x : BatchInput P) (m : Memory P) (g : Setup P Sid) :
    (((machine s encS keyS k).handle (.inl (.inr (.inl (i, x))))).run (state s encS keyS k m g)) =
      pure (.inl none, state s encS keyS k m g) := by
  fin_cases i <;> cases x <;> rfl

-- Keep the native export type explicit while reducing the two compositions.
set_option maxHeartbeats 1000000 in
private theorem handle_quiet (q : Schedule P) (m : Memory P) (g : Setup P Sid)
    (h : scheduleStop q m = false) (hs : m.sender = none) (hp : m.sentPayload = false) :
    (((machine s encS keyS k).handle (.inl (.inr (.inr q)))).run (state s encS keyS k m g)) =
      pure (.inr (quiet q m).1, state s encS keyS k (quiet q m).2 g) := by
  have hq := schedule_quiet (Classical.choice ‹Nonempty P.Table›) q m h hs hp
  let hm : (protocol s encS keyS k {1}).State := by change Memory P; exact m
  let hm' : (protocol s encS keyS k {1}).State := by change Memory P; exact (quiet q m).2
  have hu : (((protocol s encS keyS k {1}).handle (.inr q)).run hm) = pure ((quiet q m).1, hm') := by
    change ProbOracleComp.simulate _ (ProbOracleComp.simulate _ (ProbOracleComp.simulate
      (ReceiverReal.interpret s) (ReceiverReal.schedule (Classical.choice ‹Nonempty P.Table›) q m))) = _
    erw [hq, ProbOracleComp.simulate_pure]
    rfl
  have huInr : ((Sum.inr (α := Option (OTOutput P.Output)) <$>
      (protocol s encS keyS k {1}).handle (.inr q))).run hm = pure (.inr (quiet q m).1, hm') := by
    change (do
      let (r, m') ← ((protocol s encS keyS k {1}).handle (.inr q)).run hm
      pure (Sum.inr r, m')) = _
    rw [hu, pure_bind]
  let lend := Sum.elim (Sum.elim (ReceiverReal.PL P k) (AuthenticatedReceiver.Lend P k))
    (Cslib.Crypto.Protocols.UC.GlobalPort.Stamped (Position Sid 2) (SetupL P Sid k))
  let stamped := Cslib.Crypto.Protocols.UC.GlobalPort.Stamped (Position Sid 2) (SetupR P)
  let ports := QPorts (Empty ⊕ Empty) lend (LocalReply P ⊕ₒ stamped)
  let req : ProbOracleComp ports (AuthenticatedReceiver.Return P) := ProbOracleComp.query (spec := ports)
    (.inr ⟨.inl (.inr (.inr q)), Function.Embedding.inr⟩)
  have hrelay : ((((relay P s k {1}).gLiftAdversary (LP := ReceiverReal.PL P k)
      (Out := OTOutput P.Output)).handle (.inl (.inr (.inr q)))).run ()) =
      (fun v => (v, ())) <$> req := by
    simp only [relay, AuthenticatedReceiver.relay, AuthenticatedAbsorb.dummy,
      Quantum.GlobalPort.routeAccess, Quantum.GlobalPort.bindAdv,
      Quantum.GlobalPort.bindRight, Quantum.GlobalPort.simulatePorts, QMachine.gLiftAdversary, StateT.run, StateT.lift]
    erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ← bind_pure_comp]
    rfl
  unfold machine qgExecMachine
  erw [QMachine.comp_handle_run_below, QMachine.comp_handle_run_below, hrelay]
  erw [Machine.runFrom_map _ (fun v : AuthenticatedReceiver.Return P => (v, ())) req]
  unfold req
  erw [Machine.runFrom_query, QMachine.below_handle_inr,
    QMachine.shareRight_handle_inl, QMachine.routeCorrupt_handle_inr_inr, huInr]
  rfl

theorem prefixSteps : PrefixSteps (machine s encS keyS k) (allowed s encS keyS k) (stop s encS keyS k) := by
  rintro f g ⟨m, hs, hp, hf⟩ (⟨i, x⟩ | ⟨i, x⟩ | q)
  · have hkeep := partyResult_preserve i x m
    refine Or.inr ⟨(partyResult i x m).1, fun η => state s encS keyS k (withSalt (partyResult i x m).2 η) g,
      ⟨_, hkeep.1.trans hs, hkeep.2.trans hp, fun _ => rfl⟩, fun η => ⟨rfl, ?_⟩⟩
    rw [hf η, handle_party, partyResult_withSalt]
    rfl
  · refine Or.inr ⟨.inl none, f, ⟨m, hs, hp, hf⟩, fun η => ⟨rfl, ?_⟩⟩
    rw [hf η, handle_routedParty]
  · cases hq : scheduleStop q m with
    | true =>
      exact Or.inl fun η => (congrArg (stop s encS keyS k (.inr (.inr q))) (hf η)).trans
        ((scheduleStop_withSalt q m η).trans hq)
    | false =>
      have hkeep := quiet_preserve q m
      refine Or.inr ⟨.inr (quiet q m).1, fun η => state s encS keyS k (withSalt (quiet q m).2 η) g,
        ⟨_, hkeep.1.trans hs, hkeep.2.trans hp, fun _ => rfl⟩, fun η => ?_⟩
      rw [hf η]
      have hη := (scheduleStop_withSalt q m η).trans hq
      refine ⟨hη, ?_⟩
      rw [handle_quiet s encS keyS k q _ g hη hs hp, quiet_withSalt]
      rfl

/-- A write advances the live setup while every member retains its sender tape and mailbox. -/
theorem writeSteps : WriteSteps (machine s encS keyS k) (allowed s encS keyS k) := by
  rintro f g ⟨m, hs, hp, hf⟩ c w
  refine ⟨fun η => state s encS keyS k (withSalt m η) (g.program c w).2,
    ⟨m, hs, hp, fun _ => rfl⟩, fun η => ?_⟩
  rw [hf η]
  let u : (relay P s k {1}).State × (protocol s encS keyS k {1}).State := by
    change Unit × Memory P
    exact ((), withSalt m η)
  exact AuthenticatedSetupSteps.handle_program (protocol s encS keyS) (relay P s) k {1} c w u g

/-- Direct evaluation is exactly the current bank's XOR gate. -/
theorem gate : Gate (machine s encS keyS k) (bank s encS keyS k) := by
  rintro c ⟨u, g⟩
  exact AuthenticatedSetupSteps.handle_eval (protocol s encS keyS) (relay P s) k {1} c u g

/-- Draw the bank and a base sender tape. The separate salt draw replaces the tape's original
salt, whose value is discarded. -/
def coins : ProbComp (SendCoins P × Setup P Sid) := do
  let g ← (nativeSetup P Sid k).init
  let c ← sendCoinsS P encS
  pure (c, g)

abbrev table (x : SendCoins P × Setup P Sid) : Setup P Sid := x.2

/-- The initialized real machine after selecting the salt of the base tape. -/
abbrev states (x : SendCoins P × Setup P Sid) (η : P.Salt) : State s encS keyS k :=
  state s encS keyS k (withSalt {coins := x.1} η) (table x)

theorem start (x : SendCoins P × Setup P Sid) :
    allowed s encS keyS k (states s encS keyS k x) (table x) :=
  ⟨{coins := x.1}, rfl, rfl, fun _ => rfl⟩

/-- The native initial state factors into a common draw and an independent uniform salt. -/
theorem init_eval : (machine s encS keyS k).init.eval = (coins (Sid := Sid) encS k).eval.bind fun x =>
    (Cslib.Probability.PMF.uniformOfFintype P.Salt).map (states s encS keyS k x) := by
  erw [qgExecMachine_init]
  change (do
    let g ← (nativeSetup P Sid k).init
    let m ← (fun c : SendCoins P => ({coins := c} : Memory P)) <$> sendCoinsS P encS
    let u ← pure ()
    pure (state s encS keyS k m g)).eval = _
  simp only [coins, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    PMF.bind_bind, PMF.bind_map]
  refine congrArg _ (funext fun base => ?_)
  let g : Setup P Sid := ⟨base, ProgrammableRO.empty⟩
  simp only [Function.comp_apply, PMF.bind_bind, PMF.pure_bind]
  exact Receiver.Bind.sendCoinsS_resalt encS (fun c => PMF.pure (state s encS keyS k {coins := c} g))

end QromOT.BatchOT.Global.AuthenticatedRealPrefix
