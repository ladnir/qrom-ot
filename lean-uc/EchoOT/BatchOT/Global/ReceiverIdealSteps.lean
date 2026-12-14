import EchoOT.BatchOT.Global.ReceiverIdealHost

/-! # Exact classical activations of the global receiver simulator -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverIdealSteps

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Programmable GlobalLayout
open ReceiverIdeal ReceiverIdealHost

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]
variable {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

local notation "size" => addressBits P Sid + answerBits P

/-- The fixed base bank with exactly the controller's pending write. -/
def setupOf (T : Sid → FixedTables.Tables P) (sid : Sid) (s : ReceiverCore.Memory P) :
    State P Sid :=
  { tables := Function.update T sid (currentTables (T sid) ⟨s,none⟩)
    registered := Function.update (fun _ => none) sid (s.programmed.map fun _ => .receiver)
    spent := Function.update (fun _ => false) sid s.programmed.isSome }

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] [Session Sid] in
theorem setupOf_congr (T : Sid → FixedTables.Tables P) (sid : Sid)
    {s s' : ReceiverCore.Memory P} (hp : s.programmed = s'.programmed) (hh : s.h = s'.h) :
    setupOf T sid s = setupOf T sid s' := by
  simp [setupOf,currentTables,hp,hh]

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] [Session Sid] in
theorem setupOf_initial (T : Sid → FixedTables.Tables P) (sid : Sid)
    (s : ReceiverCore.Memory P) (hs : s.programmed = none) :
    setupOf T sid s = { tables := T } := by
  simp [setupOf,currentTables,hs,Function.update_eq_self]

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] [Session Sid] in
theorem setupOf_install (T : Sid → FixedTables.Tables P) (sid : Sid)
    (s : ReceiverCore.Memory P) (f4 : P.Flight4) (hs : s.programmed = none) :
    installFresh (setupOf T sid s) sid (.receiver f4.1 s.h) =
      (true,setupOf T sid (ReceiverWriteSource.afterF4 s f4)) := by
  rw [setupOf_initial T sid s hs]
  have hr : (register ({ tables := T } : State P Sid) sid .receiver).2.registered sid = some .receiver := by
    simp [register]
  have hst : (register ({ tables := T } : State P Sid) sid .receiver).2.spent sid = false := by
    simp [register]
  rw [installFresh_success _ _ _ rfl rfl]
  erw [program_at _ _ (.receiver f4.1 s.h) hr hst]
  simp [setupOf,currentTables,register,Programmable.Batch.apply]

private def liftResult (T : Sid → FixedTables.Tables P) (sid : Sid) (ρ : OuterDevice W Ref)
    (v : Option (FS.Message P) × ReceiverCore.Memory P × BatchState P) :
    ((Option (FS.Message P) × ReceiverCore.Memory P) × BatchState P × State P Sid) × Device P Sid W Ref :=
  let (r,s,ot) := v
  (((r,s),ot,setupOf T sid s),zeroExtend ρ size)

set_option maxHeartbeats 1300000 in
omit [Nonempty P.Seed] in
private theorem local_keys_wait1 (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P)
    (s : ReceiverCore.Memory P) (ot : BatchState P) (k : P.Flight1) (hp : s.phase = .wait1) :
    process encS T s ot (.keys k) =
      (ProbComp.uniform (P.Check → ZMod 2)).eval.bind fun o =>
        (localReads T (readReceiverF4 encS s.r s.η s.ξ k (T.challenge (T.first k,s.h)) o) ot).map
          (fun (f,b) => (some (.response f),ReceiverWriteSource.afterF4
            {s with phase := .wait3 k, out := some (.f2 s.h), rOut := some (.f3 (T.challenge (T.first k,s.h)))} f,b)) := by
  let r := T.challenge (T.first k,s.h)
  let t := {s with phase := .wait3 k, out := some (.f2 s.h), rOut := some (.f1 k)}
  have h₁ : send encS T s ot (.f1 k) = PMF.pure (some (.f2 s.h),t,ot) := by
    unfold send
    rw [ReceiverWriteSource.send_wait1 encS {s with rOut := some (.f1 k)} k hp]
    rw [ProbOracleComp.runWith_pure,PMF.pure_map]
  unfold process
  change (send encS T s ot (.f1 k)).bind _ = _
  rw [h₁,PMF.pure_bind]
  change (send encS T t ot (.f3 r)).map _ = _
  unfold send
  erw [ReceiverWriteSource.send_wait3 encS {t with rOut := some (.f3 r)} k r rfl]
  simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,PMF.bind_map,PMF.map_bind,
    ProbOracleComp.runWith_pure,localReads]
  apply congrArg (PMF.bind _)
  funext o
  simp only [Function.comp_apply,PMF.map_bind,PMF.pure_map]
  rfl

/-- The live setup reads and write at the first keys message give the same
fourth flight, stored correction cursor, and OT state as the table controller. -/
theorem keys (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (T : Sid → FixedTables.Tables P)
    (encS : ProbComp P.EncCoins) (s : ReceiverCore.Memory P) (ot : BatchState P)
    (k : P.Flight1) (ρ : OuterDevice W Ref) (hp : s.phase = .wait1) (hs : s.programmed = none) :
    evalRuntime sid κ e (ReceiverRuntime.process sid encS s (.keys k)) ot (setupOf T sid s)
        (zeroExtend ρ size) =
      (process encS (T sid) s ot (.keys k)).map (liftResult T sid ρ) := by
  rw [ReceiverRuntime.process_keys sid encS s k hp,local_keys_wait1 encS (T sid) s ot k hp]
  let g := setupOf T sid s
  let T' := T sid
  have hmain : (g.tables sid).main = T'.main := by simp [g,setupOf,currentTables,T']
  have hfirst : (g.tables sid).first = T'.first := by simp [g,setupOf,currentTables,T']
  have hchallenge : (g.tables sid).challenge = T'.challenge := by simp [g,setupOf,currentTables,T']
  change evalRuntime sid κ e _ ot g _ = _
  erw [evalRuntime_bind,evalRuntime_first sid κ e k ot g ρ,PMF.pure_bind,hfirst]
  dsimp only
  erw [evalRuntime_bind,evalRuntime_challenge sid κ e (T'.first k,s.h) ot g ρ,PMF.pure_bind,hchallenge]
  dsimp only
  rw [evalRuntime_bind,evalRuntime_sample,PMF.bind_map,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext o
  dsimp only
  let r := T'.challenge (T'.first k,s.h)
  change evalRuntime sid κ e (runReads sid (readReceiverF4 encS s.r s.η s.ξ k r o) >>= _) ot g _ = _
  rw [evalRuntime_bind]
  have h := runReads_agree sid κ e T' dfltTable (packetReads k ∪ tagReads r)
    (fun A => packetReads₂ k A ∪ receiverTagCells s.r s.η r A)
    (fun A => ((Receiver.Glue.rowsPart P encS).pkt A s.r s.η s.ξ k r, Receiver.HiddenSpike.tagsO s.r s.η A o r))
    ot g ρ hmain
  erw [h,PMF.bind_map,PMF.map_comp]
  apply congrArg (fun f => (localReads T' (readReceiverF4 encS s.r s.η s.ξ k r o) ot).bind f)
  funext x
  rcases x with ⟨f,b⟩
  dsimp only [Function.comp_apply,liftResult]
  rw [evalRuntime_bind,evalRuntime_install]
  have hinst := setupOf_install T sid s f hs
  change installFresh g sid (.receiver f.1 s.h) = _ at hinst
  rw [hinst,PMF.pure_bind]
  dsimp only
  rw [evalRuntime_pure]
  congr 2


/-- The shared correction continuation, written over the functionality
commands and F6 read program it actually calls. -/
def correctionSource {ι : Type} {I : ι → Type}
    (ideal : (q : Receiver.Sim.FQ P) → ProbOracleComp I (Receiver.Sim.FRep P))
    (read : P.Output → ProbOracleComp I P.Flight6)
    (s : ReceiverCore.Memory P) (u : P.Flight5) :
    ProbOracleComp I (Option (FS.Message P) × ReceiverCore.Memory P) := do
  let f ← ideal (.inr .query)
  let m := {s with rOut := some (.f5 u)}
  if Receiver.Sim.ready f then
    let _ ← ideal (.inl (1,.choose (Receiver.Sim.chosen s.r u)))
    let _ ← ideal (.inr .deliver)
    let r ← ideal (.inl (1,.query))
    match r with
    | .inl (some (.delivered v)) =>
      let f6 ← read v
      pure (some (.payload f6),{m with phase := .done u, out := some (.f6 f6)})
    | _ => pure (none,m)
  else pure (none,m)

omit [Nonempty P.Seed] in
private theorem local_correctionSource (encS : ProbComp P.EncCoins)
    (s : ReceiverCore.Memory P) (u : P.Flight5) (hp : s.phase = .wait5) :
    (ReceiverCore.send (V := Empty) encS {s with rOut := some (.f5 u)} (.f5 u) >>= fun (r,m) =>
      pure (r.bind FS.ReceiverExchange.decode,m)) =
      correctionSource (ReceiverCore.ideal (V := Empty))
        (fun v => ProbOracleComp.simulate ReceiverCore.oracle (readReceiverF6 s.r s.ζ u s.oM v)) s u := by
  simp only [ReceiverCore.send,hp,correctionSource,bind_assoc]
  apply bind_congr
  intro st
  split
  · simp only [bind_assoc]
    apply bind_congr
    intro _
    apply bind_congr
    intro _
    apply bind_congr
    intro r
    cases r with
    | inr r => simp only [pure_bind]; rfl
    | inl r =>
      cases r with
      | none => simp only [pure_bind]; rfl
      | some o =>
        cases o with
        | aborted => simp only [pure_bind]; rfl
        | delivered v =>
          rw [bind_assoc]
          apply bind_congr
          intro _
          simp only [pure_bind]
          rfl
  · simp only [pure_bind]
    rfl

omit [DecidableEq Sid] in
private theorem runtime_correctionSource (sid : Sid) (encS : ProbComp P.EncCoins)
    (s : ReceiverCore.Memory P) (u : P.Flight5) (hp : s.phase = .wait5) :
    ReceiverRuntime.process sid encS s (.correction u) =
      correctionSource (ReceiverRuntime.callIdeal (Sid := Sid))
        (fun v => runReads sid (readReceiverF6 s.r s.ζ u s.oM v)) s u := by
  rw [runtime_correction]
  have h := local_correctionSource encS s u hp
  have hh := congrArg (ProbOracleComp.simulate (ReceiverRuntime.coreInterpret sid)) h
  simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_pure] at hh
  rw [hh]
  unfold correctionSource
  simp only [ProbOracleComp.simulate_bind]
  apply bind_congr
  intro st
  split
  · simp only [ProbOracleComp.simulate_bind]
    apply bind_congr
    intro _
    apply bind_congr
    intro _
    apply bind_congr
    intro r
    cases r with
    | inr r => rw [ProbOracleComp.simulate_pure]
    | inl r =>
      cases r with
      | none => rw [ProbOracleComp.simulate_pure]
      | some o =>
        cases o with
        | aborted => rw [ProbOracleComp.simulate_pure]
        | delivered v =>
          erw [ProbOracleComp.simulate_bind]
          apply bind_congr
          intro _
          rw [ProbOracleComp.simulate_pure]
  · rw [ProbOracleComp.simulate_pure]


omit [Nonempty P.Seed] in
private theorem local_correction (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P)
    (s : ReceiverCore.Memory P) (ot : BatchState P) (u : P.Flight5) (hp : s.phase = .wait5) :
    process encS T s ot (.correction u) =
      (ProbOracleComp.runWith (algebraic T)
        (correctionSource ReceiverCore.ideal
          (fun v => ProbOracleComp.simulate ReceiverCore.oracle (readReceiverF6 s.r s.ζ u s.oM v)) s u) ot).map
        (fun ((r,m),b) => (r,m,b)) := by
  rw [← local_correctionSource encS s u hp]
  unfold process send
  change ((ProbOracleComp.runWith (algebraic T)
    (ReceiverCore.send encS {s with rOut := some (.f5 u)} (.f5 u)) ot).map _).bind _ = _
  simp only [ProbOracleComp.runWith_bind, PMF.bind_map, PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext x
  rcases x with ⟨⟨r,m⟩,b⟩
  rw [ProbOracleComp.runWith_pure,PMF.pure_map]
  rfl

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] in
private theorem local_run_ideal {α : Type} (T : FixedTables.Tables P)
    (q : Receiver.Sim.FQ P) (next : Receiver.Sim.FRep P → ProbOracleComp (ReceiverCore.Ports P Empty) α)
    (ot : BatchState P) :
    ProbOracleComp.runWith (algebraic T) (ReceiverCore.ideal q >>= next) ot =
      ProbOracleComp.runWith (algebraic T) (next (idealStep q ot).1) (idealStep q ot).2 := by
  rw [ProbOracleComp.runWith_bind]
  unfold ReceiverCore.ideal
  erw [ProbOracleComp.runWith_query,PMF.pure_bind]

/-- All OT calls and the output reads for a correction match the local
table controller, including an unready or aborted functionality. -/
theorem correction (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (T : Sid → FixedTables.Tables P)
    (encS : ProbComp P.EncCoins) (s : ReceiverCore.Memory P) (ot : BatchState P)
    (u : P.Flight5) (ρ : OuterDevice W Ref) (hp : s.phase = .wait5) :
    evalRuntime sid κ e (ReceiverRuntime.process sid encS s (.correction u)) ot (setupOf T sid s)
        (zeroExtend ρ size) =
      (process encS (T sid) s ot (.correction u)).map (liftResult T sid ρ) := by
  rw [runtime_correctionSource sid encS s u hp,local_correction encS (T sid) s ot u hp,PMF.map_comp]
  let g := setupOf T sid s
  let T' := T sid
  have hm : (g.tables sid).main = T'.main := by simp [g,setupOf,currentTables,T']
  change evalRuntime sid κ e _ ot g _ = _
  unfold correctionSource
  rw [evalRuntime_bind,evalRuntime_ideal,PMF.pure_bind,local_run_ideal]
  dsimp only
  split
  · rw [evalRuntime_bind,evalRuntime_ideal,PMF.pure_bind,local_run_ideal]
    dsimp only
    rw [evalRuntime_bind,evalRuntime_ideal,PMF.pure_bind,local_run_ideal]
    dsimp only
    rw [evalRuntime_bind,evalRuntime_ideal,PMF.pure_bind,local_run_ideal]
    dsimp only
    generalize idealStep (.inl (1, .query))
      (idealStep (.inr .deliver)
        (idealStep (.inl (1, .choose (Receiver.Sim.chosen s.r u))) (idealStep (.inr .query) ot).2).2).2 = r
    rcases r with ⟨r,b⟩
    cases r with
    | inr r => rw [evalRuntime_pure,ProbOracleComp.runWith_pure,PMF.pure_map]; rfl
    | inl r =>
      cases r with
      | none => rw [evalRuntime_pure,ProbOracleComp.runWith_pure,PMF.pure_map]; rfl
      | some o =>
        cases o with
        | aborted => rw [evalRuntime_pure,ProbOracleComp.runWith_pure,PMF.pure_map]; rfl
        | delivered v =>
          rw [evalRuntime_bind,ProbOracleComp.runWith_bind,PMF.map_bind]
          have h := runReads_agree sid κ e T' dfltTable (receiverOutCells s.r s.ζ u)
            (fun _ => ∅) (fun A => (s.ζ, Receiver.Sim.simF6 s.r s.ζ A u s.oM v)) b g ρ hm
          erw [h,PMF.bind_map]
          change PMF.bind (localReads T' (readReceiverF6 s.r s.ζ u s.oM v) b) _ =
            PMF.bind (localReads T' (readReceiverF6 s.r s.ζ u s.oM v) b) _
          apply congrArg (PMF.bind _)
          funext x
          rcases x with ⟨f,b'⟩
          dsimp only [Function.comp_apply,liftResult]
          rw [evalRuntime_pure, ProbOracleComp.runWith_pure,PMF.pure_map]
          rfl
  · rw [evalRuntime_pure,ProbOracleComp.runWith_pure,PMF.pure_map]
    rfl


omit [Nonempty P.Seed] in
private theorem core_idle (encS : ProbComp P.EncCoins) (s : ReceiverCore.Memory P) (m : FS.Message P)
    (hk : ∀ k, m = .keys k → s.phase ≠ .wait1) (hc : ∀ u, m = .correction u → s.phase ≠ .wait5) :
    ReceiverCore.send (V := Empty) encS {s with rOut := some (FS.ReceiverExchange.encode m)}
      (FS.ReceiverExchange.encode m) =
        pure (none,{s with rOut := some (FS.ReceiverExchange.encode m)}) := by
  cases h : s.phase <;> cases m <;>
    simp [h,FS.ReceiverExchange.encode,ReceiverCore.send] at hk hc ⊢

omit [DecidableEq Sid] in
private theorem runtime_idle (sid : Sid) (encS : ProbComp P.EncCoins) (s : ReceiverCore.Memory P)
    (m : FS.Message P) (hk : ∀ k, m = .keys k → s.phase ≠ .wait1)
    (hc : ∀ u, m = .correction u → s.phase ≠ .wait5) :
    ReceiverRuntime.process sid encS s m =
      pure (none,{s with rOut := some (FS.ReceiverExchange.encode m)}) := by
  unfold ReceiverRuntime.process
  change ProbOracleComp.simulate (ReceiverRuntime.coreInterpret sid)
    (ReceiverCore.send encS {s with rOut := some (FS.ReceiverExchange.encode m)}
      (FS.ReceiverExchange.encode m)) >>= _ = _
  rw [core_idle encS s m hk hc,ProbOracleComp.simulate_pure,pure_bind]
  cases m <;> rfl

omit [Nonempty P.Seed] in
private theorem local_idle (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P)
    (s : ReceiverCore.Memory P) (ot : BatchState P) (m : FS.Message P)
    (hk : ∀ k, m = .keys k → s.phase ≠ .wait1) (hc : ∀ u, m = .correction u → s.phase ≠ .wait5) :
    process encS T s ot m =
      PMF.pure (none,{s with rOut := some (FS.ReceiverExchange.encode m)},ot) := by
  unfold process send
  rw [core_idle encS s m hk hc,ProbOracleComp.runWith_pure,PMF.pure_map,PMF.pure_bind]
  cases m <;> rfl

/-- The table controller and stock runtime process all incoming FS messages
identically, including wrong-phase keys, unsolicited payloads and duplicates. -/
theorem process_match (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (T : Sid → FixedTables.Tables P)
    (encS : ProbComp P.EncCoins) (s : ReceiverCore.Memory P) (ot : BatchState P)
    (m : FS.Message P) (ρ : OuterDevice W Ref) (hs : s.phase = .wait1 → s.programmed = none) :
    evalRuntime sid κ e (ReceiverRuntime.process sid encS s m) ot (setupOf T sid s)
        (zeroExtend ρ size) =
      (process encS (T sid) s ot m).map (liftResult T sid ρ) := by
  have idle (hk : ∀ k, m = .keys k → s.phase ≠ .wait1)
      (hc : ∀ u, m = .correction u → s.phase ≠ .wait5) :
      evalRuntime sid κ e (ReceiverRuntime.process sid encS s m) ot (setupOf T sid s)
          (zeroExtend ρ size) =
        (process encS (T sid) s ot m).map (liftResult T sid ρ) := by
    rw [runtime_idle sid encS s m hk hc,local_idle encS (T sid) s ot m hk hc,evalRuntime_pure,PMF.pure_map]
    rfl
  cases m with
  | keys k =>
    by_cases hp : s.phase = .wait1
    · exact keys sid κ e T encS s ot k ρ hp (hs hp)
    · exact idle (fun _ _ => hp) (by intro _ h; cases h)
  | correction u =>
    by_cases hp : s.phase = .wait5
    · exact correction sid κ e T encS s ot u ρ hp
    · exact idle (by intro _ h; cases h) (fun _ _ => hp)
  | response | payload => exact idle (by intro _ h; cases h) (by intro _ h; cases h)

def liftState (T : Sid → FixedTables.Tables P) (sid : Sid) (s : Data P) (ρ : OuterDevice W Ref) :
    ReceiverRuntimeStock.StockState P Sid × Device P Sid W Ref :=
  ((s,setupOf T sid s.1.core),zeroExtend ρ size)

variable [Nonempty P.Salt] [Nonempty P.OutSalt]

/-- The unrestricted classical schedule through the actual global qgExec
machine agrees with the table controller at every reachable phase. -/
theorem schedule_match (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (T : Sid → FixedTables.Tables P)
    (encS : ProbComp P.EncCoins) (s : Data P) (q : ReceiverRuntime.Schedule P) (ρ : OuterDevice W Ref)
    (hs : s.1.core.phase = .wait1 → s.1.core.programmed = none) :
    QMachine.closedCall (ReceiverRuntimeStock.stock sid encS κ) W Ref (.inr ⟨.inl (.inr q),e⟩)
        (liftState T sid s ρ) =
      (classical encS (T sid) q s).map (fun (r,t) => (r,liftState T sid t ρ)) := by
  rcases s with ⟨m,ot⟩
  change QMachine.closedCall (ReceiverRuntimeStock.stock sid encS κ) W Ref (.inr ⟨.inl (.inr q),e⟩)
    (((m,ot),setupOf T sid m.core),zeroExtend ρ size) = _
  erw [stock_closed sid encS κ q e m ot (setupOf T sid m.core) (zeroExtend ρ size)]
  cases q with
  | deliver i =>
    by_cases hi : i = 0
    · cases hm : m.inbox with
      | none =>
        simp only [ReceiverRuntime.step,classical,hi,ite_true,hm,evalRuntime_pure,PMF.pure_map]
        rfl
      | some x =>
        simp only [ReceiverRuntime.step,classical,hi,ite_true,hm,evalRuntime_map]
        rw [process_match sid κ e T encS m.core ot x ρ hs]
        simp only [PMF.map_comp]
        apply congrArg (fun f => (process encS (T sid) m.core ot x).map f)
        funext y
        rcases y with ⟨r,core,b⟩
        rfl
    · simp only [ReceiverRuntime.step,classical,hi,ite_false,evalRuntime_pure,PMF.pure_map]
      rfl
  | inject i x =>
    by_cases hi : i = 1
    · simp only [ReceiverRuntime.step,classical,hi,ite_true,evalRuntime_map]
      rw [process_match sid κ e T encS m.core ot x ρ hs]
      simp only [PMF.map_comp]
      apply congrArg (fun f => (process encS (T sid) m.core ot x).map f)
      funext y
      rcases y with ⟨r,core,b⟩
      rfl
    · simp only [ReceiverRuntime.step,classical,hi,ite_false,evalRuntime_pure,PMF.pure_map]
      rfl
  | read i =>
    simp only [ReceiverRuntime.step,classical,evalRuntime_pure,PMF.pure_map]
    rfl


/-- Exactly the condition required for a fresh write on a new key frame. -/
def valid (s : Data P) : Prop := s.1.core.phase = .wait1 → s.1.core.programmed = none

omit [Nonempty P.Seed] [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem process_progress (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P)
    (s : ReceiverCore.Memory P) (ot : BatchState P) (m : FS.Message P)
    (y : Option (FS.Message P) × ReceiverCore.Memory P × BatchState P)
    (hy : y ∈ (process encS T s ot m).support) :
    y.2.1.phase = .wait1 → s.phase = .wait1 ∧ y.2.1.programmed = s.programmed ∧
        (∀ k, m ≠ .keys k) := by
  have idle (hk : ∀ k, m = .keys k → s.phase ≠ .wait1)
      (hc : ∀ u, m = .correction u → s.phase ≠ .wait5) :
      y.2.1.phase = .wait1 → s.phase = .wait1 ∧ y.2.1.programmed = s.programmed ∧
        (∀ k, m ≠ .keys k) := by
    rw [local_idle encS T s ot m hk hc,PMF.support_pure,Set.mem_singleton_iff] at hy
    cases hy
    exact fun h => ⟨h,rfl,fun k he => hk k he h⟩
  cases m with
  | keys k =>
    by_cases hp : s.phase = .wait1
    · rw [local_keys_wait1 encS T s ot k hp,PMF.mem_support_bind_iff] at hy
      obtain ⟨o,_,hy⟩ := hy
      erw [PMF.support_map] at hy
      obtain ⟨a,_,rfl⟩ := hy
      intro h
      cases h
    · exact idle (fun _ _ => hp) (by intro _ h; cases h)
  | correction u =>
    by_cases hp : s.phase = .wait5
    · rw [local_correction encS T s ot u hp] at hy
      erw [PMF.support_map] at hy
      obtain ⟨a,ha,rfl⟩ := hy
      unfold correctionSource at ha
      rw [local_run_ideal] at ha
      split at ha
      · rw [local_run_ideal,local_run_ideal,local_run_ideal] at ha
        split at ha
        · rw [ProbOracleComp.runWith_bind,PMF.mem_support_bind_iff] at ha
          obtain ⟨_,_,ha⟩ := ha
          rw [ProbOracleComp.runWith_pure,PMF.support_pure,Set.mem_singleton_iff] at ha
          cases ha
          intro h
          cases h
        · rw [ProbOracleComp.runWith_pure,PMF.support_pure,Set.mem_singleton_iff] at ha
          cases ha
          intro h; simp [hp] at h
      · rw [ProbOracleComp.runWith_pure,PMF.support_pure,Set.mem_singleton_iff] at ha
        cases ha
        intro h; simp [hp] at h
    · exact idle (by intro _ h; cases h) (fun _ _ => hp)
  | response | payload => exact idle (by intro _ h; cases h) (by intro _ h; cases h)

omit [Nonempty P.Seed] [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem process_valid (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P)
    (s : ReceiverCore.Memory P) (ot : BatchState P) (m : FS.Message P)
    (hs : s.phase = .wait1 → s.programmed = none)
    (y : Option (FS.Message P) × ReceiverCore.Memory P × BatchState P)
    (hy : y ∈ (process encS T s ot m).support) :
    y.2.1.phase = .wait1 → y.2.1.programmed = none := by
  intro h
  obtain ⟨hp,he,_⟩ := process_progress encS T s ot m y hy h
  exact he.trans (hs hp)

omit [Nonempty P.Seed] [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem schedule_progress (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P)
    (s : Data P) (q : ReceiverRuntime.Schedule P)
    (y : Option (FS.Message P) × Data P) (hy : y ∈ (classical encS T q s).support) :
    y.2.1.core.phase = .wait1 → s.1.core.phase = .wait1 ∧
      y.2.1.core.programmed = s.1.core.programmed ∧ ReceiverRuntime.triggerKeys q s.1 = none := by
  rcases s with ⟨m,ot⟩
  have noKeys (x : FS.Message P) (hx : ∀ k, x ≠ .keys k) :
      ReceiverRuntime.triggerKeys (.inject 1 x) m = none := by
    cases x with
    | keys k => exact (hx k rfl).elim
    | _ => rfl
  cases q with
  | deliver i =>
    by_cases hi : i = 0
    · cases hm : m.inbox with
      | none =>
        simp only [classical,hi,ite_true,hm,PMF.support_pure,Set.mem_singleton_iff] at hy
        cases hy
        exact fun h => ⟨h,rfl,by simp [ReceiverRuntime.triggerKeys,hi,hm]⟩
      | some x =>
        simp only [classical,hi,ite_true,hm] at hy
        erw [PMF.support_map] at hy
        obtain ⟨a,ha,rfl⟩ := hy
        intro h
        obtain ⟨hp,he,hn⟩ := process_progress encS T m.core ot x a ha h
        exact ⟨hp,he,by simpa [ReceiverRuntime.triggerKeys,hi,hm] using noKeys x hn⟩
    · simp only [classical,hi,ite_false,PMF.support_pure,Set.mem_singleton_iff] at hy
      cases hy
      exact fun h => ⟨h,rfl,by simp [ReceiverRuntime.triggerKeys,hi]⟩
  | inject i x =>
    by_cases hi : i = 1
    · simp only [classical,hi,ite_true] at hy
      erw [PMF.support_map] at hy
      obtain ⟨a,ha,rfl⟩ := hy
      intro h
      obtain ⟨hp,he,hn⟩ := process_progress encS T m.core ot x a ha h
      exact ⟨hp,he,by simpa [ReceiverRuntime.triggerKeys,hi] using noKeys x hn⟩
    · simp only [classical,hi,ite_false,PMF.support_pure,Set.mem_singleton_iff] at hy
      cases hy
      exact fun h => ⟨h,rfl,by simp [ReceiverRuntime.triggerKeys,hi]⟩
  | read i =>
    simp only [classical,PMF.support_pure,Set.mem_singleton_iff] at hy
    cases hy
    exact fun h => ⟨h,rfl,rfl⟩

omit [Nonempty P.Seed] [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem schedule_valid (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P)
    (s : Data P) (q : ReceiverRuntime.Schedule P) (hs : valid s)
    (y : Option (FS.Message P) × Data P) (hy : y ∈ (classical encS T q s).support) :
    valid y.2 := by
  intro h
  obtain ⟨hp,he,_⟩ := schedule_progress encS T s q y hy h
  exact he.trans (hs hp)

end EchoOT.BatchOT.Global.ReceiverIdealSteps
