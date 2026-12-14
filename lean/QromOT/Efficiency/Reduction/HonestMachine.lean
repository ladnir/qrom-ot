import QromOT.Efficiency.Reduction.HonestDirect
import QromOT.Security.OracleSimulation.PassiveReductionRun
import QromOT.Security.FiatShamir.Passive.Inline

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOTq.Receiver.Rows
open QromOT.BatchOTq.Compact.PassiveReduction
open AuthenticatedLayout AuthReceiverReplay SessionRouting
open AuthReceiverReplayCaller (LocalL LocalR)
open OracleComp (sumHandler)
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Caller)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)

set_option backward.isDefEq.respectTransparency false
variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid] (H : RowHiding P)

/-- The passive reduction, outer FS transcript cache, and global replay cache. -/
abbrev HonestDirectState (H : RowHiding P) (Sid : Type) [Session Sid] :=
  State H × PassiveReads.Cache P × Cache P Sid

variable [Nonempty P.Table]

private noncomputable def innerDeliver (base : FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (i : Fin 2) : StateT (State H) ProbComp (NetR P) :=
  fun st => do
    let (w,v) := readyValue H base.main base.bind ch st
    let (a, v') ← QromOT.BatchOTq.Passive.netC (.deliver i)
      (v.attach QromOT.BatchOTq.dfltTable (fun _ => 0))
    pure (a, .inr (w,Warm.erase v'))

noncomputable def prepareHonest (base : FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) :
    PassiveReads.Cache P → StateT (State H) ProbComp (PassiveReads.Small P)
  | some v => pure v
  | none =>
    PassiveReads.smallAt (base.first,(),base.challenge) <$>
      PassiveExchange.fetch (innerDeliver H base ch)

noncomputable def scheduleHonest (base : FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (q : ReceiverRuntime.Schedule P)
    (cache : PassiveReads.Small P) :
    StateT (State H) ProbComp (Option (FS.Message P) × PassiveReads.Small P) :=
  match q with
  | .read i => pure (if i = 0 then cache.fromSender else cache.fromReceiver,cache)
  | .inject _ _ => pure (none,cache)
  | .deliver i => (fun (r,c) => (match r with | .inr m => m | .inl _ => none, c)) <$>
      PassiveExchange.deliveryWith (innerDeliver H base ch) i cache

variable [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The raw answer is built only after the real passive prefix is prepared.
The first accepted nonempty foreign write also prepares it, matching its
unmodified replay basis reads. Rejected and empty writes do not prepare it. -/
noncomputable def honestDirectMachine (sid : Sid)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (base : FixedTables.Tables P) (foreign : Sid → FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty
      (Sum.elim (LocalL P κ) (Stamped (Position Sid 2) (SetupL P Sid 0)))
      (LocalR P ⊕ₒ Stamped (Position Sid 2) (SetupR P)) where
  State := HonestDirectState H Sid
  init := (fun c => (.inl c, none, [])) <$> coins encS keyS H
  handle
    | .inl (.inl (i,y)) => fun (st,front,c) =>
      let (w,v) := readyValue H base.main base.bind ch st
      let (a,v') := QromOT.BatchOTq.Passive.inputP i y
        (v.attach QromOT.BatchOTq.dfltTable (fun _ => 0))
      pure (a,.inr (w,Warm.erase v'),front,c)
    | .inl (.inr (.inl _)) => fun st => pure (.inl none,st)
    | .inl (.inr (.inr q)) => fun (st,front,c) => do
      let (v,st') ← ProbOracleComp.sample ((prepareHonest H base ch front).run st)
      let ((a,v'),st'') ← ProbOracleComp.sample ((scheduleHonest H base ch q v).run st')
      pure (.inr a,st'',some v',c)
    | .inr (_, .eval) => fun (st,front,c) => do
      let (v,st') ← ProbOracleComp.sample ((prepareHonest H base ch front).run st)
      let w := (readyValue H base.main base.bind ch st').1
      WriteExecution.evalOn Function.Embedding.inr (xorGate (honestWarmAnswer sid base foreign w v c))
      pure ((),st',some v,c)
    | .inr (origin, .program ws) => fun (st,front,c) =>
      match origin with
      | .component ⟨i,none⟩ =>
        if i = sid then pure (false,st,front,c)
        else match ws with
        | [] => pure (true,st,front,c)
        | a :: as => do
          let (v,st') ← ProbOracleComp.sample ((prepareHonest H base ch front).run st)
          let raw := Programmable.answer (GlobalLayout.layout P Sid) {tables := foreign}
          pure (true,st',some v,deltaBatch raw i (a :: as) ++ c)
      | _ => pure (false,st,front,c)

omit [Session Sid] [DecidableEq Sid] in
/-- One of the four private prefix deliveries, from any cold or warm state,
matches the actual passive reducer with its fixed target deck. -/
theorem innerDeliver_grouped (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) (i : Fin 2) (st : State H) :
    (((grouped encS keyS H (pure ch) κ).handle (.inr (.inr (.deliver i)))).run
      (st, (base.main,base.bind), ch)) =
      (fun (r,s) => (Sum.inr r,s,(base.main,base.bind),ch)) <$>
        ProbOracleComp.sample ((innerDeliver H base ch i).run st) := by
  rw [handle_grouped]
  unfold innerDeliver step
  simp only [StateT.run, ProbOracleComp.sample_map,
    Machine.runFrom_map, Machine.runFrom_sample, bind_pure_comp, Functor.map_map]
  rfl

omit [Session Sid] [DecidableEq Sid] in
/-- A hosted private delivery makes no device requests. The pure controller
simulation therefore applies under any caller wire embedding. -/
theorem hosted_innerDeliver {V : Type} (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) (i : Fin 2) (st : State H) :
    (((grouped encS keyS H (pure ch) κ).host V).runFrom
      (ProbOracleComp.simulate (liftImports (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output)))
        (PassiveExchange.deliverCall i)) (st, (base.main,base.bind), ch)) =
      (fun (r,s) => (r,s,(base.main,base.bind),ch)) <$>
        ProbOracleComp.sample ((innerDeliver H base ch i).run st) := by
  rw [PassiveExchange.deliverCall, ReceiverExchange.wireCall]
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, liftImports,
    ProbOracleComp.simulate_pure]
  rw [Machine.runFrom_bind,
    Machine.runFrom_query, QMachine.host_handle_inr, innerDeliver_grouped]
  simp only [ProbOracleComp.simulate_map, ProbOracleComp.simulate_sample,
    Machine.runFrom_pure, bind_pure_comp, Functor.map_map]

private noncomputable def deliveryMachine {ι : Type} {I : ι → Type}
    (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (init : State H) : Machine I (fun _ : Fin 2 => NetR P) where
  State := State H
  init := pure init
  handle i st := ProbOracleComp.sample ((innerDeliver H base ch i).run st)

omit [Session Sid] [DecidableEq Sid] in
/-- Every adaptive composition of the private deliveries factors through the
small classical passive state. The prefix's early-exit checks are preserved. -/
theorem hosted_delivery_program {V α : Type}
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ)
    (Y : ProbOracleComp (fun _ : Fin 2 => NetR P) α) (st : State H) :
    let K := (grouped encS keyS H (pure ch) κ).host V
    let placeCall := fun i : Fin 2 =>
      ProbOracleComp.simulate (liftImports (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output)))
        (PassiveExchange.deliverCall i)
    let M := deliveryMachine H base ch st
    K.runFrom (ProbOracleComp.simulate placeCall Y) (st, (base.main,base.bind), ch) =
      Prod.map id (fun s => (s,(base.main,base.bind),ch)) <$> M.runFrom Y st := by
  intro K placeCall M
  refine (Machine.runFrom_simulate_left K M (fun s => (s,(base.main,base.bind),ch))
    placeCall (fun q => ProbOracleComp.query q) (fun i s => ?_) Y st).trans ?_
  · rw [ProbOracleComp.simulate_query_self]
    exact hosted_innerDeliver H encS keyS base ch κ i s
  · rw [ProbOracleComp.simulate_query_self]

private noncomputable def deliveryEval {α : Type} (base : FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (Y : ProbOracleComp (fun _ : Fin 2 => NetR P) α) :
    StateT (State H) ProbComp α :=
  OracleComp.interpret (sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
    (innerDeliver H base ch)) Y

omit [Session Sid] [DecidableEq Sid] in
omit [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem deliveryMachine_run {ι α : Type} {I : ι → Type}
    (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (Y : ProbOracleComp (fun _ : Fin 2 => NetR P) α) (init st : State H) :
    (deliveryMachine (I := I) H base ch init).runFrom Y st =
      ProbOracleComp.sample ((deliveryEval H base ch Y).run st) := by
  induction Y using OracleComp.induction generalizing st with
  | pure a => exact (ProbOracleComp.sample_pure _).symm
  | query_bind q next ih =>
    change (deliveryMachine (I := I) H base ch init).runFrom (OracleComp.query q >>= next) st =
      ProbOracleComp.sample ((deliveryEval H base ch (OracleComp.query q >>= next)).run st)
    rw [Machine.runFrom_bind]
    unfold deliveryEval
    rw [OracleComp.run_interpret_bind, OracleComp.run_interpret_query, ProbOracleComp.sample_bind]
    have hs :
        (deliveryMachine (I := I) H base ch init).runFrom (OracleComp.query q) st =
          ProbOracleComp.sample ((sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
            (innerDeliver H base ch) q).run st) := by
      cases q with
      | inl n =>
        rw [Machine.runFrom_query_inl, ← ProbOracleComp.sample_map]
        rfl
      | inr i => exact Machine.runFrom_query (deliveryMachine (I := I) H base ch init) i st
    rw [hs]
    apply congrArg _
    funext x
    exact ih x.1 x.2

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem map_fetch {M N : Type → Type} [Monad M] [Monad N]
    (transform : ∀ {α : Type}, M α → N α)
    (hpure : ∀ (α : Type) (a : α), transform (pure a : M α) = pure a)
    (hbind : ∀ (α β : Type) (p : M α) (f : α → M β),
      transform (p >>= f) = (transform p >>= fun x => transform (f x)))
    (f : Fin 2 → M (NetR P)) :
    transform (PassiveExchange.fetch f) = PassiveExchange.fetch (fun i => transform (f i)) := by
  unfold PassiveExchange.fetch
  rw [hbind]
  congr 1
  funext a
  split
  · rw [hbind]
    congr 1
    funext b
    split
    · rw [hbind]
      congr 1
      funext c
      split
      · rw [hbind]
        congr 1
        funext d
        split <;> rw [hpure]
      · rw [hpure]
    · rw [hpure]
  · rw [hpure]

omit [Session Sid] [DecidableEq Sid] in
/-- The entire cold transcript fetch in the actual passive controller has the
same program as the direct private sampler, with the exact early exits. -/
theorem hosted_fetch {V : Type} (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ)
    (st : State H) :
    let K := (grouped encS keyS H (pure ch) κ).host V
    let lift := liftImports (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
    K.runFrom (ProbOracleComp.simulate lift (PassiveExchange.fetch PassiveExchange.deliverCall))
      (st,(base.main,base.bind),ch) =
      (fun (r,s) => (r,s,(base.main,base.bind),ch)) <$>
        ProbOracleComp.sample
          ((PassiveExchange.fetch (innerDeliver H base ch)).run st) := by
  intro K lift
  let Y := PassiveExchange.fetch (fun i : Fin 2 => ProbOracleComp.query (spec := fun _ => NetR P) i)
  have h := hosted_delivery_program (V := V) H encS keyS base ch κ Y st
  dsimp only at h
  rw [deliveryMachine_run] at h
  have heval : deliveryEval H base ch Y = PassiveExchange.fetch (innerDeliver H base ch) := by
    refine (map_fetch (fun p => deliveryEval H base ch p) (fun _ _ => rfl)
      (fun _ _ p f => OracleComp.interpret_bind _ p f)
      (fun i => ProbOracleComp.query (spec := fun _ => NetR P) i)).trans ?_
    congr 1
    funext i
    unfold deliveryEval
    change OracleComp.interpret _ (OracleComp.query (spec := probOracleSpec (fun _ : Fin 2 => NetR P)) (.inr i)) = _
    rw [OracleComp.interpret_query]
  rw [heval] at h
  have hip : ProbOracleComp.simulate lift (PassiveExchange.fetch PassiveExchange.deliverCall) =
      ProbOracleComp.simulate
        (fun i => ProbOracleComp.simulate lift (PassiveExchange.deliverCall i)) Y := by
    rw [map_fetch (fun p => ProbOracleComp.simulate lift p) (fun _ _ => rfl)
      (fun _ _ p f => ProbOracleComp.simulate_bind _ p f)]
    symm
    exact map_fetch (fun p => ProbOracleComp.simulate _ p) (fun _ _ => rfl)
      (fun _ _ p f => ProbOracleComp.simulate_bind _ p f)
      (fun i => ProbOracleComp.query (spec := fun _ => NetR P) i)
  rw [hip]
  exact h

omit [Session Sid] [DecidableEq Sid] in
/-- Preparation uses the actual four-prefix schedule and installs exactly the
digest-selected challenge patch. A previously prepared front does no work. -/
theorem hosted_prepareHonest {V : Type}
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ)
    (front : PassiveReads.Cache P) (st : State H) :
    let K := (grouped encS keyS H (pure ch) κ).host V
    let lift := liftImports (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
    K.runFrom (ProbOracleComp.simulate lift (PassiveReads.prepareAt (base.first,(),base.challenge) front))
      (st,(base.main,base.bind),ch) =
      (fun (r,s) => (r,s,(base.main,base.bind),ch)) <$>
        ProbOracleComp.sample ((prepareHonest H base ch front).run st) := by
  intro K lift
  cases front with
  | none =>
    unfold PassiveReads.prepareAt prepareHonest
    rw [ProbOracleComp.simulate_map, Machine.runFrom_map]
    erw [hosted_fetch H encS keyS base ch κ st]
    simp only [Functor.map_map, StateT.run_map, ProbOracleComp.sample_map]
    rfl
  | some v =>
    simp only [PassiveReads.prepareAt, prepareHonest, ProbOracleComp.simulate_pure,
      Machine.runFrom_pure, StateT.run_pure, ProbOracleComp.sample_pure, map_pure]

/-- A warmed eval is exactly one native gate and preserves every classical
state component. The gate can be replaced by its clean implementation. -/
theorem honestDirect_warm_eval (sid : Sid)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (base : FixedTables.Tables P) (foreign : Sid → FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ)
    (origin : Caller (Position Sid 2))
    (st : State H) (front : PassiveReads.Small P) (c : Cache P Sid) :
    ((honestDirectMachine H sid encS keyS base foreign ch κ).handle (.inr (origin,.eval))).run
      (st,some front,c) = (do
        let w := (readyValue H base.main base.bind ch st).1
        WriteExecution.evalOn Function.Embedding.inr
          (xorGate (honestWarmAnswer sid base foreign w front c))
        pure ((), st, some front, c)) := by
  have hp : (pure front : StateT (State H) ProbComp (PassiveReads.Small P)) st =
      pure (front,st) := rfl
  simp only [honestDirectMachine, StateT.run, prepareHonest, hp,
    ProbOracleComp.sample_pure, pure_bind]

/-- With the passive prefix already cached, a permitted foreign write is a
deterministic ordered update relative to the unpatched foreign deck. -/
theorem honestDirect_warm_write (sid : Sid)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (base : FixedTables.Tables P) (foreign : Sid → FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ)
    (i : Sid) (hi : i ≠ sid) (w : ProgrammableRO.Writes (Value (P := P)))
    (st : State H) (front : PassiveReads.Small P) (c : Cache P Sid) :
    ((honestDirectMachine H sid encS keyS base foreign ch κ).handle
      (.inr (.component ⟨i,none⟩,.program w))).run (st,some front,c) =
      pure (true,st,some front,
        deltaBatch (Programmable.answer (GlobalLayout.layout P Sid) {tables := foreign}) i w ++ c) := by
  cases w with
  | nil => simp [honestDirectMachine, StateT.run, hi, deltaBatch]
  | cons x w =>
    have hp : (pure front : StateT (State H) ProbComp (PassiveReads.Small P)) st =
        pure (front,st) := rfl
    simp only [honestDirectMachine, StateT.run, ite_eq_right hi, prepareHonest, hp,
      ProbOracleComp.sample_pure, pure_bind]

abbrev HonestPublicState (H : RowHiding P) := State H × PassiveReads.Cache P

omit [Session Sid] [DecidableEq Sid] in
/-- Classical preparation used by both the ordinary and replayed public eval. -/
noncomputable def honestPreparation (base : FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (s : HonestPublicState H) :
    PMF (HonestPublicState H) :=
  ((prepareHonest H base ch s.2).run s.1).eval.map fun (v,st') => (st',some v)

omit [Session Sid] [DecidableEq Sid] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem honestPreparation_stable (base : FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (s r : HonestPublicState H)
    (hr : r ∈ (honestPreparation H base ch s).support) :
    honestPreparation H base ch r = PMF.pure r := by
  rw [honestPreparation, PMF.support_map] at hr
  rcases hr with ⟨p,_,hp⟩
  rcases hp with rfl
  simp only [honestPreparation, prepareHonest, StateT.run_pure, ProbComp.eval_pure, PMF.pure_map]

/-- Before preparation the raw answer is unused. After preparation this is
the ordinary wide answer with the exact two honest target patches. -/
noncomputable def honestLegacyRaw (sid : Sid) (base : FixedTables.Tables P)
    (foreign : Sid → FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (s : HonestPublicState H) : Word (A P Sid) → Word (B P) :=
  Programmable.answer (GlobalLayout.layout P Sid)
    {tables := honestWarmTables sid base foreign (readyValue H base.main base.bind ch s.1).1
      (s.2.getD (PassiveReads.smallAt (base.first,(),base.challenge) none))}

omit [Session Sid] [DecidableEq Sid] in
noncomputable def honestLocalStep (base : FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) :
    ∀ j, HonestPublicState H → PMF (LocalR P j × HonestPublicState H)
  | .inl (i,y), (st,front) =>
    let (w,v) := readyValue H base.main base.bind ch st
    let (a,v') := QromOT.BatchOTq.Passive.inputP i y
      (v.attach QromOT.BatchOTq.dfltTable (fun _ => 0))
    PMF.pure (a,.inr (w,Warm.erase v'),front)
  | .inr (.inl _), s => PMF.pure (.inl none,s)
  | .inr (.inr q), (st,front) =>
    ((prepareHonest H base ch front).run st).eval.bind fun (v,st') =>
      ((scheduleHonest H base ch q v).run st').eval.map fun ((a,v'),st'') =>
        (.inr a, st'',some v')

end QromOT.BatchOT.Global.CertifiedFixed
