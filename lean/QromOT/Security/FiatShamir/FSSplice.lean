import QromOT.Security.FiatShamir.FSDelayedCoins
import QromOT.Security.FiatShamir.FSCorrection

/-! # Cutting a native execution before its first eligible receiver check

The prefix retains the suspended classical program and the exact outstanding
call. The ambient monad carries all quantum operations and the reference
system through the cut. -/
noncomputable section
namespace QromOT.BatchOT.FS

open QromOT.BatchOTq Cslib Cslib.Quantum
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

namespace Breakpoint

variable {ι J α σ L : Type} {I : ι → Type} {E : J → Type}

/-- A completed caller or a pending activation together with its continuation. -/
inductive Exit (E : J → Type) (α σ L : Type)
  | done (out : α) (state : σ)
  | pending (mark : L) (q : ℕ ⊕ J) (next : probOracleSpec E q → ProbOracleComp E α) (state : σ)

def runUntilWith (step : (q : ℕ ⊕ J) → σ → ProbOracleComp I (probOracleSpec E q × σ))
    (atCall : ℕ ⊕ J → σ → Option L) :
    ProbOracleComp E α → σ → ProbOracleComp I (Exit E α σ L)
  | .pure a, s => pure (.done a s)
  | .liftBind q next, s =>
    match atCall q s with
    | some l => pure (.pending l q next s)
    | none => do
      let (y,t) ← step q s
      runUntilWith step atCall (next y) t

abbrev runUntil (M : Machine I E) (atCall : ℕ ⊕ J → M.State → Option L)
    (Z : ProbOracleComp E α) (s : M.State) := runUntilWith M.handler atCall Z s

theorem congr_before {h₁ h₂ : (q : ℕ ⊕ J) → σ → ProbOracleComp I (probOracleSpec E q × σ)}
    (atCall : ℕ ⊕ J → σ → Option L)
    (agree : ∀ q s, atCall q s = none → h₁ q s = h₂ q s)
    (Z : ProbOracleComp E α) (s : σ) :
    runUntilWith h₁ atCall Z s = runUntilWith h₂ atCall Z s := by
  induction Z using OracleComp.induction generalizing s with
  | pure a => rfl
  | query_bind q next ih =>
    change runUntilWith _ _ (.liftBind q next) s = runUntilWith _ _ (.liftBind q next) s
    simp only [runUntilWith]
    cases h : atCall q s with
    | some l => rfl
    | none => rw [agree q s h]; exact bind_congr fun x => ih x.1 x.2

/-- Resume the exact activation on the same native machine. -/
def resume (M : Machine I E) : Exit E α M.State L → ProbOracleComp I (α × M.State)
  | .done x s => pure (x,s)
  | .pending _ q next s => M.runFrom (.liftBind q next) s

/-- Exact equality as native programs; every quantum reference state and every
later observation can be applied to either side. No cost or termination premise. -/
theorem prefix_resume (M : Machine I E) (atCall : ℕ ⊕ J → M.State → Option L)
    (Z : ProbOracleComp E α) (s : M.State) :
    (runUntil M atCall Z s >>= resume M) = M.runFrom Z s := by
  induction Z using OracleComp.induction generalizing s with
  | pure a => rfl
  | query_bind q next ih =>
    change (runUntil M atCall (.liftBind q next) s >>= resume M) = _
    simp only [runUntil,runUntilWith]
    cases atCall q s with
    | some l => rfl
    | none =>
      rw [bind_assoc]
      change _ = ((M.handler q).run s >>= fun x => M.runFrom (next x.1) x.2)
      exact bind_congr fun x => ih x.1 x.2

end Breakpoint

variable {P : Params}

/-- Live version of the stopped machine. At the check it executes the original
receiver handler and can deliver the correction and process subsequent payloads. -/
def liveMachine (st₀ : State P) (K : Option P.Flight1) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty (CutLend P) (CutReply P) where
  State := P.BindTable × CutRest P
  init := (cutMachine st₀ K).init
  handle p s :=
    match p, s.2 with
    | .inr q, .inl st =>
      match checkAtCall st q with
      | some _ => (fun (y,t) => (y,s.1,Sum.inl {t with bind := st.bind})) <$>
          network {0} q {st with bind := s.1}
      | none => ((cutMachine st₀ K).handle (.inr q)).run s
    | p, _ => ((cutMachine st₀ K).handle p).run s

/-- First eligible network activation, observed before the receiver answers it.
The caller's private samples and quantum operations never trigger a check. -/
def firstCall {W : Type} :
    ℕ ⊕ (QOp W ⊕ (Σ p : CutPort P, CutLend P p ↪ W)) → P.BindTable × CutRest P →
      Option (BitVec P.wb × P.Flight4)
  | .inr (.inr ⟨.inr q,_⟩), (_, .inl st) => checkAtCall st q
  | _, _ => none

/-- Suspending the live caller at the monitored check and resuming it gives
its original program, including its output, final machine state, and all gates. -/
theorem spliceLive {W α : Type} (st₀ : State P) (K : Option P.Flight1)
    (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) α) (s : P.BindTable × CutRest P) :
    (Breakpoint.runUntil ((cutMachine st₀ K).host W) firstCall Z s >>=
      Breakpoint.resume ((liveMachine st₀ K).host W)) =
      ((liveMachine st₀ K).host W).runFrom Z s := by
  have eqn : Breakpoint.runUntil ((cutMachine st₀ K).host W) firstCall Z s =
      Breakpoint.runUntil ((liveMachine st₀ K).host W) firstCall Z s := by
    apply Breakpoint.congr_before
    intro q t h
    rcases q with n | op | ⟨p,l⟩
    · rfl
    · rfl
    · change ProbOracleComp.simulate (wireMap (resolve l)) (((cutMachine st₀ K).handle p).run t) =
        ProbOracleComp.simulate (wireMap (resolve l)) (((liveMachine st₀ K).handle p).run t)
      apply congrArg
      rcases t with ⟨G,st | f⟩
      · rcases p with p | q
        · rfl
        · change checkAtCall st q = none at h
          simp [liveMachine,StateT.run,h]
          rfl
      · cases p <;> rfl
  rw [eqn]
  exact Breakpoint.prefix_resume ((liveMachine st₀ K).host W) firstCall Z s


private def embedLive (base : P.BindTable) (st : State P) : P.BindTable × CutRest P :=
  (st.bind, .inl {st with bind := base})

private theorem receiver_keeps_bind (st : State P) (start : Bool) :
    (receiverStep start st).2.bind = st.bind := by
  rcases st with ⟨T,G,H,r,s,ch,p,phase,sr,t,b,c⟩
  cases start <;> cases ch <;> cases phase <;> cases b <;> try cases ‹Message P›
  all_goals first | rfl | (simp only [receiverStep]; split <;> rfl)

private theorem embed_network (base : P.BindTable) (st : State P) (q : Query P) :
    (fun (y,t) => (y,st.bind,(Sum.inl {t with bind := base} : CutRest P))) <$>
      network {0} q st = Prod.map id (embedLive base) <$> network {0} q st := by
  cases q with
  | deliver i | inject i m =>
    fin_cases i <;> simp [network,Prod.map,embedLive,receiver_keeps_bind]
  | read i => rfl
  | main | bind | first | challenge => rfl

private theorem embed_party (base : P.BindTable) (st : State P) (i : Fin 2) (x : BatchInput P) :
    let (y,t) := party {0} i x {st with bind := base}
    (y,st.bind,(Sum.inl t : CutRest P)) =
      Prod.map id (embedLive base) (party {0} i x st) := by
  fin_cases i <;> cases x <;> simp [party,embedLive]
  all_goals repeat' split <;> rfl

section ActualProtocol
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

private theorem liveHandle_actual (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (κ : ℕ) (st₀ st : State P) (base : P.BindTable) (p : CutPort P) :
    ((liveMachine st₀ none).handle p).run (embedLive base st) =
      Prod.map id (embedLive base) <$> ((protocol P encS keyS κ {0}).handle p).run st := by
  rcases p with ⟨i,x⟩ | q
  · exact congrArg pure (embed_party base st i x)
  · change (match checkAtCall {st with bind := base} q with
      | some _ => _
      | none => ((cutMachine st₀ none).handle (.inr q)).run (embedLive base st)) = _
    cases h : checkAtCall {st with bind := base} q with
    | some val => exact embed_network base st q
    | none =>
      simp only [cutMachine,StateT.run,embedLive,h,keyDelivery]
      exact embed_network base st q

/-- Splice into the actual corrupt-sender execution of the native four-round
protocol. The equality precedes evaluation on any mixed caller/reference state. -/
theorem splice_actual {W α : Type} (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (κ : ℕ) (st : State P) (base : P.BindTable)
    (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) α) :
    (Breakpoint.runUntil ((cutMachine st none).host W) firstCall Z (embedLive base st) >>=
      Breakpoint.resume ((liveMachine st none).host W)) =
      Prod.map id (embedLive base) <$> (((protocol P encS keyS κ {0}).host W).runFrom Z st) := by
  rw [spliceLive]
  refine Machine.runFrom_map_state ((liveMachine st none).host W) ((protocol P encS keyS κ {0}).host W)
    (embedLive base) ?_ Z st
  intro port a
  rcases port with op | ⟨p,l⟩
  · erw [QMachine.host_handle_inl, QMachine.host_handle_inl, Functor.map_map]
    rfl
  · erw [QMachine.host_handle_inr,QMachine.host_handle_inr,liveHandle_actual encS keyS κ st a base p,
      ProbOracleComp.simulate_map]
    rfl

end ActualProtocol

namespace Breakpoint
variable {ι J α β γ σ D : Type} {I : ι → Type} {E : J → Type}
variable (device : (q : ι) → D → PMF (I q × D))

def observe (Z : ProbOracleComp I α) (s : D) (f : α → β) : PMF β :=
  (ProbOracleComp.runWith device Z s).map (fun x => f x.1)

private theorem observe_bind (Z : ProbOracleComp I α) (k : α → ProbOracleComp I β)
    (s : D) (f : β → γ) :
    observe device (Z >>= k) s f =
      (ProbOracleComp.runWith device Z s).bind (fun x => observe device (k x.1) x.2 f) := by
  simp only [observe, ProbOracleComp.runWith_bind, PMF.map_bind]

private theorem observe_pure (a : α) (s : D) (f : α → β) :
    observe device (pure a) s f = PMF.pure (f a) := by
  simp [observe]

private theorem observe_map (Z : ProbOracleComp I α) (g : α → β) (s : D) (f : β → γ) :
    observe device (g <$> Z) s f = observe device Z s (f ∘ g) := by
  simp only [observe,ProbOracleComp.runWith_map,PMF.map_comp]
  rfl

def exitValue {L A : Type} (atEnd : σ → A) (atHit : L → A) : Exit E α σ L → A
  | .done _ t => atEnd t
  | .pending l _ _ _ => atHit l

/-- A permanent record can be read at the first marked activation, discarding
the tail only when computing its marginal probability. -/
theorem firstLaw (M : Machine I E) {L A : Type} (stop : ℕ ⊕ J → M.State → Option L)
    (atEnd : M.State → A) (atHit : L → A)
    (once : ∀ (q : ℕ ⊕ J) (st : M.State) (l : L), stop q st = some l →
      ∀ (next : probOracleSpec E q → ProbOracleComp E α) (s : D),
      observe device (M.runFrom (.liftBind q next) st) s (fun x => atEnd x.2) = PMF.pure (atHit l))
    (Z : ProbOracleComp E α) (st : M.State) (s : D) :
    observe device (runUntil M stop Z st) s (exitValue atEnd atHit) =
    observe device (M.runFrom Z st) s (fun x => atEnd x.2) := by
  induction Z using OracleComp.induction generalizing st s with
  | pure a =>
    change observe device (pure (Exit.done a st)) s _ = observe device (pure (a,st)) s _
    rw [observe_pure,observe_pure]
    rfl
  | query_bind q next ih =>
    change observe device (runUntilWith _ _ (.liftBind q next) _) _ _ = _
    simp only [runUntilWith]
    cases h : stop q st with
    | some l => rw [observe_pure]; exact (once q st l h next s).symm
    | none =>
      change observe device ((M.handler q st) >>= _) _ _ =
        observe device (M.handler q st >>= fun x => M.runFrom (next x.1) x.2) _ _
      rw [observe_bind,observe_bind]
      exact congrArg (PMF.bind _) (funext fun x => ih x.1.1 x.1.2 x.2)

end Breakpoint

section FirstResponse
open Breakpoint
variable {P : Params} {W α D : Type} (st₀ : State P) (K : Option P.Flight1)

private abbrev hostCut (W : Type) := (cutMachine st₀ K).host W

private theorem frozen_step (G : P.BindTable) (f : P.Flight4)
    (q : ℕ ⊕ (QOp W ⊕ (Σ p : CutPort P, CutLend P p ↪ W))) :
    ∃ a : ProbOracleComp (ClosedPorts (W ⊕ Empty)) (probOracleSpec (QPorts W (CutLend P) (CutReply P)) q),
      (hostCut st₀ K W).handler q (G,.inr f) =
        (fun y => (y,(G,(Sum.inr f : CutRest P)))) <$> a := by
  rcases q with n | op | ⟨p,l⟩
  · exact ⟨ProbOracleComp.sample (ProbComp.unifFin n), by rfl⟩
  · exact ⟨_,QMachine.host_handle_inl _ _ _ _⟩
  · cases p with
    | inl x => exact ⟨pure none,by rfl⟩
    | inr q => exact ⟨pure none,by rfl⟩

private theorem frozen_observe (device : (q : _) → D → PMF (ClosedPorts (W ⊕ Empty) q × D))
    (G : P.BindTable) (f : P.Flight4) (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) α)
    (s : D) :
    observe device ((hostCut st₀ K W).runFrom Z (G,.inr f)) s
      (fun x => fullResponse x.2.2) = PMF.pure (some f) := by
  induction Z using OracleComp.induction generalizing s with
  | pure a =>
    change observe device (pure (a,(G,(Sum.inr f : CutRest P)))) s _ = _
    exact Breakpoint.observe_pure device _ _ _
  | query_bind q next ih =>
    obtain ⟨a,ha⟩ := frozen_step st₀ K G f q
    change observe device (((hostCut st₀ K W).handler q (G,.inr f)) >>= _) s _ = _
    erw [ha,bind_map_left,Breakpoint.observe_bind]
    change ((ProbOracleComp.runWith device a s).bind fun x => observe device ((hostCut st₀ K W).runFrom (next x.1) (G,.inr f)) x.2 _) = _
    simp_rw [ih]
    exact PMF.bind_const _ _

/-- Marginal law of the full first response in the suspended execution. The
continuation and its quantum state are discarded only in this marginal. -/
theorem firstResponseLaw {Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (G : P.BindTable) (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) α)
    (s : DeviceState (Wires.card (W ⊕ Empty)) Ref Unit) :
    observe (closedHandler (W ⊕ Empty))
      (runUntil (hostCut st₀ K W) firstCall Z (G,.inl st₀)) s (exitValue (fun t => fullResponse t.2) (fun l => some l.2)) = responseLaw st₀ K Z s G := by
  have once (q : ℕ ⊕ (QOp W ⊕ (Σ p : CutPort P, CutLend P p ↪ W))) (st : P.BindTable × CutRest P)
      (l : BitVec P.wb × P.Flight4) (h : firstCall q st = some l)
      (next : probOracleSpec (QPorts W (CutLend P) (CutReply P)) q → ProbOracleComp (QPorts W (CutLend P) (CutReply P)) α)
      (s' : DeviceState (Wires.card (W ⊕ Empty)) Ref Unit) :
      observe (closedHandler (W ⊕ Empty)) ((hostCut st₀ K W).runFrom (.liftBind q next) st) s'
        (fun x => fullResponse x.2.2) = PMF.pure (some l.2) := by
    rcases st with ⟨g,st | f⟩ <;> rcases q with n | op | ⟨p,w⟩ <;> try cases h
    all_goals rcases p with ix | nq <;> try cases h
    change checkAtCall st nq = some l at h
    have step : ((hostCut st₀ K W).handle (.inr ⟨Sum.inr nq,w⟩)).run (g,.inl st) =
        pure (none,(g,(Sum.inr l.2 : CutRest P))) := by
      erw [QMachine.host_handle_inr]
      simp [cutMachine,StateT.run,h]
      rfl
    change observe _ ((((hostCut st₀ K W).handle (.inr ⟨Sum.inr nq,w⟩)).run (g,.inl st)) >>= _) _ _ = _
    erw [step,pure_bind]
    exact frozen_observe st₀ K _ g l.2 _ s'
  have a := Breakpoint.firstLaw (closedHandler (W ⊕ Empty)) (hostCut st₀ K W) firstCall
    (fun t => fullResponse t.2) (fun l => some l.2) once Z (G,.inl st₀) s
  refine a.trans ?_
  simp only [responseLaw,observe,PMF.map_comp]
  rfl

end FirstResponse
namespace Breakpoint

def Exit.mapState {J α σ L : Type} {E : J → Type} (f : σ → σ) :
    Exit E α σ L → Exit E α σ L
  | .done a s => .done a (f s)
  | .pending l q next s => .pending l q next (f s)

/-- Change private state at the suspended activation, preserving the caller's
outstanding question, continuation, and all preceding native quantum operations. -/
theorem runUntil_mapState {ι J α σ L : Type} {I : ι → Type} {E : J → Type}
    (step : (q : ℕ ⊕ J) → σ → ProbOracleComp I (probOracleSpec E q × σ))
    (stop : ℕ ⊕ J → σ → Option L) (f : σ → σ)
    (h : ∀ q s, step q (f s) = Prod.map id f <$> step q s)
    (hs : ∀ q s, stop q (f s) = stop q s) (Z : ProbOracleComp E α) (s : σ) :
    runUntilWith step stop Z (f s) = Exit.mapState f <$> runUntilWith step stop Z s := by
  induction Z using OracleComp.induction generalizing s with
  | pure a => rfl
  | query_bind q next ih =>
    change runUntilWith _ _ (.liftBind q next) _ = _ <$> runUntilWith _ _ (.liftBind q next) _
    simp only [runUntilWith,hs]
    cases stop q s with
    | some l => rfl
    | none =>
      rw [h,bind_map_left,map_bind]
      exact bind_congr fun x => ih x.1 x.2

end Breakpoint

/-- In the switched first-key experiment, the receiver's private coins can be
installed after the sender has submitted its entire response, before producing the
correction. The equality is of programs, retaining the live continuation. -/
theorem suspendedCoins {W α : Type} (st₀ : State P) (K : P.Flight1) (r : RecvCoins P)
    (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) α)
    (s : P.BindTable × CutRest P) :
    Breakpoint.runUntil ((cutMachine st₀ (some K)).host W) firstCall Z (mapCoins r s) =
      Breakpoint.Exit.mapState (mapCoins r) <$>
        Breakpoint.runUntil ((cutMachine st₀ (some K)).host W) firstCall Z s := by
  apply Breakpoint.runUntil_mapState _ _ _ (cutHandlerCoins r st₀ K)
  rintro (n | op | ⟨p,l⟩) ⟨G,st | f⟩ <;> try rfl
  cases p with
  | inl i => rfl
  | inr q => exact check_coins r st q

end QromOT.BatchOT.FS
