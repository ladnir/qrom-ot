import QromOT.Security.FiatShamir.FSIdealTail

/-! # A common native prefix for the two corrupt-sender executions

Before the check the receiver can choose once, the sender can overwrite its
inbox, and the scheduler can deliver keys once. The prefix retains both
mailboxes. It stops before responding to the first eligible check. -/
noncomputable section
namespace QromOT.BatchOT.FS
open QromOT.BatchOTq Cslib Cslib.Quantum CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
variable {P : Params}

namespace Breakpoint

/-- The first eligible activation is not consumed by the prefix. A concrete
machine may therefore be replaced by a common prefix and a separately proved
continuation on that activation. -/
theorem factor {ι J α L : Type} {I : ι → Type} {E : J → Type}
    (M : Machine I E) (B : Machine I E) (φ : B.State → M.State)
    (stop : ℕ ⊕ J → B.State → Option L)
    (finish : Exit E α B.State L → ProbOracleComp I α)
    (before : ∀ q s, stop q s = none → M.handler q (φ s) = Prod.map id φ <$> B.handler q s)
    (done : ∀ x t, finish (.done x t) = pure x)
    (hit : ∀ q (next : probOracleSpec E q → ProbOracleComp E α) t l,
      stop q t = some l → Prod.fst <$> M.runFrom (.liftBind q next) (φ t) = finish (.pending l q next t))
    (Z : ProbOracleComp E α) (s : B.State) :
    Prod.fst <$> M.runFrom Z (φ s) = (runUntil B stop Z s >>= finish) := by
  induction Z using OracleComp.induction generalizing s with
  | pure a => exact (done a s).symm
  | query_bind q next ih =>
    change _ = runUntilWith _ _ (.liftBind q next) s >>= finish
    simp only [runUntilWith]
    cases h : stop q s with
    | some l => exact hit q next s l h
    | none =>
      change (Prod.fst <$> (M.handler q (φ s) >>= _)) = (_ >>= _) >>= _
      rw [before q s h,bind_map_left,map_bind,bind_assoc]
      exact bind_congr fun x => ih x.1 x.2

end Breakpoint

namespace Prefix
structure Pending (P : Params) where
  started : Bool := false
  choice : Option P.Choice := none
  inbox : Option (Message P) := none

def reply (K : P.Flight1) (s : Pending P) : Option (Message P) :=
  if s.started then some (.keys K) else none

def mark (d : BitVec P.wb) (s : Pending P) (m : Option (Message P)) :
    Option (BitVec P.wb × P.Flight4) :=
  match s.started,s.choice,m with
  | true,some _,some (.response f) => some (d,f)
  | _,_,_ => none

def checkCall (d : BitVec P.wb) (s : Pending P) : Query P → Option (BitVec P.wb × P.Flight4)
  | .deliver 1 => mark d s s.inbox
  | .inject 0 m => mark d s (some m)
  | _ => none

def stop {W : Type} (d : BitVec P.wb) :
    ℕ ⊕ (QOp W ⊕ (Σ p : CutPort P, CutLend P p ↪ W)) → Pending P → Option (BitVec P.wb × P.Flight4)
  | .inr (.inr ⟨.inr q,_⟩),s => checkCall d s q
  | _,_ => none

def input (i : Fin 2) (x : BatchInput P) (s : Pending P) : Pending P :=
  match i,x,s.choice with
  | 1,.choose σ,none => {s with choice := some σ}
  | _,_,_ => s

def net (T : P.Table) (G : P.BindTable) (H : Hashes P) (K : P.Flight1) :
    (q : Query P) → Pending P →
    ProbOracleComp (QPorts (Empty ⊕ lend P q) (fun _ : Empty => Empty) OracleSpec.empty)
      (Option (Message P) × Pending P)
  | .deliver i,s => pure (if i = 1 && !s.started then (some (.keys K),{s with started := true}) else (none,s))
  | .inject i m,s => pure (none, if i = 0 then {s with inbox := some m} else s)
  | .read i,s => pure (if i = 0 then s.inbox else reply K s,s)
  | .main,s => Tail.oracleGate (mainFun P T) s
  | .bind,s => Tail.oracleGate (bindFun P G) s
  | .first,s => Tail.oracleGate (onBits (fun k => bitVecEquiv P.wb (H.first k))) s
  | .challenge,s => Tail.oracleGate (onBits (fun x : Digests P => code P.Seed (H.challenge x))) s

def machine (T : P.Table) (G : P.BindTable) (H : Hashes P) (K : P.Flight1) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty (CutLend P) (CutReply P) where
  State := Pending P
  init := pure {}
  handle
    | .inl (i,x) => fun s => pure (none,input i x s)
    | .inr q => net T G H K q

def real (st : State P) (K : P.Flight1) (s : Pending P) : State P :=
  {st with
    choice := s.choice
    fromSender := s.inbox
    fromReceiver := reply K s
    receiver := if s.started then .checking (st.H.first K) else .start}

def ideal (st : SenderSim.Private P) (s : Pending P) : SenderSim.Joint P :=
  ({st with
    phase := if s.started then .checking (st.H.first st.first) else .start
    fromSender := s.inbox
    fromReceiver := reply st.first s},{receiverChoice := s.choice})

def stopPort (d : BitVec P.wb) (p : CutPort P) (s : Pending P) :
    Option (BitVec P.wb × P.Flight4) :=
  match p with
  | .inr q => checkCall d s q
  | _ => none

def finish {W : Type} (T : P.Table) (G : P.BindTable) (H : Hashes P) (K : P.Flight1)
    (answer : BitVec P.wb → P.Flight4 → P.Choice → ProbComp (Decision P)) :
    Breakpoint.Exit (QPorts W (CutLend P) (CutReply P)) Bool (Pending P) (BitVec P.wb × P.Flight4) →
      ProbOracleComp (ClosedPorts (W ⊕ Empty)) Bool
  | .done x _ => pure x
  | .pending (_,f) (.inr (.inr ⟨.inr _,_⟩)) next s =>
    match s.choice with
    | some σ => do
      let a ← ProbOracleComp.sample (answer (H.first K) f σ)
      Tail.afterCheck T G H (reply K s) f a next
    | none => pure false
  | .pending _ _ _ _ => pure false

private theorem host_before {W : Type} (T : P.Table) (G : P.BindTable) (H : Hashes P) (K : P.Flight1)
    (M : QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty (CutLend P) (CutReply P))
    (φ : Pending P → M.State)
    (h : ∀ p s, stopPort (H.first K) p s = none →
      (M.handle p).run (φ s) = Prod.map id φ <$> ((machine T G H K).handle p).run s)
    (q) (s : Pending P) (early : stop (W := W) (H.first K) q s = none) :
    (M.host W).handler q (φ s) = Prod.map id φ <$> ((machine T G H K).host W).handler q s := by
  rcases q with n | op | ⟨p,e⟩
  · change (StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))).run _ = _ <$> (StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))).run _
    simp only [StateT.run_lift,bind_pure_comp]
    rfl
  · change ((M.host W).handle (.inl op)).run (φ s) = Prod.map id φ <$> (((machine T G H K).host W).handle (.inl op)).run s
    erw [QMachine.host_handle_inl,QMachine.host_handle_inl,Functor.map_map]
    rfl
  · have he : stopPort (H.first K) p s = none := by cases p <;> exact early
    change ((M.host W).handle (.inr ⟨p,e⟩)).run (φ s) = Prod.map id φ <$> (((machine T G H K).host W).handle (.inr ⟨p,e⟩)).run s
    erw [QMachine.host_handle_inr,QMachine.host_handle_inr,h p s he,ProbOracleComp.simulate_map]
    rfl

private theorem hit_shape (d d' : BitVec P.wb) (f : P.Flight4) (q : Query P) (s : Pending P)
    (h : checkCall d s q = some (d',f)) : d' = d ∧ s.started = true ∧
      ∃ σ, s.choice = some σ ∧ ((q = .deliver 1 ∧ s.inbox = some (.response f)) ∨ q = .inject 0 (.response f)) := by
  rcases s with ⟨on,ch,m⟩
  cases q with
  | deliver i =>
    fin_cases i
    · cases h
    · cases on <;> cases ch <;> cases m <;> try cases h
      cases ‹Message P› <;> cases h
      exact ⟨rfl,rfl,_,rfl,Or.inl ⟨rfl,rfl⟩⟩
  | inject i y =>
    fin_cases i
    · cases on <;> cases ch <;> cases y <;> cases h
      exact ⟨rfl,rfl,_,rfl,Or.inr rfl⟩
    · cases h
  | read | main | bind | first | challenge => cases h

section Native
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

theorem real_before (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (st : State P) (K : P.Flight1) (keys : Receiver.flight1 st.T st.r = K)
    (p : CutPort P) (s : Pending P) (early : stopPort (st.H.first K) p s = none) :
    ((protocol P encS keyS κ {0}).handle p).run (real st K s) =
      Prod.map id (real st K) <$> ((machine st.T st.bind st.H K).handle p).run s := by
  rcases s with ⟨on,ch,mail⟩
  rcases p with ⟨i,x⟩ | q
  · fin_cases i <;> cases x <;> cases on <;> cases ch <;> rfl
  cases q with
  | main | first | bind | challenge => rfl
  | read i => fin_cases i <;> rfl
  | inject i m =>
    fin_cases i
    · cases on <;> cases ch <;> cases m <;> first | rfl | cases early
    · rfl
  | deliver i =>
    fin_cases i
    · rfl
    · cases on with
      | false =>
        simp [protocol,StateT.run,network,receiverStep,real,keys,machine,net,reply]
        rfl
      | true => cases ch <;> cases mail <;> first | rfl | (cases ‹Message P› <;> first | rfl | cases early)

/-- From any live pre-check state, the switched honest receiver is exactly the
common prefix followed by its decision-dependent continuation. -/
theorem real_run {W : Type} (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (st : State P) (K : P.Flight1) (keys : Receiver.flight1 st.T st.r = K)
    (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool) (s : Pending P) :
    Prod.fst <$> ((protocol P encS keyS κ {0}).host W).runFrom Z (real st K s) =
      (Breakpoint.runUntil ((machine st.T st.bind st.H K).host W) (stop (st.H.first K)) Z s >>=
        finish st.T st.bind st.H K (fun d f σ => pure (Tail.responseDecision st d f σ))) := by
  refine Breakpoint.factor ((protocol P encS keyS κ {0}).host W) ((machine st.T st.bind st.H K).host W) (real st K) (stop (st.H.first K)) (finish st.T st.bind st.H K (fun d f σ => pure (Tail.responseDecision st d f σ))) (host_before _ _ _ K _ _
    (real_before encS keyS κ st K keys)) (fun _ _ => rfl) ?_ Z s
  intro q next t l h
  rcases q with num | op | ⟨p,e⟩ <;> try cases h
  rcases p with ix | q <;> try cases h
  rcases l with ⟨d,f⟩
  obtain ⟨rfl,on,σ,hc,hd | hi⟩ := hit_shape _ d f q t h
  all_goals
    have hit : checkAtCall (real st K t) q = some (st.H.first K,f) := by
      first
      | rcases hd with ⟨rfl,hm⟩; simp [checkAtCall,eligibleCheck,real,on,hc,hm]
      | subst q; simp [checkAtCall,eligibleCheck,real,on,hc]
    obtain ⟨σ',hs,eq⟩ := Tail.pendingCheck encS keyS κ (real st K t) q e _ f hit next
    change t.choice = some σ' at hs
    obtain rfl := Option.some.inj (hc.symm.trans hs)
    simp only [finish,hc,ProbOracleComp.sample_pure,pure_bind]
    exact eq

end Native

section Ideal
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

theorem ideal_before (cfg : SimConfig P) (keyS : ProbComp P.KeyCoins)
    (st : SenderSim.Private P) (p : CutPort P) (s : Pending P)
    (early : stopPort (st.H.first st.first) p s = none) :
    ((SenderSim.flat keyS cfg).handle p).run (ideal st s) =
      Prod.map id (ideal st) <$> ((machine st.T st.G st.H st.first).handle p).run s := by
  rcases s with ⟨on,ch,mail⟩
  rcases p with ⟨i,x⟩ | q
  · fin_cases i <;> cases ch <;> cases x <;> rfl
  cases q with
  | main | first | bind | challenge => rfl
  | read i => fin_cases i <;> rfl
  | inject i m =>
    fin_cases i
    · cases on <;> cases ch <;> cases m <;> first | rfl | cases early
    · rfl
  | deliver i =>
    fin_cases i
    · rfl
    · cases on <;> cases ch <;> cases mail <;> first | rfl | (cases ‹Message P› <;> first | rfl | cases early)

/-- The actual ideal simulator, including all silent sessions, uses the same
prefix as the switched honest receiver. The ideal functionality selects its
branch only after the simulator has fixed both effective messages. -/
theorem ideal_run {W : Type} (cfg : SimConfig P) (keyS : ProbComp P.KeyCoins)
    (st : SenderSim.Private P) (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (s : Pending P) :
    Prod.fst <$> ((SenderSim.flat keyS cfg).host W).runFrom Z (ideal st s) =
      (Breakpoint.runUntil ((machine st.T st.G st.H st.first).host W) (stop (st.H.first st.first)) Z s >>=
        finish st.T st.G st.H st.first (fun d f σ => SenderSim.project σ <$> SenderSim.draw cfg st d f)) := by
  refine Breakpoint.factor ((SenderSim.flat keyS cfg).host W) ((machine st.T st.G st.H st.first).host W) (ideal st) (stop (st.H.first st.first)) (finish st.T st.G st.H st.first (fun d f σ => SenderSim.project σ <$> SenderSim.draw cfg st d f)) (host_before _ _ _ st.first _ _
    (ideal_before cfg keyS st)) (fun _ _ => rfl) ?_ Z s
  intro q next t l h
  rcases q with num | op | ⟨p,e⟩ <;> try cases h
  rcases p with ix | q <;> try cases h
  rcases l with ⟨d,f⟩
  obtain ⟨rfl,on,σ,hc,eligible⟩ := hit_shape _ d f q t h
  let base := (ideal st t).1
  have ph : base.phase = .checking (st.H.first st.first) := by simp [base,ideal,on]
  have F : (ideal st t).2 = SenderSim.Post.initialF σ := by simp [ideal,hc,SenderSim.Post.initialF]
  have hrun := SenderSim.Post.pending keyS cfg base σ (st.H.first st.first) f ph q e eligible next
  change (Prod.fst <$> ((SenderSim.flat keyS cfg).host W).runFrom _ (base,(ideal st t).2)) = _
  rw [F]
  refine hrun.trans ?_
  simp only [finish,hc,ProbOracleComp.sample_map,bind_map_left]
  rfl

end Ideal
end Prefix
namespace Breakpoint
def carry {J α σ τ L : Type} {E : J → Type} (φ : σ → τ) :
    Exit E α σ L → Exit E α τ L
  | .done x s => .done x (φ s)
  | .pending l q next s => .pending l q next (φ s)

theorem mapBefore {ι J α L : Type} {I : ι → Type} {E : J → Type}
    (A B : Machine I E) (φ : B.State → A.State) (mA : ℕ ⊕ J → A.State → Option L)
    (mB : ℕ ⊕ J → B.State → Option L) (mark : ∀ q s, mA q (φ s) = mB q s)
    (before : ∀ q s, mB q s = none → A.handler q (φ s) = Prod.map id φ <$> B.handler q s)
    (Z : ProbOracleComp E α) (s : B.State) :
    runUntil A mA Z (φ s) = carry φ <$> runUntil B mB Z s := by
  induction Z using OracleComp.induction generalizing s with
  | pure a => rfl
  | query_bind q next ih =>
    change runUntilWith _ _ (.liftBind q next) _ = _ <$> runUntilWith _ _ (.liftBind q next) _
    simp only [runUntilWith,mark]
    cases h : mB q s with
    | some l => rfl
    | none =>
      rw [before q s h,bind_map_left,map_bind]
      exact bind_congr fun x => ih x.1 x.2
end Breakpoint

namespace Prefix
def record {W β : Type} : Breakpoint.Exit (QPorts W (CutLend P) (CutReply P)) β (Pending P)
    (BitVec P.wb × P.Flight4) → Option P.Flight4 :=
  Breakpoint.exitValue (fun _ => none) (fun l => some l.2)

def cut (st : State P) (G : P.BindTable) (K : P.Flight1) (s : Pending P) :
    P.BindTable × CutRest P := (G,.inl (real st K s))

private theorem cut_mark {W : Type} (st : State P) (G : P.BindTable) (K : P.Flight1)
    (s : Pending P) (q) : firstCall (W := W) q (cut st G K s) = stop (st.H.first K) q s := by
  rcases q with n | op | ⟨i | q,e⟩ <;> try rfl
  rcases s with ⟨on,ch,mail⟩
  cases q with
  | deliver i => fin_cases i <;> cases on <;> cases ch <;> cases mail <;> first | rfl | (cases ‹Message P› <;> rfl)
  | inject i m => fin_cases i <;> cases on <;> cases ch <;> cases m <;> rfl
  | _ => rfl

private theorem cut_before (st : State P) (G : P.BindTable) (K : P.Flight1)
    (p : CutPort P) (s : Pending P) (early : stopPort (st.H.first K) p s = none) :
    ((cutMachine st (some K)).handle p).run (cut st G K s) =
      Prod.map id (cut st G K) <$> ((machine st.T G st.H K).handle p).run s := by
  rcases s with ⟨on,ch,mail⟩
  rcases p with ⟨i,x⟩ | q
  · fin_cases i <;> cases x <;> cases on <;> cases ch <;> rfl
  cases q with
  | main | first | bind | challenge => rfl
  | read i => fin_cases i <;> rfl
  | inject i m => fin_cases i <;> cases on <;> cases ch <;> cases m <;> first | rfl | cases early
  | deliver i =>
    fin_cases i <;> cases on <;> cases ch <;> cases mail <;> first | rfl | (cases ‹Message P› <;> first | rfl | cases early)

theorem record_law {W β Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (T : P.Table) (H : Hashes P) (G : P.BindTable) (r : RecvCoins P) (s : SendCoins P)
    (K : P.Flight1) (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) β)
    (ψ : DeviceState (Wires.card (W ⊕ Empty)) Ref Unit) :
    Breakpoint.observe (closedHandler (W ⊕ Empty))
      (Breakpoint.runUntil ((machine T G H K).host W) (stop (H.first K)) Z {}) ψ record =
      responseLaw (initialRest T H r s) (some K) Z ψ G := by
  let st := initialRest T H r s
  have map := Breakpoint.mapBefore ((cutMachine st (some K)).host W) ((machine T G H K).host W)
    (cut st G K) firstCall (stop (H.first K)) (fun q t => cut_mark st G K t q)
    (host_before T G H K _ _ (cut_before st G K)) Z {}
  refine Eq.trans ?_ (firstResponseLaw st (some K) G Z ψ)
  change _ = Breakpoint.observe _ (Breakpoint.runUntil ((cutMachine st (some K)).host W)
    firstCall Z (cut st G K {})) ψ _
  rw [map]
  simp only [Breakpoint.observe,ProbOracleComp.runWith_map,PMF.map_comp]
  apply congrArg (fun f => PMF.map f _)
  funext x
  rcases x with ⟨e,state⟩
  cases e <;> rfl

end Prefix
end QromOT.BatchOT.FS
