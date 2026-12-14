import QromOT.Security.FiatShamir.FSIdealFlat

/-! # The ideal execution after the response

The first delivered payload determines the ideal OT output. The simulator's
current inbox may later change, so the proof retains the first payload separately.
This bookkeeping belongs only to the comparison of the two native machines. -/
noncomputable section
namespace QromOT.BatchOT.FS.SenderSim
open QromOT.BatchOTq Cslib Cslib.Quantum CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
variable {P : Params}

namespace Post

structure History (P : Params) where
  inbox : Option (Message P)
  delivered : Option P.Flight6

def tick (s : History P) : History P :=
  match s.delivered,s.inbox with
  | none,some (.payload Y) => {s with delivered := some Y}
  | _,_ => s

def cursor (σ : P.Choice) (a : Answer P) (s : History P) : Tail.Cursor P :=
  ⟨s.inbox, s.delivered.bind (fun Y => ((project σ a).2 Y).map OTOutput.delivered)⟩

def saved (base : Private P) (a : Answer P) := (record base a).2.fromReceiver

def initialF (σ : P.Choice) : BatchState P := {receiverChoice := some σ}

def joint (base : Private P) (a : Answer P) (σ : P.Choice) (s : History P) : Joint P :=
  let state := {base with fromReceiver := saved base a, fromSender := s.inbox}
  match a,s.delivered with
  | none,_ => ({state with phase := .done},{initialF σ with aborted := true})
  | some (_,messages),none => ({state with phase := .waiting messages},initialF σ)
  | some (_,messages),some Y =>
    ({state with phase := .done},{initialF σ with senderMsgs := some (messages Y), delivered := true})

def fallback (a : Answer P) : Option (OTOutput P.Output) :=
  if a.isNone then some .aborted else none

def historyNet (base : Private P) (a : Answer P) : (q : Query P) → History P →
    ProbOracleComp (QPorts (Empty ⊕ lend P q) (fun _ : Empty => Empty) OracleSpec.empty)
      (Option (Message P) × History P)
  | .deliver i,s => pure (none,if i = 1 then tick s else s)
  | .inject i m,s => pure (none,if i = 0 then tick {s with inbox := some m} else s)
  | .read i,s => pure (if i = 0 then s.inbox else saved base a,s)
  | .main,s => Tail.oracleGate (mainFun P base.T) s
  | .bind,s => Tail.oracleGate (bindFun P base.G) s
  | .first,s => Tail.oracleGate (onBits (fun K => bitVecEquiv P.wb (base.H.first K))) s
  | .challenge,s => Tail.oracleGate (onBits (fun x : Digests P => code P.Seed (base.H.challenge x))) s

def history (s : History P) (base : Private P) (a : Answer P) (σ : P.Choice) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty (CutLend P) (CutReply P) where
  State := History P
  init := pure s
  handle
    | .inl (i,x) => fun h => pure (match i,x with
        | 1,.query => (cursor σ a h).result.orElse (fun _ => fallback a) | _,_ => none,h)
    | .inr q => historyNet base a q

private theorem tick_cursor (a : Answer P) (σ : P.Choice) (s : History P) :
    Tail.deliver (project σ a).2 (cursor σ a s) = cursor σ a (tick s) := by
  rcases s with ⟨m,Y⟩
  cases a <;> cases Y <;> cases m <;> first | rfl | (cases ‹Message P› <;> rfl)

abbrev tail (base : Private P) (a : Answer P) (σ : P.Choice) (s : History P) :=
  Tail.machine base.T base.G base.H (saved base a) (fallback a) (project σ a).2 (cursor σ a s)

private theorem tail_call (base : Private P) (a : Answer P) (σ : P.Choice) (s h : History P) (p : CutPort P) :
    ((tail base a σ s).handle p).run (cursor σ a h) =
      Prod.map id (cursor σ a) <$> ((history s base a σ).handle p).run h := by
  rcases p with ⟨i,x⟩ | q
  · fin_cases i <;> cases x <;> rfl
  cases q with
  | deliver i =>
    fin_cases i
    · rfl
    · exact congrArg (fun h => pure (none,h)) (tick_cursor a σ h)
  | inject i m =>
    fin_cases i
    · exact congrArg (fun h => pure (none,h)) (tick_cursor a σ {h with inbox := some m})
    · rfl
  | read i => fin_cases i <;> rfl
  | main | bind | first | challenge => rfl

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

private theorem flat_call (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (base : Private P)
    (a : Answer P) (σ : P.Choice) (s h : History P) (p : CutPort P) :
    ((flat keyS cfg).handle p).run (joint base a σ h) =
      Prod.map id (joint base a σ) <$> ((history s base a σ).handle p).run h := by
  rcases h with ⟨mail,Y⟩
  rcases p with ⟨i,x⟩ | q
  · fin_cases i <;> cases x <;> cases a <;> cases Y <;> rfl
  cases q with
  | read i => fin_cases i <;> cases a <;> cases Y <;> rfl
  | inject i m => fin_cases i <;> cases a <;> cases Y <;> cases m <;> rfl
  | deliver i =>
    fin_cases i <;> cases a <;> cases Y <;> cases mail <;> first | rfl | (cases ‹Message P› <;> rfl)
  | main | bind | first | challenge => cases a <;> cases Y <;> rfl

private theorem hosted {J : Type} {L E : J → Type} {W β : Type}
    (A B : QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty L E)
    (map : B.State → A.State) (calls : ∀ p t, (A.handle p).run (map t) =
      Prod.map id map <$> (B.handle p).run t)
    (Z : ProbOracleComp (QPorts W L E) β) (s : B.State) :
    (A.host W).runFrom Z (map s) = Prod.map id map <$> (B.host W).runFrom Z s := by
  apply Machine.runFrom_map_state (A.host W) (B.host W) map _ Z s
  intro q t
  rcases q with op | ⟨p,e⟩
  · erw [QMachine.host_handle_inl,QMachine.host_handle_inl,Functor.map_map]
    rfl
  · erw [QMachine.host_handle_inr,QMachine.host_handle_inr,calls,ProbOracleComp.simulate_map]

/-- Joint ideal execution and selected decoder have identical complete
post-check programs under arbitrary scheduling and coherent queries. -/
theorem continuation {W β : Type} (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (base : Private P) (a : Answer P) (σ : P.Choice) (s : History P)
    (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) β) :
    Prod.fst <$> ((flat keyS cfg).host W).runFrom Z (joint base a σ s) =
      Prod.fst <$> ((tail base a σ s).host W).runFrom Z (cursor σ a s) := by
  have h := hosted (flat keyS cfg) (history s base a σ) (joint base a σ)
    (fun p h => flat_call keyS cfg base a σ s h p) Z s
  have k := hosted (tail base a σ s) (history s base a σ) (cursor σ a)
    (fun p h => tail_call base a σ s h p) Z s
  erw [h,k,Functor.map_map,Functor.map_map]
  rfl

/-- The simulator's actual accept or reject reply resumes the decoder used in
the quantitative correction bound. The receiver's choice enters the projection
only after the simulator has fixed its answer. -/
theorem afterDraw {W β : Type} (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (base : Private P) (σ : P.Choice) (f : P.Flight4) (a : Answer P)
    (next : Option (Message P) → ProbOracleComp (QPorts W (CutLend P) (CutReply P)) β) :
    let s := {base with fromSender := some (.response f)}
    let F := if a.isNone then (backdoorStep .abort (initialF σ)).2 else initialF σ
    let r := record s a
    (Prod.fst <$> ((flat keyS cfg).host W).runFrom (next r.1) (r.2,F)) =
      Tail.afterCheck base.T base.G base.H base.fromReceiver f (project σ a) next := by
  cases a with
  | none => exact continuation keyS cfg base none σ ⟨some (.response f),none⟩ (next none)
  | some a =>
    obtain ⟨v,msgs⟩ := a
    exact continuation keyS cfg base (some (v,msgs)) σ ⟨some (.response f),none⟩ (next (some (.correction v)))

def atResponse (base : Private P) (f : P.Flight4) (σ : P.Choice) (a : Answer P) :
    Option (Message P) × Joint P :=
  let r := record {base with fromSender := some (.response f)} a
  (r.1,(r.2,if a.isNone then (backdoorStep .abort (initialF σ)).2 else initialF σ))

omit [Nonempty P.Table] [Nonempty P.Seed] in
private theorem responseLaw (cfg : SimConfig P) (base : Private P) (d : BitVec P.wb)
    (σ : P.Choice) (f : P.Flight4) (phase : base.phase = .checking d) :
    (Equiv.prodAssoc _ _ _ <$> evalRecv cfg {base with fromSender := some (.response f)}
        (initialF σ) (.response f)) = atResponse base f σ <$> draw cfg base d f := by
  rcases base with ⟨T,G,H,K,k,ph,inbox,reply⟩
  cases phase
  simp only [evalRecv,initialF,Option.isSome_some,ite_true,map_bind,map_pure]
  rw [← bind_pure_comp]
  rfl

/-- At an eligible call the native joint machine samples its answer once,
then runs the exact selected-decoder continuation on the same quantum state. -/
theorem pending {W β : Type} (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (base : Private P) (σ : P.Choice) (d : BitVec P.wb) (f : P.Flight4)
    (phase : base.phase = .checking d) (q : Query P) (e : lend P q ↪ W)
    (eligible : (q = .deliver 1 ∧ base.fromSender = some (.response f)) ∨ q = .inject 0 (.response f))
    (next : Option (Message P) → ProbOracleComp (QPorts W (CutLend P) (CutReply P)) β) :
    (Prod.fst <$> ((flat keyS cfg).host W).runFrom (.liftBind (.inr (.inr ⟨.inr q,e⟩)) next) (base,initialF σ)) =
      (ProbOracleComp.sample (draw cfg base d f) >>= fun a =>
        Tail.afterCheck base.T base.G base.H base.fromReceiver f (project σ a) next) := by
  have act : ((flat keyS cfg).handle (.inr q)).run (base,initialF σ) =
      ProbOracleComp.sample (atResponse base f σ <$> draw cfg base d f) := by
    rcases eligible with ⟨rfl,h⟩ | rfl
    · rcases base with ⟨T,G,H,K,k,ph,inbox,reply⟩
      cases phase
      cases h
      exact congrArg (ProbOracleComp.sample (spec := ClosedPorts (Empty ⊕ Empty))) (responseLaw cfg ⟨T,G,H,K,k,.checking d,some (.response f),reply⟩ d σ f rfl)
    · exact congrArg (ProbOracleComp.sample (spec := ClosedPorts (Empty ⊕ Empty))) (responseLaw cfg base d σ f phase)
  change Prod.fst <$> ((((flat keyS cfg).host W).handle (.inr ⟨.inr q,e⟩)).run _ >>= _) = _
  erw [QMachine.host_handle_inr,act,ProbOracleComp.simulate_sample,ProbOracleComp.sample_map,bind_map_left,map_bind]
  apply bind_congr
  intro a
  exact afterDraw keyS cfg base σ f a next

end Post
end QromOT.BatchOT.FS.SenderSim
