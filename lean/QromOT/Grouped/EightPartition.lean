import QromOT.Grouped.EightShared
import QromOT.Grouped.PadComparison

/-! # Splitting a run on its final classical record -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Grouped.Eight.Protocol
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1400000
variable {S : Suite}

variable {Sid W Ref X α β γ Ω : Type} [DecidableEq Sid]
    (E : S.Encoding Sid) (sid : Sid) (v : X → S.Book) (a : Action S X)

def terminal (finish : α → X → β) :
    E.CallerProgram W α → X → GlobalState S Sid → ProbOracleComp (ClosedPorts W) β
  | .pure y,x,_ => pure (finish y x)
  | .liftBind (.inl n) next,x,g =>
    .liftBind (.inl n) fun r => terminal finish (next r) x g
  | .liftBind (.inr (.inl op)) next,x,g =>
    .liftBind (.inr (.inl op)) fun r => terminal finish (next r) x g
  | .liftBind (.inr (.inr ⟨.inl i,_⟩)) next,x,g =>
    terminal finish (next (a i x).1) (a i x).2 g
  | .liftBind (.inr (.inr ⟨.inr (_, .eval),e⟩)) next,x,g =>
    .liftBind (.inr (.inl (E.gate sid W e (v x) g))) fun _ =>
      terminal finish (next ()) x g
  | .liftBind (.inr (.inr ⟨.inr (c, .program ws),_⟩)) next,x,g =>
    terminal finish (next (g.program c ws).1) x (g.program c ws).2

theorem terminal_map (finish : α → X → β) (f : β → γ) (Y : E.CallerProgram W α)
    (x : X) (g : GlobalState S Sid) :
    (f <$> E.terminal sid v a finish Y x g) =
      E.terminal sid v a (fun y s => f (finish y s)) Y x g := by
  induction Y using OracleComp.induction generalizing x g with
  | pure => rfl
  | query_bind q next ih =>
    change (f <$> E.terminal _ _ _ _ (.liftBind q next) x g) =
      E.terminal _ _ _ _ (.liftBind q next) x g
    rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rw [terminal,terminal]
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun y => ih y _ _)
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun y => ih y _ _)
    · exact ih _ _ _
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun _ => ih () _ _)
    · exact ih _ _ _

theorem forget (Y : E.CallerProgram W α) (x : X) (g : GlobalState S Sid) :
    E.terminal sid v a (fun y _ => y) Y x g = E.compile sid v a Y x g := by
  unfold compile
  induction Y using OracleComp.induction generalizing x g with
  | pure => rfl
  | query_bind q next ih =>
    change E.terminal _ _ _ _ (.liftBind q next) x g =
      E.compileWith _ _ _ _ (.liftBind q next) x g
    rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rw [terminal,compileWith]
    · exact congrArg _ (funext fun y => ih y _ _)
    · exact congrArg _ (funext fun y => ih y _ _)
    · exact ih _ _ _
    · exact congrArg _ (funext fun _ => ih () _ _)
    · exact ih _ _ _

variable [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Y : E.CallerProgram W Bool) (x : X) (g : GlobalState S Sid) (ρ : Device W Ref)

theorem terminal_law (f : Bool × X → β) :
    (closed (E.terminal sid v a Prod.mk Y x g) ρ).map f =
    closed (E.terminal sid v a (fun y s => f (y,s)) Y x g) ρ := by
  rw [← terminal_map E sid v a Prod.mk f]
  simp only [closed,ProbOracleComp.runWith_map,PMF.map_comp]
  rfl

variable [DecidableEq Ω] (key : X → Ω)

def piece (j : Ω) := closed
  (E.terminal sid v a (fun y s => if key s = j then y else false) Y x g) ρ

theorem partition [Fintype Ω] :
    (closed (E.compile sid v a Y x g) ρ true).toReal =
      ∑ j, (E.piece sid v a Y x g ρ key j true).toReal := by
  let p := closed (E.terminal sid v a Prod.mk Y x g) ρ
  have law (f : Bool × X → Bool) := terminal_law E sid v a Y x g ρ f
  rw [← forget,← law Prod.fst]
  refine (PadSwap.split_pmf p (fun s => key s.2) (fun s => PMF.pure s.1)).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold piece
  rw [← law (fun s => if key s.2 = j then s.1 else false)]
  simp only [PMF.map,Function.comp_def,apply_ite PMF.pure]
  rfl

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding

/-! # A filtered summand depends only on transcripts that can still contribute -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Grouped.Eight.Protocol
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 300000
variable {S : Suite}

variable {Sid W Ref X Ω : Type} [DecidableEq Sid] [DecidableEq Ω]
  (E : S.Encoding Sid) (sid : Sid)
  (v w : X → S.Book) (a b : Action S X)
  (key : X → Ω) (j : Ω) (active : X → Prop)
  (accept : ∀ x, key x = j → active x)
  (back : ∀ i x, active (a i x).2 → active x)
  [Wires W] [Fintype Ref] [DecidableEq Ref]
  (Y : E.CallerProgram W Bool) (x : X) (g : GlobalState S Sid) (ρ : Device W Ref)

include accept back in
theorem inactive (hx : ¬active x) :
    E.piece sid v a Y x g ρ key j = PMF.pure false := by
  change Honest.observe (closedHandler W) (E.terminal sid v a (fun y s => if key s = j then y else false) Y x g) ρ = _
  induction Y using OracleComp.induction generalizing x g ρ with
  | pure y =>
    have h : key x ≠ j := fun e => hx (accept _ e)
    change Honest.observe (closedHandler W) (pure (if key x = j then y else false)) ρ = _
    simp [Honest.observe,h]
  | query_bind q next ih =>
    change Honest.observe (closedHandler W) (E.terminal sid _ _ _ (.liftBind q next) x g) ρ = _
    rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rw [terminal]
    · rw [Honest.obs_draw]
      exact (congrArg _ (funext fun r => ih r x g ρ hx)).trans (PMF.bind_const ..)
    · rw [Honest.obs_step]
      refine Eq.trans ?_ (PMF.bind_const (closedHandler W (.inl op) ρ) _)
      exact congrArg _ (funext fun r => ih r.1 x g r.2 hx)
    · exact ih _ _ _ _ (fun ha => hx (back i x ha))
    · rw [Honest.obs_step]
      refine Eq.trans ?_ (PMF.bind_const (closedHandler W (.inl (E.gate sid W e (v x) g)) ρ) _)
      exact congrArg _ (funext fun r => ih () x g r.2 hx)
    · exact ih _ _ _ _ hx

include accept back in
theorem piece_congr (tables : ∀ x, active x → v x = w x)
    (state : ∀ i x, (a i x).2 = (b i x).2)
    (reply : ∀ i x, active (a i x).2 → (a i x).1 = (b i x).1) :
    E.piece sid v a Y x g ρ key j = E.piece sid w b Y x g ρ key j := by
  have back' (i x) (h : active (b i x).2) : active x := back i x (by rw [state]; exact h)
  change Honest.observe (closedHandler W) (E.terminal sid v a (fun y s => if key s = j then y else false) Y x g) ρ =
    Honest.observe (closedHandler W) (E.terminal sid w b (fun y s => if key s = j then y else false) Y x g) ρ
  induction Y using OracleComp.induction generalizing x g ρ with
  | pure => rfl
  | query_bind q next ih =>
    by_cases hx : active x
    · change Honest.observe (closedHandler W) (E.terminal sid _ _ _ (.liftBind q next) x g) ρ =
        Honest.observe (closedHandler W) (E.terminal sid _ _ _ (.liftBind q next) x g) ρ
      rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rw [terminal,terminal]
      · rw [Honest.obs_draw,Honest.obs_draw]
        exact congrArg _ (funext fun r => ih r _ _ _)
      · rw [Honest.obs_step,Honest.obs_step]
        exact congrArg _ (funext fun r => ih r.1 _ _ r.2)
      · by_cases hh : active (a i x).2
        · rw [reply i x hh,state]
          exact ih _ _ _ _
        · refine (inactive E sid v a key j active accept back _ _ _ _ hh).trans ?_
          exact (inactive E sid w b key j active accept back' _ _ _ _ (by rw [← state]; exact hh)).symm
      · rw [Honest.obs_step,Honest.obs_step,tables _ hx]
        exact congrArg _ (funext fun r => ih () _ _ r.2)
      · exact ih _ _ _ _
    · exact (inactive E sid v a key j active accept back _ _ _ _ hx).trans
        (inactive E sid w b key j active accept back' _ _ _ _ hx).symm

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding

/-! # Irreversible decisions in a receiver transcript -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Grouped.Eight.Protocol
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1400000
variable {S : Suite}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype


def keyOf (x : Log S) : Option S.KeysMsg := match x.stage with
  | .initial _ => none
  | .replied k _ | .finished k _ _ => some k

def lastOf (x : Log S) : Option (S.InputPairs × Correction S.n) := match x.stage with
  | .finished _ M u => some (M,u)
  | _ => none

structure Progress (x y : Log S) : Prop where
  keys : keyOf x = none ∨ keyOf x = keyOf y
  last : lastOf x = none ∨ lastOf x = lastOf y

theorem progresses (f : Strategy S) (i : _) (x : Log S) :
    Progress x (action f i x).2 := by
  rcases x with ⟨a,v⟩
  have stay (y : Option S.Message) : Progress (⟨a,v⟩ : Log S) ⟨a,y⟩ :=
    ⟨.inr rfl,.inr rfl⟩
  have ht (y : Option S.Message) : Progress (⟨a,v⟩ : Log S) (tick f ⟨a,y⟩).2 := by
    cases a with
    | initial => exact ⟨.inl rfl,.inl rfl⟩
    | replied k p =>
      refine ⟨.inr ?_,.inl rfl⟩
      cases p <;> rcases y with _|(_|_|_|_) <;> rfl
    | finished => exact stay _
  rcases i with ⟨j,u⟩|⟨_,_⟩|q
  · fin_cases j <;> cases u <;> try exact stay _
    cases a with
    | initial => exact ⟨.inl rfl,.inl rfl⟩
    | replied k p => cases p <;> exact ⟨.inr rfl,.inl rfl⟩
    | finished => exact stay _
  · exact stay _
  · cases q with
    | read => exact stay _
    | inject j z => fin_cases j <;> first | exact stay _ | exact ht (some z)
    | deliver j => fin_cases j <;> first | exact stay _ | exact ht v

theorem tick_eq (f f' : Strategy S) (x : Log S)
    (ho : outbox f (tick f x).2.stage = outbox f' (tick f x).2.stage) :
    tick f x = tick f' x := by
  rcases x with ⟨a,v⟩
  cases a with
  | finished => rfl
  | initial p => rcases v with _|(_|_|_|_) <;> first | rfl | exact congrArg (fun z => (z,_)) ho
  | replied k p => cases p <;> rcases v with _|(_|_|_|_) <;> first | rfl | exact congrArg (fun z => (z,_)) ho

theorem step_eq (f f' : Strategy S) (i : _) (x : Log S)
    (ho : outbox f (action f i x).2.stage = outbox f' (action f i x).2.stage) :
    action f i x = action f' i x := by
  rcases i with ⟨_,_⟩|⟨_,_⟩|q
  · rfl
  · rfl
  · suffices network f q x = network f' q x by simp only [action,this]
    cases q with
    | read j =>
      change outbox f x.stage = outbox f' x.stage at ho
      simp only [network,ho]
    | inject j z => fin_cases j <;> first | rfl | exact tick_eq f f' _ ho
    | deliver j => fin_cases j <;> first | rfl | exact tick_eq f f' _ ho

theorem step_state (f f' : Strategy S) (i : _) (x : Log S) :
    (action f i x).2 = (action f' i x).2 := by
  have ht (y : Log S) : (tick f y).2 = (tick f' y).2 := by
    rcases y with ⟨a,v⟩
    cases a with
    | finished => rfl
    | initial p => rcases v with _|(_|_|_|_) <;> rfl
    | replied k p => cases p <;> rcases v with _|(_|_|_|_) <;> rfl
  rcases i with ⟨_,_⟩|⟨_,_⟩|q
  · rfl
  · rfl
  · cases q with
    | read => rfl
    | inject j z => fin_cases j <;> first | rfl | exact ht _
    | deliver j => fin_cases j <;> first | rfl | exact ht _

end Transcript
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding

/-! # Localizing a distinguishing probability to a classical decision -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Grouped.Eight.Protocol
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1400000
variable {S : Suite}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)


def score (v : Log S → S.Book) (f : Strategy S) : ℝ :=
  (closed (E.compile sid v (action f) Y {} g) ρ true).toReal

variable {Ω : Type} [DecidableEq Ω] (track : Log S → Option Ω)

def part (j : Option Ω) (v : Log S → S.Book) (f : Strategy S) : ℝ :=
  (E.piece sid v (action f) Y {} g ρ track j true).toReal

theorem score_sum [Fintype Ω] (v : Log S → S.Book) (f : Strategy S) :
    score sid E Y ρ g v f = ∑ j, part sid E Y ρ g track j v f :=
  E.partition sid v (action f) Y {} g ρ track

theorem part_eq (mon : ∀ x y, Progress x y → track x = none ∨ track x = track y)
    {j : Option Ω} {v w : Log S → S.Book} {f f' : Strategy S}
    (ht : ∀ x, track x = none ∨ track x = j → v x = w x)
    (ho : ∀ x, track x = none ∨ track x = j → outbox f x.stage = outbox f' x.stage) :
    part sid E Y ρ g track j v f = part sid E Y ρ g track j w f' := by
  have back (i x) (h : track (action f i x).2 = none ∨ track (action f i x).2 = j) :
      track x = none ∨ track x = j := by
    rcases mon x _ (progresses f i x) with h'|h'
    · exact .inl h'
    · rw [h']; exact h
  unfold part
  rw [piece_congr E sid v w (action f) (action f') track j
    (fun x => track x = none ∨ track x = j) (fun _ h => .inr h) back Y {} g ρ ht
    (step_state f f') (fun i x h => congrArg Prod.fst (step_eq _ _ _ _ (ho _ h)))]

theorem key_eq {j : Option S.KeysMsg} {T : S.Book} {V V' : S.KeysMsg → S.Book}
    {D D' : S.KeysMsg → S.InputPairs → Correction S.n → S.Book} {f f' : Strategy S}
    (h : ∀ k, some k = j → V k = V' k ∧ D k = D' k ∧ f.first k = f'.first k ∧ f.last k = f'.last k) :
    part sid E Y ρ g keyOf j (view T V D) f =
      part sid E Y ρ g keyOf j (view T V' D') f' := by
  apply part_eq sid E Y ρ g _ (fun _ _ hp => hp.keys)
  · rintro ⟨a,b⟩ hx
    cases a with
    | initial => rfl
    | replied k _ => exact (h k (hx.resolve_left (by simp [keyOf]))).1
    | finished k M u => exact congrFun (congrFun (h k (hx.resolve_left (by simp [keyOf]))).2.1 M) u
  · rintro ⟨a,b⟩ hx
    cases a with
    | initial => rfl
    | replied k _ => simp only [outbox,(h k (hx.resolve_left (by simp [keyOf]))).2.2.1]
    | finished k M u => simp only [outbox,(h k (hx.resolve_left (by simp [keyOf]))).2.2.2]

theorem switch_eq {j : Option S.KeysMsg} {T : S.Book} {V V' : S.KeysMsg → S.Book}
    {f f' : Strategy S}
    (h : ∀ k, some k = j → V k = V' k ∧ f.first k = f'.first k ∧ f.last k = f'.last k) :
    part sid E Y ρ g keyOf j (switch T V) f =
      part sid E Y ρ g keyOf j (switch T V') f' :=
  key_eq sid E Y ρ g fun k hk => ⟨(h k hk).1,by rw [(h k hk).1],(h k hk).2⟩

theorem constant (T : S.Book) : (fun _ : Log S => T) = switch T (fun _ => T) := by
  funext x
  rcases x with ⟨_|_|_,_⟩ <;> rfl

end Transcript
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
