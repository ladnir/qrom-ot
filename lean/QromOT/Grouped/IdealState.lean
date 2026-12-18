module

public import QromOT.Grouped.Simulator
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
public import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-! # The ideal controller's typed calls and their state transitions -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Sim

open Cslib Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq Encoding

variable {P : Params} {S : Shape P} {Sid : Type} [DecidableEq Sid]
  {α β : Type} (sid : Sid)

abbrev World (S : Shape P) (Sid : Type) := BatchState P × State Sid S.Value

def dispatch (C : Finset (Fin 2)) (q : Net S) (w : World S Sid) : Answer P × World S Sid :=
  match q with
  | .inl (i,x) =>
    let (r,b) := if i ∈ C then inputStep i x w.1 else (none,w.1)
    (.inl r,b,w.2)
  | .inr (.inl a) =>
    let (r,b) := backdoorStep a w.1
    (.inr (.inl r),b,w.2)
  | .inr (.inr ws) =>
    let (ok,g) := w.2.program (.component (⟨sid,none⟩ : Position Sid 2)) ws
    (.inr (.inr ok),w.1,g)

def interpret (C : Finset (Fin 2)) (q : S.Address ⊕ Net S) (w : World S Sid) :
    PMF ((S.Value ⊕ₒ netSpec (Net S) (Answer P)) q × World S Sid) :=
  match q with
  | .inl x => PMF.pure (localTable sid w.2 x,w)
  | .inr a => PMF.pure (dispatch sid C a w)

def Executes (C : Finset (Fin 2)) (w : World S Sid) (p : Code S α) (a : α) (w' : World S Sid) :=
  ProbOracleComp.runWith (interpret sid C) p w = PMF.pure (a,w')

variable {sid} {C : Finset (Fin 2)} {w w' w'' : World S Sid}

theorem Executes.bind {p : Code S α} {k : α → Code S β} {a : α} {b : β}
    (h : Executes sid C w p a w') (h' : Executes sid C w' (k a) b w'') :
    Executes sid C w (p >>= k) b w'' := by
  unfold Executes at *
  rw [ProbOracleComp.runWith_bind,h,PMF.pure_bind]
  exact h'

theorem done (a : α) : Executes sid C w (pure a) a w := by simp [Executes]

theorem reads {p : S.Code α} {a : α} (h : Reads.Returns (localTable sid w.2) p a) :
    Executes sid C w (read p) a w := by
  unfold Executes read
  rw [ProbOracleComp.runWith_simulate]
  have hs := ProbOracleComp.runWith_map_state_of_invariant Reads.lookup
    (fun q => ProbOracleComp.runWith (interpret sid C) (ProbOracleComp.query (spec := S.Value ⊕ₒ netSpec (Net S) (Answer P)) (.inl q)))
    (fun _ => w) (fun t => t = localTable sid w.2)
    (by rintro q t rfl y u hu; simp [Reads.lookup] at hu; exact hu.2)
    (by rintro q t rfl; simp [Reads.lookup,interpret]) p _ rfl
  unfold Reads.Returns at h
  rw [h,PMF.pure_map] at hs
  exact hs.symm

theorem request (a : Net S) :
    Executes sid C w (ask a) (dispatch sid C a w).1 (dispatch sid C a w).2 := by
  simp [Executes,ask,interpret]

theorem ready :
    Executes sid C w status (w.1.senderMsgs.isSome,w.1.receiverChoice.isSome) w := by
  unfold status
  exact (request _).bind (done _)

theorem release (q : OTBackdoor) :
    Executes sid C w (signal q) () ((backdoorStep q w.1).2,w.2) := by
  unfold signal
  exact (request _).bind (done _)

theorem program (ws : Writes S.Value) :
    Executes sid C w (submit ws) ()
      (w.1,(w.2.program (.component (⟨sid,none⟩ : Position Sid 2)) ws).2) := by
  unfold submit
  exact (request _).bind (done _)

variable (g : State Sid S.Value) (M : P.Pairs) (σ : P.Choice)

theorem receive_result :
    Executes sid {1} (({senderMsgs := some M} : BatchState P),g)
      (selected σ) (select M σ)
      ({senderMsgs := some M, receiverChoice := some σ, delivered := true},g) := by
  unfold selected
  exact (request _).bind ((release _).bind ((request _).bind (done _)))

theorem send_result :
    Executes sid {0} (({receiverChoice := some σ} : BatchState P),g)
      (send M) ()
      ({senderMsgs := some M, receiverChoice := some σ, delivered := true},g) := by
  unfold send
  exact (request _).bind (release _)

end QromOT.BatchOT.Grouped.Shape.Sim
