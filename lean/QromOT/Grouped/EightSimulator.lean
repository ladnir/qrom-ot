import QromOT.Grouped.EightExecution
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-! # Typed simulator programs and the authenticated ideal ports -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open QromOT.BatchOT.Grouped.Eight.Protocol

namespace Sim
variable (S : Suite)

abbrev Net := RoutedNetQ 2 S.Request (Back S)
abbrev Answer (S : Suite) := RoutedNetR S.Result Reply
abbrev Code := ProbOracleComp (S.Value ⊕ₒ netSpec (Net S) (Answer S))
variable {S}

def read {α : Type} (p : S.Code α) : Code S α :=
  ProbOracleComp.simulate (fun x => ProbOracleComp.query (.inl x)) p

def ask (q : Net S) : Code S (Answer S) :=
  ProbOracleComp.query (spec := S.Value ⊕ₒ netSpec (Net S) (Answer S)) (.inr q)

def status : Code S (Bool × Bool) := do
  match ← ask (S := S) (.inr (.inl .query)) with
  | .inr (.inl (.status st)) => return (st.senderReady,st.receiverReady)
  | _ => return (false,false)

def signal (q : OTBackdoor) : Code S Unit := do
  let _ ← ask (S := S) (.inr (.inl q))
  return ()

def submit (w : Writes S.Value) : Code S Unit := do
  let _ ← ask (S := S) (.inr (.inr w))
  return ()

def selected (σ : (Bits S.n)) : Code S (Fin S.n → Msg) := do
  let _ ← ask (S := S) (.inl (1,.choose σ))
  let _ ← signal (S := S) .deliver
  match ← ask (S := S) (.inl (1,.query)) with
  | .inl (some (.delivered x)) => return x
  | _ => return 0

def send (m : S.InputPairs) : Code S Unit := do
  let _ ← ask (S := S) (.inl (0,.send m))
  signal .deliver

end Sim

namespace Encoding
open Sim
variable {S : Suite} {Sid : Type}
  (E : S.Encoding Sid) (sid : Sid) (C : Finset (Fin 2))

abbrev SimWire := E.Scratch ⊕ Empty
abbrev SimPorts := QPorts E.SimWire
  (Sum.elim (Sum.elim (LP S) (BackL S 0))
    (Inside (access (held sid 2) Position.party C) (E.setupL 0)))
  (netSpec (Net S) (Sim.Answer S) ⊕ₒ
    Inside (access (held sid 2) Position.party C) (setupR S))



def publicRead (x : S.Address) : ProbOracleComp (E.SimPorts sid C) (S.Value x) := do
  let w := E.address.width + E.width
  let a := Fin.append (E.address.enc (sid,x)) (0 : Fin E.width → Bool)
  let _ ← ProbOracleComp.query (spec := E.SimPorts sid C)
    (.inl ⟨w,Function.Embedding.inl,.unitary (OracleLayout.xorConstGate a)⟩)
  let _ ← ProbOracleComp.query (spec := E.SimPorts sid C)
    (.inr ⟨.inr (⟨.adversary,trivial⟩,.eval), Function.Embedding.inl⟩)
  let y ← ProbOracleComp.query (spec := E.SimPorts sid C)
    (.inl ⟨w,Function.Embedding.inl,.measure⟩)
  let _ ← ProbOracleComp.query (spec := E.SimPorts sid C)
    (.inl ⟨w,Function.Embedding.inl,.unitary (OracleLayout.xorConstGate y)⟩)
  return E.decode x (fun j => y (Fin.natAdd E.address.width j))

def physical : (q : S.Address ⊕ Net S) → ProbOracleComp (E.SimPorts sid C)
    ((S.Value ⊕ₒ netSpec (Net S) (Sim.Answer S)) q)
  | .inl x => E.publicRead sid C x
  | .inr (.inl p) => ProbOracleComp.query (spec := E.SimPorts sid C) (.inr ⟨.inl (.inl p),(Function.Embedding.ofIsEmpty : Empty ↪ E.SimWire)⟩)
  | .inr (.inr (.inl q)) => ProbOracleComp.query (spec := E.SimPorts sid C)
      (.inr ⟨.inl (.inr (.inl q)),(Function.Embedding.ofIsEmpty : Empty ↪ E.SimWire)⟩)
  | .inr (.inr (.inr w)) => ProbOracleComp.query (spec := E.SimPorts sid C)
      (.inr ⟨.inl (.inr (.inr w)),(Function.Embedding.ofIsEmpty : Empty ↪ E.SimWire)⟩)

def serve (C : Finset (Fin 2)) {M : Type} (init : ProbComp M)
    (step : S.Schedule → M → Sim.Code S (Option S.Message × M)) :
    QMachine E.Scratch (Sum.elim (Sum.elim (LP S) (Sim.BackL S 0))
      (Inside (Cslib.Crypto.Protocols.UC.GlobalPort.access (held sid 2) Position.party C)
        (E.setupL 0)))
      (netSpec (Sim.Net S) (Sim.Answer S) ⊕ₒ
        Inside (Cslib.Crypto.Protocols.UC.GlobalPort.access (held sid 2) Position.party C) (setupR S))
      (Sim.Lend S 0) (netSpec (Sim.Control S) (Sim.Return S)) where
  State := M
  init := init
  handle
    | .inl _ => fun m => pure (.inl none,m)
    | .inr q => fun m => (fun (msg,m') => (Sum.inr msg,m')) <$>
        ProbOracleComp.simulate (E.physical sid C) (step q m)

end Encoding
end QromOT.BatchOT.Grouped.Eight.Suite

namespace QromOT.BatchOT.Grouped.Eight.Suite.Sim

open Cslib Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Grouped.Eight.Protocol Encoding

variable {S : Suite} {Sid : Type} [DecidableEq Sid]
  {α β : Type} (sid : Sid)

abbrev World (S : Suite) (Sid : Type) := IdealState S × State Sid S.Value

def dispatch (C : Finset (Fin 2)) (q : Net S) (w : World S Sid) : Answer S × World S Sid :=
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
    PMF ((S.Value ⊕ₒ netSpec (Net S) (Answer S)) q × World S Sid) :=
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

theorem reads {p : S.Code α} {a : α} {n : ℕ} (h : Runs (localTable sid w.2) p a n) :
    Executes sid C w (read p) a w := by
  unfold Executes read
  rw [ProbOracleComp.runWith_simulate]
  have hs := ProbOracleComp.runWith_map_state_of_invariant (lookup (localTable sid w.2))
    (fun q => ProbOracleComp.runWith (interpret sid C) (ProbOracleComp.query (spec := S.Value ⊕ₒ netSpec (Net S) (Answer S)) (.inl q)))
    (fun _ => w) (fun _ => True) (by intros; trivial)
    (by intro q t _; simp [lookup,interpret]) p 0 trivial
  rw [h 0,PMF.pure_map] at hs
  exact hs.symm

theorem request (a : Net S) :
    Executes sid C w (ask a) (dispatch sid C a w).1 (dispatch sid C a w).2 := by
  simp [Executes,ask,interpret]

theorem ready :
    Executes sid C w status (w.1.pairs.isSome,w.1.choice.isSome) w := by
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

variable (g : State Sid S.Value) (M : S.InputPairs) (σ : (Bits S.n))

theorem receive_result :
    Executes sid {1} (({pairs := some M} : IdealState S),g)
      (selected σ) (fun j => M j (σ j))
      ({pairs := some M, choice := some σ, delivered := true},g) := by
  unfold selected
  exact (request _).bind ((release _).bind ((request _).bind (done _)))

theorem send_result :
    Executes sid {0} (({choice := some σ} : IdealState S),g)
      (send M) ()
      ({pairs := some M, choice := some σ, delivered := true},g) := by
  unfold send
  exact (request _).bind (release _)

end QromOT.BatchOT.Grouped.Eight.Suite.Sim
