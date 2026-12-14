import QromOT.Security.FiatShamir.FSOracles

/-! # Receiver state used by the FS key reduction

The local machine stores the selected branch's coins and its public key packet.
Its response and payload transitions reuse the interactive receiver at the FS
challenge. The table is an argument to the specification of a transition. -/
noncomputable section
namespace QromOT.BatchOT.FS.KeyMemory
open QromOT.BatchOTq Cslib Cslib.Quantum
variable {P : Params}

structure Memory (P : Params) where
  coins : RecvCoins P
  keys : P.Flight1
  choice : Option P.Choice := none
  phase : ReceiverPhase P := .start
  fromReceiver : Option (Message P) := none
  fromSender : Option (Message P) := none

def project (s : State P) : Memory P :=
  ⟨s.r,Receiver.flight1 s.T s.r,s.choice,s.receiver,s.fromReceiver,s.fromSender⟩

def setOut (s : Memory P) (phase : ReceiverPhase P) (msg : Message P) : Option (Message P) × Memory P :=
  (some msg,{s with phase,fromReceiver := some msg})

def atResponse (s : Memory P) (ρ : P.Seed) (h : BitVec P.wb) : RState P :=
  ⟨{s.coins with ρ},s.choice,.wait4 h,none⟩

def atPayload (s : Memory P) (lab : P.Row → P.L) : RState P :=
  ⟨s.coins,s.choice,.wait6 lab,none⟩

def checked (s : Memory P) (r : NetR P × RState P) : Option (Message P) × Memory P :=
  match r.1,r.2.phase with
  | some (.f5 u),.wait6 lab => setOut s (.waiting lab) (.correction u)
  | _,.aborted => (none,{s with phase := .done .aborted})
  | _,_ => (none,s)

def decoded (s : Memory P) (r : NetR P × RState P) : Option (Message P) × Memory P :=
  match r.2.phase with
  | .done o => (none,{s with phase := .done (.delivered o)})
  | _ => (none,s)

/-- Classically controlled receiver activation, parameterized by the execution
of the six-round receiver's finite-read program and the three hash lookups. -/
def tick {M : Type → Type} [Monad M] (first : P.Flight1 → M (BitVec P.wb))
    (bindHash : P.Packet → M (BitVec P.wb)) (challenge : Digests P → M P.Seed)
    (run : RState P → Flight P → M (NetR P × RState P)) (start : Bool) (s : Memory P) :
    M (Option (Message P) × Memory P) := do
  match s.phase,s.fromSender with
  | .start,_ =>
    if start then
      let d ← first s.keys
      return setOut s (.checking d) (.keys s.keys)
    return (none,s)
  | .checking d,some (.response f) =>
    if s.choice.isNone then return (none,s)
    let h ← bindHash f.1
    let ρ ← challenge (d,h)
    return checked s (← run (atResponse s ρ h) (.f4 f))
  | .waiting lab,some (.payload Y) =>
    return decoded s (← run (atPayload s lab) (.f6 Y))
  | _,_ => return (none,s)

def tickAt (T : P.Table) (G : P.BindTable) (H : Hashes P) :=
  tick (M := Id) H.first G H.challenge (receiverOn T G)

private theorem onReply (T : P.Table) (G : P.BindTable) (H : Hashes P) (r : RecvCoins P)
    (d : BitVec P.wb) (f : P.Flight4) :
    Receiver.onFlight4 T G {r with ρ := H.challenge (d,G f.1)} (some (G f.1)) (some f) =
      FS.check T H G r d f := by
  simp only [Receiver.onFlight4,Receiver.accepts,decide_true,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq,FS.check]
  rfl

theorem tickAt_eq (s : State P) (start : Bool) :
    tickAt s.T s.bind s.H start (project s) = Prod.map id project (receiverStep start s) := by
  obtain ⟨T,G,H,r,sc,c,p,ph,rs,b,out,inbox⟩ := s
  cases ph with
  | start => cases start <;> rfl
  | done o => rfl
  | waiting lab =>
    cases out with
    | none => rfl
    | some m => cases m <;> cases c <;> rfl
  | checking d =>
    cases out with
    | none => rfl
    | some m =>
      cases m <;> try rfl
      rename_i f
      cases c with
      | none => rfl
      | some σ =>
        dsimp only [tickAt,tick,project,receiverStep,atResponse,receiverOn,Option.isNone_some,
          Bool.false_eq_true,ite_false,bind,pure,Id.instMonad]
        rw [onReply]
        cases hx : FS.check T H G r d f <;> rfl

end QromOT.BatchOT.FS.KeyMemory
