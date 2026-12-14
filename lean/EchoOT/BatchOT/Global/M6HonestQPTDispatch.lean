import EchoOT.BatchOT.Global.M6HonestQPTFallbackInit

/-! Dispatch of the native real endpoint into its five oracle-using flights. -/

noncomputable section
namespace EchoOT.BatchOT.Global.M6HonestQPTDispatch

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq ReceiverRuntime ReceiverHonestProgram

variable {P : Params}

abbrev Result (S : Type) := Option (FS.Message P) × S

inductive SendFlight (P : Params) where
  | idle
  | response (keys : P.Flight1)
  | payload (messages : P.Pairs) (previous : P.Flight4 × P.L) (correction : P.Flight5)

def sendFlight (s : ReceiverRealReads.Memory P) : SendFlight P :=
  match s.fromReceiver, s.sender, s.sentPayload with
  | some (.keys K), none, false => .response K
  | some (.correction u), some reply, false =>
    match s.pairs with
    | some msgs => .payload msgs reply u
    | none => .idle
  | _,_,_ => .idle

def sendWith
    (respond : SendCoins P → P.Flight1 → Code P (P.Flight4 × P.L))
    (payload : SendCoins P → P.Pairs → (P.Flight4 × P.L) → P.Flight5 → Code P (Option P.Flight6))
    (s : ReceiverRealReads.Memory P) : Code P (Result (P := P) (ReceiverRealReads.Memory P)) :=
  match sendFlight s with
  | .idle => pure (none,s)
  | .response K => do
    let reply ← respond s.coins K
    let out := some (FS.Message.response reply.1)
    return (out,{s with sender := some reply, fromSender := out})
  | .payload msgs reply u => do
    let out := (← payload s.coins msgs reply u).map FS.Message.payload
    return (out,{s with sentPayload := true, fromSender := out})

theorem sendWith_native [Nonempty P.Seed] (d : P.Table) (s : ReceiverRealReads.Memory P) :
    sendWith (ReceiverRealReads.response d) (ReceiverRealReads.payload d) s =
      ReceiverRealReads.senderStep d s := by
  rcases s with ⟨c,p,r,b,o,inbox⟩
  cases inbox <;> (try cases ‹FS.Message P›) <;> cases r <;> cases b <;> cases p <;> rfl

inductive RecvFlight (P : Params) where
  | idle
  | first
  | check (digest : BitVec P.wb) (response : P.Flight4) (choice : P.Choice)
  | payload (labels : P.Row → P.L) (payload : P.Flight6) (choice : P.Choice)

def recvFlight (start : Bool) (s : OTReal.Local P) : RecvFlight P :=
  match s.receiver, s.sender.fromSender with
  | .start,_ => if start then .first else .idle
  | .checking d,some (.response r) =>
    match s.choice with
    | none => .idle
    | some σ => .check d r σ
  | .waiting lab,some (.payload y) =>
    match s.choice with
    | none => .idle
    | some σ => .payload lab y σ
  | _,_ => .idle

def recvWith
    (first : RecvCoins P → Code P (P.Flight1 × BitVec P.wb))
    (check : RecvCoins P → BitVec P.wb → P.Flight4 → Code P (Option (P.Row → P.L)))
    (payload : RecvCoins P → P.Choice → (P.Row → P.L) → P.Flight6 → Code P (Option P.Output))
    (start : Bool) (s : OTReal.Local P) : Code P (Result (P := P) (OTReal.Local P)) :=
  match recvFlight start s with
  | .idle => pure (none,s)
  | .first => do
    let (K,d) ← first s.r
    let out := some (FS.Message.keys K)
    return (out,{s with receiver := .checking d,sender.fromReceiver := out})
  | .check d reply σ => do
    match ← check s.r d reply with
    | none => return (none,{s with receiver := .done .aborted})
    | some lab =>
      let out := (Receiver.flight5 s.r σ (some lab)).map FS.Message.correction
      return (out,{s with receiver := .waiting lab,sender.fromReceiver := out})
  | .payload lab y σ => do
    match ← payload s.r σ lab y with
    | some o => return (none,{s with receiver := .done (.delivered o)})
    | none => return (none,s)

theorem recvWith_native [Nonempty P.Seed] (d : P.Table) (start : Bool) (s : OTReal.Local P) :
    recvWith (OTReal.firstFlight d) (OTReal.checked d) (OTReal.decodePayload d) start s =
      OTReal.recv d start s := by
  rcases s with ⟨⟨c,p,r,b,out,inn⟩,t,choice,phase⟩
  cases phase <;> cases start <;> cases out <;> (try cases ‹FS.Message P›) <;> cases choice <;> rfl

inductive LocalPlan (P : Params) where
  | idle (reply : Option (FS.Message P)) (s : OTReal.Local P)
  | send (s : OTReal.Local P)
  | recv (start : Bool) (s : OTReal.Local P)

/-- Authorization and mailbox changes are performed before choosing a flight.
A corrupt sender injection cannot start an idle receiver. -/
def localPlan (C : Finset (Fin 2)) (q : Schedule P) (s : OTReal.Local P) : LocalPlan P :=
  match q with
  | .deliver i => if i ∈ C then .idle none s else if i = 0 then .send s else .recv true s
  | .read i => .idle (if i = 0 then s.sender.fromSender else s.sender.fromReceiver) s
  | .inject i m =>
    if i ∉ C then .idle none s else
    if i = 0 then
      let u := {s with sender.fromSender := some m}
      if 1 ∈ C then .idle none u else .recv false u
    else
      let u := {s with sender.fromReceiver := some m}
      if 0 ∈ C then .idle none u else .send u

def localWith
    (send : ReceiverRealReads.Memory P → Code P (Result (P := P) (ReceiverRealReads.Memory P)))
    (recv : Bool → OTReal.Local P → Code P (Result (P := P) (OTReal.Local P)))
    (C : Finset (Fin 2)) (q : Schedule P) (s : OTReal.Local P) :
    Code P (Result (P := P) (OTReal.Local P)) :=
  match localPlan C q s with
  | .idle r s => pure (r,s)
  | .send s => do
    let (r,s') ← send s.sender
    return (r,{s with sender := s'})
  | .recv start s => recv start s

theorem localWith_native [Nonempty P.Seed] (d : P.Table) (C : Finset (Fin 2))
    (q : Schedule P) (s : OTReal.Local P) :
    localWith (ReceiverRealReads.senderStep d) (OTReal.recv d) C q s = OTReal.network C d q s := by
  cases q with
  | deliver i =>
    by_cases hi : i = 0
    · subst i
      by_cases h : (0 : Fin 2) ∈ C <;> simp [localWith, localPlan, OTReal.network, OTReal.send, h]
    · by_cases h : i ∈ C <;> simp [localWith, localPlan, OTReal.network, h, hi]
  | read i => rfl
  | inject i m =>
    by_cases h : i ∈ C <;> by_cases hi : i = 0 <;>
      by_cases h₀ : (0 : Fin 2) ∈ C <;> by_cases h₁ : (1 : Fin 2) ∈ C <;>
        simp [localWith, localPlan, OTReal.network, OTReal.send, h, hi, h₀, h₁]

inductive SenderPlan (P : Params) where
  | idle (reply : Option (FS.Message P)) (s : ReceiverRealReads.Memory P)
  | send (s : ReceiverRealReads.Memory P)

def senderPlan (q : Schedule P) (s : ReceiverRealReads.Memory P) : SenderPlan P :=
  match q with
  | .deliver i => if i = 0 then .send s else .idle none s
  | .read i => .idle (if i = 0 then s.fromSender else s.fromReceiver) s
  | .inject i m => if i = 1 then .send {s with fromReceiver := some m} else .idle none s

def senderWith
    (send : ReceiverRealReads.Memory P → Code P (Result (P := P) (ReceiverRealReads.Memory P)))
    (q : Schedule P) (s : ReceiverRealReads.Memory P) :
    Code P (Result (P := P) (ReceiverRealReads.Memory P)) :=
  match senderPlan q s with
  | .idle r s => pure (r,s)
  | .send s => send s

theorem senderWith_native [Nonempty P.Seed] (d : P.Table)
    (q : Schedule P) (s : ReceiverRealReads.Memory P) :
    senderWith (ReceiverRealReads.senderStep d) q s = ReceiverReal.schedule d q s := by
  cases q with
  | deliver i => by_cases h : i = 0 <;> simp [senderWith, senderPlan, ReceiverReal.schedule, h]
  | read i => rfl
  | inject i m => by_cases h : i = 1 <;> simp [senderWith, senderPlan, ReceiverReal.schedule, h]

end EchoOT.BatchOT.Global.M6HonestQPTDispatch
