import QromOT.Global.Security.Endpoint
import QromOT.Global.Receiver.Runtime
import QromOT.Security.FiatShamir.Sim.Controller

/-! # Corrupt-sender relay simulator using the shared public oracle

The first receiver delivery reads the setup rows through the public gate,
derives pairs of keys and requests the authorized first-flight write before
releasing the keys. Later reads see the installed bank directly.
-/
noncomputable section
namespace QromOT.BatchOT.Global.SenderRuntime
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact Programmable SessionRouting GlobalLayout CorruptSender
open ReceiverRuntime (Reg W Schedule)
open QromOT.BatchOTq.Receiver.Sim (FQ FRep)
variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
abbrev NetworkL (P : Params) := Sum.elim (LP P) (fun _ : OTEndpoint.Back P => Empty)
abbrev NetworkSpec (P : Params) :=
  netSpec (RoutedNetQ 2 (BatchInput P) (OTEndpoint.Back P))
    (RoutedNetR (OTOutput P.Output) OTEndpoint.Reply)

abbrev RuntimeSpec (P : Params) (Sid : Type) [Session Sid] :=
  QPorts (W P Sid) (Sum.elim (NetworkL P) (PublicLend (addressBits P Sid) (answerBits P)))
    (NetworkSpec P ⊕ₒ PublicSpec)

abbrev Runtime (P : Params) (Sid : Type) [Session Sid] := ProbOracleComp (RuntimeSpec P Sid)

def readNative (sid : Sid) (h : HashPort) (x : Word (h.inputBits P)) :
    Runtime P Sid (Word (h.outputBits P)) :=
  ReceiverBasisRead.nativeWord (Sid := Sid) h <$>
    ReceiverBasisRead.readPublic (OtherL := NetworkL P) (OtherSpec := NetworkSpec P)
      (Function.Embedding.inl : Reg P Sid ↪ W P Sid) (encode sid h x)

def callNet (q : RoutedNetQ 2 (BatchInput P) (OTEndpoint.Back P)) :
    Runtime P Sid (RoutedNetR (OTOutput P.Output) OTEndpoint.Reply) :=
  match q with
  | .inl ⟨i,x⟩ => by
      cases x with
      | send m =>
        exact ProbOracleComp.query (spec := RuntimeSpec P Sid) (.inr ⟨.inl (.inl ⟨i,.send m⟩),(Function.Embedding.ofIsEmpty : Empty ↪ W P Sid)⟩)
      | choose b =>
        exact ProbOracleComp.query (spec := RuntimeSpec P Sid) (.inr ⟨.inl (.inl ⟨i,.choose b⟩),(Function.Embedding.ofIsEmpty : Empty ↪ W P Sid)⟩)
      | query =>
        exact ProbOracleComp.query (spec := RuntimeSpec P Sid) (.inr ⟨.inl (.inl ⟨i,.query⟩),(Function.Embedding.ofIsEmpty : Empty ↪ W P Sid)⟩)
  | .inr b => ProbOracleComp.query (spec := RuntimeSpec P Sid) (.inr ⟨.inl (.inr b),(Function.Embedding.ofIsEmpty : Empty ↪ W P Sid)⟩)

def callIdeal (q : FQ P) : Runtime P Sid (FRep P) := do
  let r ← callNet (P := P) (Sid := Sid) (q.map id Sum.inl)
  return match r with
    | .inl out => .inl out
    | .inr (.inl out) => .inr out
    | .inr (.inr _) => .inl none

def install (req : Batch P) : Runtime P Sid Bool := do
  let r ← callNet (P := P) (Sid := Sid) (.inr (.inr req))
  return match r with
    | .inr (.inr ok) => ok
    | _ => false

variable [Nonempty P.Table] [Nonempty P.Seed]

def readMain (sid : Sid) (x : P.Addr) : Runtime P Sid (P.Val x) := do
  let y ← readNative sid .main (code P.Addr x)
  return (Function.partialInv (mainEnc P x) y).getD (Classical.choice ‹Nonempty P.Table› x)

def readBind (sid : Sid) (x : P.Packet) : Runtime P Sid (BitVec P.wb) :=
  (bitVecEquiv P.wb).symm <$> readNative sid .bind (code P.Packet x)

def readFirst (sid : Sid) (x : P.Flight1) : Runtime P Sid (BitVec P.wb) :=
  (bitVecEquiv P.wb).symm <$> readNative sid .first (code P.Flight1 x)

def readChallenge (sid : Sid) (x : FS.Digests P) : Runtime P Sid P.Seed := do
  let y ← readNative sid .challenge (code (FS.Digests P) x)
  return (decode P.Seed y).getD (Classical.choice ‹Nonempty P.Seed›)


open RoutedOracle in
def interpret (sid : Sid) : (q : _) → Runtime P Sid (FS.KeyMemory.FourPorts P Empty q)
  | .inl op => ProbOracleComp.query (spec := RuntimeSpec P Sid) (.inl (op.map Function.Embedding.ofIsEmpty))
  | .inr ⟨.inl (.inl (.read x)),_⟩ => readMain sid x
  | .inr ⟨.inl (.inr (.read x)),_⟩ => readBind sid x
  | .inr ⟨.inr (.inl (.read x)),_⟩ => readFirst sid x
  | .inr ⟨.inr (.inr (.read x)),_⟩ => readChallenge sid x
  | .inr ⟨.inl (.inl (.query _)),_⟩ => pure ()
  | .inr ⟨.inl (.inr (.query _)),_⟩ => pure ()
  | .inr ⟨.inr (.inl (.query _)),_⟩ => pure ()
  | .inr ⟨.inr (.inr (.query _)),_⟩ => pure ()

structure Memory (P : Params) where
  n : FirstNonce P
  k : P.Row × ZMod 2 → P.KeyCoins
  phase : FS.SenderReads.Stage P := .start
  fromSender : Option (FS.Message P) := none
  fromReceiver : Option (FS.Message P) := none

def setupKeys (sid : Sid) (k : P.Row × ZMod 2 → P.KeyCoins) :
    Runtime P Sid (P.Row → ZMod 2 → P.Key) :=
  ProbOracleComp.simulate (interpret sid) (ProbOracleComp.simulate (FS.KeyMemory.core (fun _ => none))
    (readEval dfltTable SimSender.firstSetup (fun _ => ∅) (fun T => Sender.SimS.honestKeys T k)))

def first (sid : Sid) (s : Memory P) : Runtime P Sid (Option (FS.Message P) × Memory P) := do
  let keys ← setupKeys sid s.k
  let K := firstFlight s.n
  if ← install (Sid := Sid) (.sender K (firstPads s.n) keys) then
    let d ← readFirst sid K
    let o := some (FS.Message.keys K)
    return (o,{s with phase := .checking d,fromReceiver := o})
  return (none,s)

variable [Nonempty P.OutSeed]

def recv (sid : Sid) (cfg : SimConfig P) (s : Memory P) (m : FS.Message P) :
    Runtime P Sid (Option (FS.Message P) × Memory P) := do
  match s.phase,m with
  | .checking d,.response f =>
    let status ← callIdeal (P := P) (Sid := Sid) (.inr .query)
    if Sender.SimS.recvReady status then
      let r ← ProbOracleComp.simulate (interpret sid) (FS.SenderReads.drawQ
        (fun _ => none) cfg d (Function.curry s.k) f)
      match r with
      | none =>
        let _ ← callIdeal (P := P) (Sid := Sid) (.inr .abort)
        return (none,{s with phase := .done})
      | some (ab,fin) =>
        let o := some (FS.Message.correction (ab,fin.u))
        return (o,{s with phase := .waiting fin,fromReceiver := o})
    return (none,s)
  | .waiting fin,.payload Y =>
    let msgs ← ProbOracleComp.simulate (interpret sid) (FS.SenderReads.payloadQ (fun _ => none) fin Y)
    let _ ← callIdeal (P := P) (Sid := Sid) (.inl (0,.send msgs))
    let _ ← callIdeal (P := P) (Sid := Sid) (.inr .deliver)
    return (none,{s with phase := .done})
  | _,_ => return (none,s)

def step (sid : Sid) (cfg : SimConfig P) :
    Schedule P → Memory P → Runtime P Sid (Option (FS.Message P) × Memory P)
  | .deliver i,s => if i = 1 then match s.phase,s.fromSender with
    | .start,_ => first sid s
    | _,some m => recv sid cfg s m
    | _,none => pure (none,s)
    else pure (none,s)
  | .inject i m,s => if i = 0 then recv sid cfg {s with fromSender := some m} m else pure (none,s)
  | .read i,s => pure (if i = 0 then s.fromSender else s.fromReceiver,s)

/-- Ideal relay simulator on the ordinary OT endpoint and the public quantum
setup. Its private register is the same basis-read scratch as the other roles. -/
def simulator (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) :
    QGlobalExecAdversary 2 (BatchInput P) (OTOutput P.Output) (OTEndpoint.Back P)
      OTEndpoint.Reply (Schedule P) (Option (FS.Message P))
      (fun _ => PublicLend (addressBits P Sid) (answerBits P)) PublicSpec (fun _ => LP P)
      (ReceiverWrite.ClassicalL (OTEndpoint.Back P)) (ReceiverWrite.ClassicalL (Schedule P)) where
  Reg _ := Reg P Sid
  machine _ _ := {
    State := Memory P
    init := do
      let n ← ProbComp.uniform (FirstNonce P)
      let k ← samplePi keyS
      return {n,k}
    handle := step sid cfg }

end QromOT.BatchOT.Global.SenderRuntime
