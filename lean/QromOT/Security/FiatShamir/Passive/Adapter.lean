import QromOT.Security.FiatShamir.Passive.Prefix

/-! # A passive adapter for the four-round batch

The adapter obtains four private interactive deliveries before its first
network reply. It buffers the keys and the response; subsequent deliveries
release each packet at the time specified by the external scheduler. -/
noncomputable section
namespace QromOT.BatchOT.FS.PassiveExchange
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open ReceiverExchange (Ports InnerL InnerSpec OuterRep wireCall)
variable {P : Params}

inductive Stage | keys | response | rest deriving DecidableEq

structure ReadyWith (P : Params) (H : Type) where
  hashes : H
  prefixData : Option (Prefix P)
  stage : Stage := .keys
  fromSender : Option (Message P) := none
  fromReceiver : Option (Message P) := none

abbrev Ready (P : Params) := ReadyWith P (Hashes P)

inductive Cache (P : Params)
  | fresh (hashes : Hashes P)
  | ready (r : Ready P)

def install (H : Hashes P) (p : Option (Prefix P)) : Ready P :=
  ⟨p.elim H (conditioned H.first H.challenge),p,.keys,none,none⟩

def deliverCall {V : Type} (i : Fin 2) : ProbOracleComp (Ports P V) (NetR P) :=
  wireCall (.deliver i) (Function.Embedding.ofIsEmpty (α := Empty))

def deliveryWith {H : Type} {M : Type → Type} [Monad M] (deliver : Fin 2 → M (NetR P)) (i : Fin 2) (s : ReadyWith P H) :
    M (OuterRep P × ReadyWith P H) := do
  match s.prefixData,s.stage with
  | some p,.keys =>
    if i = 1 then
      let m := some (Message.keys p.keys)
      return (.inr m,{ s with stage := .response, fromReceiver := m })
    return (.inr none,s)
  | some p,.response =>
    if i = 0 then
      let m := some (Message.response p.reply)
      return (.inr m,{ s with stage := .rest, fromSender := m })
    return (.inr none,s)
  | some _,.rest =>
    let f ← deliver i
    let m := f.bind ReceiverExchange.decode
    return (.inr m,m.elim s fun x =>
      if i = 0 then { s with fromSender := some x } else { s with fromReceiver := some x })
  | none,_ => return (.inr none,s)

private def hashGate {n m : ℕ} (f : (Fin n → Bool) → Fin m → Bool) (s : Ready P) :
    ProbOracleComp (Ports P (Empty ⊕ Fin (n+m))) (OuterRep P × Ready P) := do
  let _ ← ProbOracleComp.query (.inl ⟨n+m,Function.Embedding.inr,.unitary (xorGate f)⟩)
  return (.inr none,s)

def net : (q : Query P) → Ready P → ProbOracleComp (Ports P (Empty ⊕ lend P q)) (OuterRep P × Ready P)
  | .deliver i,s => deliveryWith deliverCall i s
  | .read i,s => pure (.inr (if i = 0 then s.fromSender else s.fromReceiver),s)
  | .inject _ _,s => pure (.inr none,s)
  | .main,s => do
    let _ ← wireCall (.ro .mainQuery) Function.Embedding.inr
    return (.inr none,s)
  | .bind,s => do
    let _ ← wireCall (.ro .bindQuery) Function.Embedding.inr
    return (.inr none,s)
  | .first,s => hashGate (onBits (fun K => bitVecEquiv P.wb (s.hashes.first K))) s
  | .challenge,s => hashGate (onBits (fun d : Digests P => code P.Seed (s.hashes.challenge d))) s

def cachedNet (q : Query P) (c : Cache P) :
    ProbOracleComp (Ports P (Empty ⊕ lend P q)) (OuterRep P × Cache P) := do
  let s ← match c with
    | .ready s => pure s
    | .fresh H => install H <$> fetch deliverCall
  let (a,s') ← net q s
  return (a,.ready s')

def adapter [Nonempty P.Seed] : QMachine Empty (InnerL P) (InnerSpec P) (CutLend P)
    (netSpec (RoutedNetQ 2 (BatchInput P) (Query P)) (OuterRep P)) where
  State := Cache P
  init := do
    let F ← ProbComp.uniform (P.Flight1 → BitVec P.wb)
    let C ← ProbComp.uniform (Digests P → P.Seed)
    return .fresh ⟨F,C⟩
  handle
    | .inl _ => fun s => pure (.inl none,s)
    | .inr q => cachedNet q

def interactiveAdversary [Nonempty P.Seed] {Q R : Type} {L : ℕ → Q → Type} (A : SenderSim.RealAdv P Q R L) :
    BatchOTq.RealAdv P Q R L where
  Reg κ := A.Reg κ ⊕ Empty
  machine κ C := (A κ C).comp adapter

end QromOT.BatchOT.FS.PassiveExchange
