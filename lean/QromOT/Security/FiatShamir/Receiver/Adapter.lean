import QromOT.Security.FiatShamir.Receiver.Exchange
import QromOT.Security.FiatShamir.Sender.Simulator

/-! # Running a four-round receiver as an interactive receiver

The adapter privately handles the digest round. It records the last outer
receiver message, so an external read or delayed delivery sees the four-round
transcript even after the internal challenge has been injected. -/
noncomputable section
namespace QromOT.BatchOT.FS.ReceiverExchange
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
variable {P : Params}
abbrev InnerL (P : Params) := Sum.elim (LP P) (LN P)
abbrev InnerSpec (P : Params) := netSpec (RoutedNetQ 2 (BatchInput P) (NetQ P))
  (RoutedNetR (OTOutput P.Output) (NetR P))
abbrev OuterRep (P : Params) := RoutedNetR (OTOutput P.Output) (Option (Message P))
abbrev Ports (P : Params) (V : Type) := QPorts V (InnerL P) (InnerSpec P)

structure Local (P : Params) where
  hashes : Hashes P
  inbox : Option (Message P) := none

def wireCall {V : Type} (q : NetQ P) (e : LN P q ↪ V) : ProbOracleComp (Ports P V) (NetR P) := do
  let a ← ProbOracleComp.query (spec := Ports P V) (.inr ⟨.inr q,e⟩)
  return match a with
    | .inr f => f
    | .inl _ => none

def injectCall {V : Type} (m : Flight P) : ProbOracleComp (Ports P V) (NetR P) :=
  wireCall (.inject 1 m) (Function.Embedding.ofIsEmpty (α := Empty))

def process {V : Type} (s : Local P) (m : Message P) :
    ProbOracleComp (Ports P V) (OuterRep P × Local P) := do
  let f ← ProbOracleComp.simulate injectCall (exchange s.hashes m)
  return (.inr f,s)

private def hashGate {n m : ℕ} (f : (Fin n → Bool) → Fin m → Bool) (s : Local P) :
    ProbOracleComp (Ports P (Empty ⊕ Fin (n+m))) (OuterRep P × Local P) := do
  let _ ← ProbOracleComp.query (.inl ⟨n+m,Function.Embedding.inr,.unitary (xorGate f)⟩)
  return (.inr none,s)

def net : (q : Query P) → Local P → ProbOracleComp (Ports P (Empty ⊕ lend P q)) (OuterRep P × Local P)
  | .deliver i,s => if i = 0 then match s.inbox with
    | some m => process s m
    | none => pure (.inr none,s)
    else pure (.inr none,s)
  | .inject i m,s => if i = 1 then process {s with inbox := some m} m else pure (.inr none,s)
  | .read i,s => if i = 0 then do
      let f ← wireCall (.read 0) (Function.Embedding.ofIsEmpty (α := Empty))
      return (.inr (f.bind decode),s)
    else pure (.inr s.inbox,s)
  | .main,s => do
    let _ ← wireCall (.ro .mainQuery) Function.Embedding.inr
    return (.inr none,s)
  | .bind,s => do
    let _ ← wireCall (.ro .bindQuery) Function.Embedding.inr
    return (.inr none,s)
  | .first,s => hashGate (onBits (fun K => bitVecEquiv P.wb (s.hashes.first K))) s
  | .challenge,s => hashGate (onBits (fun d : Digests P => code P.Seed (s.hashes.challenge d))) s

def adapter [Nonempty P.Seed] : QMachine Empty (InnerL P) (InnerSpec P) (CutLend P)
    (netSpec (RoutedNetQ 2 (BatchInput P) (Query P)) (OuterRep P)) where
  State := Local P
  init := do
    let first ← ProbComp.uniform (P.Flight1 → BitVec P.wb)
    let challenge ← ProbComp.uniform (Digests P → P.Seed)
    return ⟨⟨first,challenge⟩,none⟩
  handle
    | .inl _ => fun s => pure (.inl none,s)
    | .inr q => net q

/-- Supply the two extra hash domains beside any four-round adversary. -/
def interactiveAdversary [Nonempty P.Seed] {Q R : Type} {L : ℕ → Q → Type} (A : SenderSim.RealAdv P Q R L) :
    BatchOTq.RealAdv P Q R L where
  Reg κ := A.Reg κ ⊕ Empty
  machine κ C := (A κ C).comp adapter

open OracleComp (IsQueryBounded IsCostBounded)

private theorem callBound {V : Type} (q : NetQ P) (e : LN P q ↪ V) :
    IsQueryBounded (wireCall q e) 1 :=
  (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _

private theorem processBound {V : Type} (s : Local P) (m : Message P) :
    IsQueryBounded (process (V := V) s m) 2 := by
  have h : IsQueryBounded (exchange s.hashes m) 2 := by
    unfold exchange
    refine (IsCostBounded.query _).bind (m := 1) fun y => ?_
    split
    · exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _
    · exact .pure _ _
  exact (ProbOracleComp.isQueryBounded_simulate_withSamples (fun f => callBound (.inject 1 f) _) h).bind
    (m := 0) fun _ => .pure _ _

/-- The adapter takes two sampler calls at initialization and at most two calls
per activation, counting gates, primitive samples and imported port calls. -/
theorem adapterBound [Nonempty P.Seed] : (adapter (P := P)).IsBounded 2 := by
  refine ⟨(uniform_isQueryBounded _).bind (m := 1) fun _ =>
    (uniform_isQueryBounded _).bind (m := 0) fun _ => .pure _ _,?_⟩
  rintro (_ | q) s
  · exact .pure _ _
  change IsQueryBounded (net q s) 2
  cases q with
  | deliver i =>
    simp only [net]
    split
    · split
      · exact processBound _ _
      · exact .pure _ _
    · exact .pure _ _
  | inject i m =>
    simp only [net]
    split
    · exact processBound _ _
    · exact .pure _ _
  | read i =>
    simp only [net]
    split
    · exact ((callBound _ _).bind (m := 0) fun _ => .pure _ _).mono (by decide)
    · exact .pure _ _
  | main | bind =>
    exact ((callBound _ _).bind (m := 0) fun _ => .pure _ _).mono (by decide)
  | first | challenge =>
    exact ((IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by decide)

end QromOT.BatchOT.FS.ReceiverExchange
