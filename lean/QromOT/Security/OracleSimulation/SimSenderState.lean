module

public import QromOT.Security.OracleSimulation.SenderReads
public import QromOT.Security.OracleSimulation.ReceiverTables
public import QromOT.Security.OracleSimulation.Writes
public import QromOT.Security.Sender.SimS.Ideal

/-! # Table-free state and read programs for the corrupt-sender simulator -/

@[expose] public section
namespace QromOT.BatchOTq.Compact.SimSender

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOTq QromOT.BatchOTq.Sender
  QromOT.BatchOTq.Sender.SimS QromOT.BatchOTq.Receiver.Rows Cslib Cslib.Quantum
  Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Sim (FLend FSpec FQ FRep)

variable {P : Params}

structure Memory (P : Params) where
  n : FirstNonce P
  k : P.Row × ZMod 2 → P.KeyCoins
  ρ : P.Seed
  b : Option (P.Row → ZMod 2)
  ab : Option P.OutSeed
  phase : SPh P
  out : NetR P
  sOut : NetR P
  fin : Option (SimFin P)
  programmed : Option (P.Row → ZMod 2 → P.Key)

/-- The four programmed cells of each row are described by the nonce and the two public keys. -/
def Memory.write (s : Memory P) (x : P.Addr) : Option (P.Val x) :=
  s.programmed.bind fun keys => firstWrite (firstFlight s.n) (firstPads s.n) keys x

def Memory.table (s : Memory P) (T : P.Table) : P.Table := fun x => (s.write x).getD (T x)

def Memory.attach (s : Memory P) (T : P.Table) (Hb : P.BindTable) : SimState P :=
  ⟨s.table T, Hb, s.n, s.k, s.ρ, s.b, s.ab, s.phase, s.out, s.sOut, s.fin⟩

def firstSetup : Finset P.Addr :=
  Finset.univ.image fun i : P.Row => (⟨.setupRow, i⟩ : P.Addr)

noncomputable def readKeys [Nonempty P.Table] {V : Type} (s : Memory P) :
    ProbOracleComp (ROPorts P V) (P.Row → ZMod 2 → P.Key) :=
  readEval dfltTable firstSetup (fun _ => ∅) (fun T => honestKeys T s.k)

theorem runFrom_readKeys {V ι : Type} {I : ι → Type} {M : Machine I (ROPorts P V)}
    [Nonempty P.Table] {T : P.Table} {Hb : P.BindTable} {t : M.State}
    (h : AnswersReads M T Hb t) (s : Memory P) :
    M.runFrom (readKeys s) t = pure (honestKeys T s.k, t) := by
  apply runFrom_readEval h
  · intros; rfl
  · intro T' h₁ _
    funext i a
    exact congrArg (fun r => P.pubKey r (s.k (i,a)))
      (h₁ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

def outAddress (ζ : P.OutSalt) (fin : SimFin P) (v : Fin P.n × ZMod 2) : P.Addr :=
  ⟨.out, (ζ, v.1, v.2 + fin.u v.1, lam P.π fin.D (v.2 + fin.u v.1) (fin.ystar v.1))⟩

noncomputable def readPairs [Nonempty P.Table] {V : Type} (fin : SimFin P) (f6 : P.Flight6) :
    ProbOracleComp (ROPorts P V) (Fin P.n → ZMod 2 → P.M) :=
  readEval dfltTable (Finset.univ.image (outAddress f6.1 fin)) (fun _ => ∅)
    (fun T => simPairs (T.out f6.1) fin.D fin.ystar fin.u f6.2)

theorem runFrom_readPairs {V ι : Type} {I : ι → Type} {M : Machine I (ROPorts P V)}
    [Nonempty P.Table] {T : P.Table} {Hb : P.BindTable} {t : M.State}
    (h : AnswersReads M T Hb t) (fin : SimFin P) (f6 : P.Flight6) :
    M.runFrom (readPairs fin f6) t = pure (simPairs (T.out f6.1) fin.D fin.ystar fin.u f6.2, t) := by
  apply runFrom_readEval h
  · intros; rfl
  · intro T' h₁ _
    funext j a
    exact congrArg (f6.2 j a + ·)
      (h₁ _ (Finset.mem_image_of_mem (outAddress f6.1 fin) (Finset.mem_univ (j,a))))

/-- Each classical read consults the pending write before forwarding to the two backends. -/
def oracle {V : Type} (s : Memory P) : (q : _) →
    ProbOracleComp (ReceiverCore.Ports P V) (ROPorts P V q)
  | .inr ⟨.mainRead a, w⟩ =>
    match s.write a with
    | some v => pure v
    | none => ReceiverCore.oracle (.inr ⟨.mainRead a, w⟩)
  | q => ReceiverCore.oracle q

/-- Interpret a classical read program at a fixed simulator state. -/
def readMachine {ι V : Type} {I : ι → Type} (M : Machine I (ReceiverCore.Ports P V)) (s : Memory P) :
    Machine I (ROPorts P V) where
  State := M.State
  init := M.init
  handle q t := M.runFrom (oracle s q) t

theorem runFrom_oracle {ι V β : Type} {I : ι → Type} (M : Machine I (ReceiverCore.Ports P V))
    (s : Memory P) (p : ProbOracleComp (ROPorts P V) β) (t : M.State) :
    M.runFrom (ProbOracleComp.simulate (oracle s) p) t = (readMachine M s).runFrom p t := by
  induction p using ProbOracleComp.induction generalizing t with
  | pure => rfl
  | sample_bind k cont ih =>
    erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, Machine.runFrom_bind M,
      Machine.runFrom_bind (readMachine M s)]
    simp only [Machine.runFrom_sample, ih]
    rfl
  | query_bind q cont ih =>
    simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, Machine.runFrom_bind, ih]
    rfl

theorem answers [Nonempty P.Table] {O L U : Type} (e : (O ⊕ Empty ⊕ Empty) ⊕ L ↪ U)
    (s : Memory P) (T : P.Table) (Hb : P.BindTable) :
    AnswersReads (readMachine ((ReceiverCore.tables P).below O e) s) (s.table T) Hb (T, Hb) := by
  constructor
  · intro a w
    change ((ReceiverCore.tables P).below O e).runFrom (oracle s (.inr ⟨.mainRead a,w⟩)) (T,Hb) =
      pure ((s.table T) a,T,Hb)
    cases ha : s.write a <;> simp only [oracle, Memory.table, ha] <;> rfl
  · intro p w
    rfl

end QromOT.BatchOTq.Compact.SimSender
