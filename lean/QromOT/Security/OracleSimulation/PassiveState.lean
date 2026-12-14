module

public import QromOT.Security.OracleSimulation.PassiveReads

/-! # The passive simulator's private coins and table-free state -/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Passive QromOT.BatchOTq.Passive.SimP
  QromOT.BatchOTq.Receiver.Rows Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Sim (FLend FSpec callF ready)
open QromOT.BatchOTq.Sender.SimS (recvReady)

variable {P : Params}

/-- Private coins retained until the simulator first receives a call. -/
structure PassiveCoins (H : RowHiding P) where
  n : FirstNonce P
  ρ : P.Seed
  ab : P.OutSeed
  sc : SendCoins P
  tl : P.Row → ZMod 2 → H.Tail
  W : P.Check → ZMod 2 → ZMod 2

/-- Private classical state after the first call. -/
structure PassiveSt (P : Params) where
  v : PassiveView P
  u : Option (Fin P.n → ZMod 2)
  y : Option ((Fin P.n → ZMod 2) × (Fin P.n → ZMod 2 → P.M))
  rph : RPhS
  sph : SPh
  rout : Option (Flight P)
  sout : Option (Flight P)

/-- Insert the oracle backends' tables in the comparison state. -/
def PassiveSt.attach (T : P.Table) (Hb : P.BindTable) (s : PassiveSt P) : SimSt P :=
  ⟨s.v.withTables T Hb, s.u, s.y, s.rph, s.sph, s.rout, s.sout⟩

/-- Drop the tables from a private state after a classical network activation. -/
def PassiveSt.erase (s : SimSt P) : PassiveSt P :=
  ⟨⟨s.v.f1, s.v.L, s.v.h, s.v.ρ, s.v.tg, s.v.ab, s.v.ζ⟩,
    s.u, s.y, s.rph, s.sph, s.rout, s.sout⟩

/-- The starting state on the freshly read transcript. -/
def PassiveSt.start (v : PassiveView P) : PassiveSt P :=
  ⟨v, none, none, .start, .wait1, none, none⟩

/-- Changing the attached tables leaves all classical protocol state intact. -/
def retable (T : P.Table) (Hb : P.BindTable) (s : SimSt P) : SimSt P :=
  (PassiveSt.erase s).attach T Hb

private theorem sendRetable {V : Type} (T : P.Table) (Hb : P.BindTable) (s : SimSt P)
    (m : Flight P) :
    Prod.map id (retable T Hb) <$> simSend (V := V) s m = simSend (retable T Hb s) m := by
  rcases s with ⟨v, u, y, rph, sph, rout, sout⟩
  cases sph <;> cases m <;> try rfl
  unfold simSend sendDecide
  rw [map_bind]
  congr 1
  funext st
  split <;> rfl


private theorem recvRetable {V : Type} (T : P.Table) (Hb : P.BindTable) (s : SimSt P)
    (m : Flight P) :
    Prod.map id (retable T Hb) <$> simRecv (V := V) s m = simRecv (retable T Hb s) m := by
  rcases s with ⟨v, u, y, rph, sph, rout, sout⟩
  cases rph <;> cases m <;> try rfl
  · unfold simRecv recvDecide
    rw [map_bind]
    congr 1
    funext st
    split <;> rfl


private theorem mapReplyRetable {m : Type → Type} [Functor m] [LawfulFunctor m]
    {α β S : Type} (f : α → β) (g : S → S) {p p' : m (α × S)}
    (h : Prod.map id g <$> p = p') :
    Prod.map id g <$> (Prod.map f id <$> p) = Prod.map f id <$> p' := by
  rw [← h, Functor.map_map, Functor.map_map]
  rfl

/-- A delivery in the table-free state has the original simulator's action for every pair
of tables. This includes the ideal status queries and the delivery of the receiver's output. -/
theorem deliver_retable (T : P.Table) (Hb : P.BindTable) (s : SimSt P) (i : Fin 2) :
    Prod.map id (retable T Hb) <$> simNet (.deliver i) s =
      simNet (.deliver i) (retable T Hb s) := by
  rcases s with ⟨v, u, y, rph, sph, rout, sout⟩
  by_cases hi : i = 0
  · cases rout <;> simp only [simNet, ite_eq_left hi, retable, PassiveSt.erase, PassiveSt.attach]
    · rfl
    · apply mapReplyRetable
      apply sendRetable
  · cases rph <;> cases sout <;>
      simp only [simNet, ite_eq_right hi, retable, PassiveSt.erase, PassiveSt.attach] <;> try rfl
    all_goals
      apply mapReplyRetable
      apply recvRetable

variable [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Draw only the private coins at simulator initialization. -/
noncomputable def passiveCoins (encS : ProbComp P.EncCoins) (H : RowHiding P) :
    ProbComp (PassiveCoins H) := do
  let n ← ProbComp.uniform (FirstNonce P)
  let ρ ← ProbComp.uniform P.Seed
  let ab ← ProbComp.uniform P.OutSeed
  let sc ← sendCoinsS P encS
  let tl ← ProbComp.uniform (P.Row → ZMod 2 → H.Tail)
  let W ← ProbComp.uniform (P.Check → ZMod 2 → ZMod 2)
  return ⟨n, ρ, ab, sc, tl, W⟩

end QromOT.BatchOTq.Compact
