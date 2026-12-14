import EchoOT.BatchOT.Global.M6SimQPTExplicitReadLive

/-! # Compare live sparse traces to deterministic table reads -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact AuthenticatedLayout SessionRouting
open ReceiverPhysicalTrigger (StockReg Size)
open M6SimQPT
open M6HonestQPTSparse (Entry table)
open AuthenticatedForward (SetupState)

variable {P : Params}

def traceValues (T : P.Table) (xs : List P.Addr) (t : List (Entry P)) : List (Entry P) :=
  xs.foldl (fun acc x => ⟨x,T x⟩ :: acc) t

def tableReply (T : P.Table) (Hb : P.BindTable) : (q : _) → ROPorts P Empty q
  | .inl ⟨_,_,.unitary _⟩ => ()
  | .inl ⟨_,e,.measure⟩ => fun i => (e i).elim
  | .inr ⟨.mainRead x,_⟩ => T x
  | .inr ⟨.bindRead x,_⟩ => Hb x
  | .inr ⟨.mainQuery,_⟩ => ()
  | .inr ⟨.bindQuery,_⟩ => ()

def pureTable (T : P.Table) (Hb : P.BindTable) : Machine OracleSpec.empty (ROPorts P Empty) where
  State := Unit
  init := pure ()
  handle q _ := pure (tableReply T Hb q,())

theorem pureTable_answers (T : P.Table) (Hb : P.BindTable) :
    AnswersReads (pureTable T Hb) T Hb () :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem pureTable_readTape (T : P.Table) (Hb : P.BindTable)
    (xs : List P.Addr) (t : List (Entry P)) :
    (pureTable T Hb).runFrom
      (readTape (fun x => EchoOT.BatchOTq.readMain (V := Empty) x) xs t) () =
      pure (traceValues T xs t,()) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    unfold readTape traceValues
    rw [Machine.runFrom_bind]
    change (pure (T x,()) >>= _) = _
    rw [pure_bind]
    exact ih (⟨x,T x⟩ :: t)

theorem pureTable_readList (T : P.Table) (Hb : P.BindTable)
    (d : P.Table) (xs : List P.Addr) (t : List (Entry P)) :
    (pureTable T Hb).runFrom (readList xs (table d t)) () =
      pure (table d (traceValues T xs t),()) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    unfold readList traceValues
    rw [Machine.runFrom_bind]
    change (pure (T x,()) >>= _) = _
    rw [pure_bind]
    exact ih (⟨x,T x⟩ :: t)

theorem pureTable_readEval {β : Type} (T : P.Table) (Hb : P.BindTable)
    (d : P.Table) (S₁ : Finset P.Addr) (S₂ : P.Table → Finset P.Addr)
    (f : P.Table → β) :
    let t := traceValues T (readOrder S₁) []
    let u := traceValues T (readOrder (S₂ (table d t))) t
    (pureTable T Hb).runFrom (readEval d S₁ S₂ f) () = pure (f (table d u),()) := by
  unfold readEval readSet
  rw [Machine.runFrom_bind]
  change ((pureTable T Hb).runFrom (readList (readOrder S₁) (table d [])) () >>= _) = _
  rw [pureTable_readList,pure_bind]
  dsimp only
  rw [Machine.runFrom_bind,pureTable_readList,pure_bind,Machine.runFrom_pure]

theorem receiverF4_trace [Nonempty P.Offset] (T : P.Table) (Hb : P.BindTable)
    (d : P.Table) (encS : ProbComp P.EncCoins)
    (r : P.Row → P.L) (η : P.Salt) (ξ : Receiver.Glue.RCoin P)
    (K : P.Flight1) (ρ : P.Seed) (o : P.Check → ZMod 2) :
    let t := traceValues T (readOrder (packetReads K ∪ tagReads ρ)) []
    let u := traceValues T (readOrder (packetReads₂ K (table d t) ∪ receiverTagCells r η ρ (table d t))) t
    ((Receiver.Glue.rowsPart P encS).pkt (table d u) r η ξ K ρ,
      Receiver.HiddenSpike.tagsO r η (table d u) o ρ) =
      ((Receiver.Glue.rowsPart P encS).pkt T r η ξ K ρ, Receiver.HiddenSpike.tagsO r η T o ρ) := by
  have h := runFrom_receiverF4With (pureTable_answers T Hb) d encS r η ξ K ρ o
  rw [receiverF4With, pureTable_readEval] at h
  injection h with hp
  exact congrArg Prod.fst hp

theorem receiverF6_trace (T : P.Table) (Hb : P.BindTable)
    (d : P.Table) (r : P.Row → P.L) (ζ : P.OutSalt) (f5 : P.Flight5)
    (oM : Fin P.n → P.M) (v : P.Output) :
    let t := traceValues T (readOrder (receiverOutCells r ζ f5)) []
    Receiver.Sim.simF6 r ζ (table d t) f5 oM v = Receiver.Sim.simF6 r ζ T f5 oM v := by
  have h := runFrom_receiverF6With (pureTable_answers T Hb) d r ζ f5 oM v
  rw [receiverF6With, pureTable_readEval] at h
  have he : readOrder (∅ : Finset P.Addr) = [] := by simp [readOrder]
  rw [he] at h
  injection h with hp
  exact congrArg (fun p => p.1.2) hp

variable {Sid W Ref : Type} [Session Sid] [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    [Nonempty P.Table] [Nonempty P.Seed]

theorem receiver_live_readTape (d : Defaults P) (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (xs : List P.Addr) (t : List (Entry P)) (ot : BatchState P) (g : SetupState P Sid)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    evalReceiver sid k e (readTape (M6SimQPTExplicit.readMain d sid) xs t) ot g ρ =
      PMF.pure ((traceValues (unpack g.lookup sid).main xs t,(ot,g)),zeroExtend ρ (Size P Sid)) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    rw [readTape,receiver_live_bind,receiver_live_main,PMF.pure_bind]
    exact ih (⟨x,(unpack g.lookup sid).main x⟩ :: t)

end EchoOT.BatchOT.Global.M6SimQPTExplicit
