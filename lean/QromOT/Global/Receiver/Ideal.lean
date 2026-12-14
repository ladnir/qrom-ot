import QromOT.Global.Receiver.RuntimeStock
import QromOT.Security.FiatShamir.Receiver.Exchange

/-! # The fully tabulated corrupt-receiver ideal controller -/

noncomputable section
namespace QromOT.BatchOT.Global.ReceiverIdeal

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact Programmable
open QromOT.BatchOTq.Receiver.Sim (FQ FRep)

variable {P : Params}

/-- The local controller's programmed binding cell is part of the table
exposed by the global endpoint. The other three domains are the base tables. -/
def currentTables (T : FixedTables.Tables P) (mem : ReceiverRuntime.Memory P) :
    FixedTables.Tables P :=
  {T with bind := mem.core.programmed.elim T.bind (fun p => Function.update T.bind p mem.core.h)}

abbrev Data (P : Params) := ReceiverRuntime.Memory P × BatchState P

/-- A private functionality call uses the corruption-routed OT port.
The separate external party port accepts precisely the other parties. -/
def idealStep (q : FQ P) (s : BatchState P) : FRep P × BatchState P :=
  match q with
  | .inl (i,x) =>
    if i ∈ ({1} : Finset (Fin 2)) then
      let r := inputStep i x s
      (.inl r.1,r.2)
    else (.inl none,s)
  | .inr b =>
    let r := backdoorStep b s
    (.inr r.1,r.2)

def partyStep (i : Fin 2) (x : BatchInput P) (s : BatchState P) :
    Option (OTOutput P.Output) × BatchState P :=
  if i ∈ ({1} : Finset (Fin 2)) then (none,s) else inputStep i x s

/-- The classical evaluator for the actual receiver core. Its unused coherent
branches have empty lent wires. The finite receiver read programs use the
typed read branches. -/
def algebraic (T : FixedTables.Tables P) :
    (q : QOp Empty ⊕ (Σ g, ReceiverCore.Lend P g ↪ Empty)) →
      BatchState P → PMF (ReceiverCore.Ports P Empty q × BatchState P)
  | .inl ⟨_,_,.unitary _⟩,s => PMF.pure ((),s)
  | .inl ⟨_,_,.measure⟩,s => PMF.pure (0,s)
  | .inr ⟨.inl q,_⟩,s => PMF.pure (idealStep q s)
  | .inr ⟨.inr (.inl (.read x)),_⟩,s => PMF.pure (T.main x,s)
  | .inr ⟨.inr (.inr (.read x)),_⟩,s => PMF.pure (T.bind x,s)
  | .inr ⟨.inr (.inl (.query _)),_⟩,s => PMF.pure ((),s)
  | .inr ⟨.inr (.inr (.query _)),_⟩,s => PMF.pure ((),s)

variable [Nonempty P.Table] [Nonempty P.Offset]

def send (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P)
    (mem : ReceiverCore.Memory P) (ot : BatchState P) (f : Flight P) :
    PMF (NetR P × ReceiverCore.Memory P × BatchState P) :=
  (ProbOracleComp.runWith (algebraic T)
    (ReceiverCore.send encS {mem with rOut := some f} f) ot).map
      (fun ((r,m),b) => (r,m,b))

def process (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P)
    (mem : ReceiverCore.Memory P) (ot : BatchState P) (m : FS.Message P) :
    PMF (Option (FS.Message P) × ReceiverCore.Memory P × BatchState P) :=
  (send encS T mem ot (FS.ReceiverExchange.encode m)).bind fun (r,s,b) =>
    match m,r with
    | .keys K,some (.f2 h) =>
      (send encS T s b (.f3 (T.challenge (T.first K,h)))).map
        (fun (out,u,c) => (out.bind FS.ReceiverExchange.decode,u,c))
    | _,_ => PMF.pure (r.bind FS.ReceiverExchange.decode,s,b)

/-- This schedule has the same observable classical ports as the physical
runtime. The gate layer evaluates the four domains of currentTables. -/
def classical (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P) :
    ReceiverRuntime.Schedule P → Data P →
      PMF (Option (FS.Message P) × Data P)
  | .deliver i,(s,ot) =>
    if i = 0 then match s.inbox with
      | none => PMF.pure (none,s,ot)
      | some m => (process encS T s.core ot m).map
          (fun (r,core,b) => (r,{s with core := core},b))
    else PMF.pure (none,s,ot)
  | .inject i m,(s,ot) =>
    if i = 1 then (process encS T s.core ot m).map
      (fun (r,core,b) => (r,⟨core,some m⟩,b))
    else PMF.pure (none,s,ot)
  | .read i,(s,ot) =>
    PMF.pure ((if i = 0 then s.core.out.bind FS.ReceiverExchange.decode else s.inbox),s,ot)

omit [Nonempty P.Table] [Nonempty P.Offset] in
theorem local_schedule_decode_encode (m : FS.Message P) :
    FS.ReceiverExchange.decode (FS.ReceiverExchange.encode m) = some m := by
  cases m <;> rfl

omit [Nonempty P.Table] [Nonempty P.Offset] in
theorem offer_step (m : P.Pairs) (ot : BatchState P) :
    partyStep 0 (.send m) ot =
      (none,if ot.senderMsgs.isNone then {ot with senderMsgs := some m} else ot) := by
  simp [partyStep, inputStep]
  split <;> rfl

omit [Nonempty P.Table] [Nonempty P.Offset] in
theorem sender_ready (ot : BatchState P) :
    Receiver.Sim.ready (idealStep (.inr .query) ot).1 = ot.senderMsgs.isSome := rfl

/-- A correction received before the honest offer has no payload and keeps
the phase unchanged. The message is retained for retry by the scheduler. -/
theorem send_correction_without_offer (encS : ProbComp P.EncCoins) (T : FixedTables.Tables P)
    (s : ReceiverCore.Memory P) (t : BatchState P) (u : P.Flight5)
    (hp : s.phase = .wait5) (hm : t.senderMsgs = none) :
    send encS T s t (.f5 u) = PMF.pure (none,{s with rOut := some (.f5 u)},t) := by
  simp only [send, ReceiverCore.send, hp, ProbOracleComp.runWith_bind, ReceiverCore.ideal,
    ProbOracleComp.runWith_query, Receiver.Sim.noWires, algebraic, idealStep, backdoorStep,
    PMF.pure_bind, Receiver.Sim.ready, BatchState.status, hm, Option.isSome_none, Bool.false_eq_true,
    ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]


variable {Sid : Type} [Session Sid] [DecidableEq Sid]

/-- The global table is the base bank with the local controller's one pending
overwrite materialized at its SID. Registration tracks that same packet. -/
def related (T : Sid → FixedTables.Tables P) (sid : Sid) (m : ReceiverRuntime.Memory P)
    (g : State P Sid) : Prop :=
  g.tables = Function.update T sid (currentTables (T sid) m) ∧
  g.registered sid = m.core.programmed.map (fun _ => .receiver) ∧
  g.spent sid = m.core.programmed.isSome

omit [Session Sid] [Nonempty P.Table] [Nonempty P.Offset] in
theorem related_unprogrammed (T : Sid → FixedTables.Tables P) (sid : Sid)
    (m : ReceiverRuntime.Memory P) (h : m.core.programmed = none) :
    related T sid m {tables := T} := by
  simp [related, currentTables, h, Function.update_eq_self]

omit [Session Sid] [Nonempty P.Table] [Nonempty P.Offset] in
theorem related_install (T : Sid → FixedTables.Tables P) (sid : Sid)
    (m : ReceiverRuntime.Memory P) (g : State P Sid) (f4 : P.Flight4)
    (h : m.core.programmed = none) (hr : related T sid m g) :
    let r := installFresh g sid (.receiver f4.1 m.core.h)
    r.1 = true ∧ related T sid {m with core := ReceiverWriteSource.afterF4 m.core f4} r.2 := by
  obtain ⟨ht,hr,hs⟩ := hr
  simp only [h, Option.map_none, Option.isSome_none] at hr hs
  have hrt : (register g sid .receiver).2.registered sid = some .receiver := by
    simp [register, hr]
  have hst : (register g sid .receiver).2.spent sid = false := by
    simp [register, hr, hs]
  dsimp only
  rw [installFresh_success _ _ _ hr hs]
  erw [program_at _ _ (.receiver f4.1 m.core.h) hrt hst]
  simp only [related, currentTables, ReceiverWriteSource.afterF4, Option.elim_some,
    Option.map_some, Option.isSome_some, Function.update_self, true_and]
  rw [register_tables, ht]
  simp [currentTables, Programmable.Batch.apply, h, hrt]


variable [Nonempty P.Seed]

omit [DecidableEq Sid] in
/-- Corrections in the stock simulator use precisely the same checked core
source, including its status query, choice, delivery, poll, and pad reads.
The programming continuation is confined to an accepted key activation. -/
theorem runtime_correction (sid : Sid) (encS : ProbComp P.EncCoins)
    (s : ReceiverCore.Memory P) (u : P.Flight5) :
    ReceiverRuntime.process sid encS s (.correction u) = (do
      let (out,m) ← ProbOracleComp.simulate (ReceiverRuntime.coreInterpret sid)
        (ReceiverCore.send encS {s with rOut := some (.f5 u)} (.f5 u))
      pure (out.bind FS.ReceiverExchange.decode,m)) := rfl

/-- Ordinary parties use the native status state throughout the global
execution, including offers before or after the simulator's response. -/
theorem stock_offer (sid : Sid) (encS : ProbComp P.EncCoins) [Nonempty P.Salt] [Nonempty P.OutSalt]
    (κ : ℕ) (m : P.Pairs) (s : ReceiverRuntimeStock.StockState P Sid) :
    (((ReceiverRuntimeStock.stock sid encS κ).handle (.inl (.inl (0,.send m)))).run s) =
      let r := partyStep 0 (.send m) s.1.2
      pure (r.1,((s.1.1,r.2),s.2)) := by
  rw [ReceiverRuntimeStock.stock_party]
  simp [partyStep]; rfl

end QromOT.BatchOT.Global.ReceiverIdeal
