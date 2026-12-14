import EchoOT.BatchOT.Global.PassiveLocalState

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.PassiveLocal
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact FixedTables Programmable FS FS.ReceiverExchange
open EchoOT.BatchOTq.Passive Receiver.Rows SimP
open PassiveRuntime (Phase Active)
open ReceiverRuntime (Schedule)
variable {P : Params}

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

private def deliver {V : Type} (i : Fin 2) (s : SimSt P) (f : BatchState P) :
    ProbOracleComp (ClosedPorts V) (RoutedNetR (OTOutput P.Output) (NetR P) × SimSt P × BatchState P) :=
  let fallback := Equiv.prodAssoc _ _ _ <$> ProbOracleComp.sample (spec := ClosedPorts V) (idealNet (.deliver i) s f)
  if i = 0 then match s.sph,s.rout with
    | .wait1,some (.f1 _) =>
      pure (.inr (some (.f2 s.v.h)),{s with sph := .wait3,sout := some (.f2 s.v.h)},f)
    | .wait3,some (.f3 _) =>
      pure (.inr (some (.f4 (s.v.L,s.v.tg))),{s with sph := .wait5,sout := some (.f4 (s.v.L,s.v.tg))},f)
    | _,_ => fallback
  else match s.rph,s.sout with
    | .start,_ => pure (.inr (some (.f1 s.v.f1)),{s with rph := .wait2,rout := some (.f1 s.v.f1)},f)
    | .wait2,some (.f2 _) => pure (.inr (some (.f3 s.v.ρ)),{s with rph := .wait4,rout := some (.f3 s.v.ρ)},f)
    | _,_ => fallback

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem deliver_eq {V : Type} (i : Fin 2) (s : SimSt P) (f : BatchState P) :
    Equiv.prodAssoc _ _ _ <$> ProbOracleComp.sample (spec := ClosedPorts V) (idealNet (.deliver i) s f) =
      deliver i s f := by
  unfold deliver
  split <;> split <;> try rfl
  all_goals simp_all [idealNet,idealSend,idealRecv]

def inner (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ) :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) :=
  { WidP P encS H κ with
    handle := fun q s => match q with
      | .inr (.inr (.deliver i)) => deliver i s.1 s.2
      | other => ((WidP P encS H κ).handle other).run s }

private theorem inner_eq (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ) :
    (WidP P encS H κ).handle = (inner encS H κ).handle := by
  funext q s
  rcases q with _ | _ | nq
  · rfl
  · rfl
  cases nq with
  | deliver i => exact (widP_handle_net encS H κ _ s.1 s.2).trans ((congrArg _ (runFrom_simNet_deliver κ i _ s.1 s.2)).trans (deliver_eq i s.1 s.2))
  | read | inject | ro => rfl

theorem raw_inner (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ)
    (q : FS.SenderSim.RPort P) (s : FS.PassiveExchange.Cache P × SimSt P × BatchState P) :
    (((PassiveView.raw encS H κ).handle q).run s) = (((
      (FS.PassiveExchange.adapter (P := P)).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
      (inner encS H κ)).handle q).run s := by
  let applyH (f : (j : (Fin 2 × BatchInput P) ⊕ RoutedNetQ 2 (BatchInput P) (NetQ P)) → StateT (SimSt P × BatchState P)
    (ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ RLend P j) (fun _ : Empty => Empty) OracleSpec.empty)) (RSpec P j)) :
    ProbOracleComp (QPorts (rawReg ⊕ FS.SenderSim.RL P q) (fun _ : Empty => Empty) OracleSpec.empty)
      (FS.ReceiverExchange.RSpec4 P q × (FS.PassiveExchange.Cache P × SimSt P × BatchState P)) :=
    let m : QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) :=
      {State := SimSt P × BatchState P, init := (WidP P encS H κ).init, handle := f}
    let n := (FS.PassiveExchange.adapter (P := P)).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
    (((n.comp m).handle q).run s)
  exact congrArg applyH (inner_eq encS H κ)

theorem party (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ)
    (i : Fin 2) (x : BatchInput P) (T : Tables P) (v : Compact.PassiveView P)
    (p : Option (Phase P)) (f : BatchState P) :
    (((PassiveView.raw encS H κ).handle (.inl (i,x))).run (represent T v p f)) =
       pure ((inputStep i x f).1,represent T v p (inputStep i x f).2) := by
  fin_cases i <;> cases x <;> rfl

theorem routed (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ)
    (i : Fin 2) (x : BatchInput P) (T : Tables P) (v : Compact.PassiveView P)
    (p : Option (Phase P)) (f : BatchState P) :
    (((PassiveView.raw encS H κ).handle (.inr (.inl (i,x)))).run (represent T v p f)) =
       pure (.inl none,represent T v p f) := by rfl

end EchoOT.BatchOT.Global.PassiveLocal
