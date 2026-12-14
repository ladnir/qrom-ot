import QromOT.Security.FiatShamir.Passive.Init

/-! # A common state for the scheduled passive executions -/
noncomputable section
namespace QromOT.BatchOT.FS.PassiveExchange
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Passive (W0PState w0pNetC W₀P)
open ReceiverExchange (RSpec4 OuterRep)
variable {P : Params}

inductive Progress (P : Params)
  | fresh (choice : Option P.Choice) (pairs : Option P.Pairs)
  | active (v : Cursor P)

def Progress.cursor : Progress P → Cursor P
  | .fresh c m => ⟨.start,c,m⟩
  | .active v => v

def project (s : Tape P × Progress P) := realState s.1 s.2.cursor

def placeInner (s : Tape P × Progress P) : Cache P × W0PState P :=
  match s.2 with
  | .fresh c m => (.fresh s.1.H,initial s.1.T s.1.G s.1.r s.1.s c m)
  | .active v => (.ready (ready s.1 v),innerState s.1 v)

def Progress.input (w : Progress P) (i : Fin 2) (x : BatchInput P) : Progress P :=
  let v := (receiveInput i x w.cursor).2
  match w with
  | .fresh .. => .fresh v.choice v.pairs
  | .active _ => .active v

def after (t : Tape P) (w : Progress P) : SenderSim.RPort P → Progress P
  | .inl (i,x) => w.input i x
  | .inr (.inl _) => w
  | .inr (.inr (.deliver i)) => .active (advance t i w.cursor).2
  | .inr (.inr _) => .active w.cursor

private theorem input_cursor (w : Progress P) (i : Fin 2) (x : BatchInput P) :
    (w.input i x).cursor = (receiveInput i x w.cursor).2 := by
  cases w with
  | active => rfl
  | fresh c m => rcases fin_two_cases i with rfl | rfl <;> cases x <;> rfl

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

def real (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ) :=
  (protocol P encS keyS κ ∅).routeCorrupt ∅

def common (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty (SenderSim.RL P) (RSpec4 P) where
  State := Tape P × Progress P
  init := (fun t => (t,Progress.fresh none none)) <$> sampleTape encS keyS
  handle q := fun s => (fun a => (a.1,(s.1,after s.1 s.2 q))) <$> ((real encS keyS κ).handle q).run (project s)

theorem commonReal (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts W (SenderSim.RL P) (RSpec4 P)) α) (ψ : DeviceState (Wires.card W) Ref Unit) :
    (common encS keyS κ).run Z ψ = (real encS keyS κ).run Z ψ := by
  apply QMachine.run_eq_of_map _ _ project
  · change (real encS keyS κ).init.eval = PMF.map (project (P := P)) (_ : PMF (Tape P × Progress P))
    erw [ProbComp.eval_map,PMF.map_comp]
    exact realInit encS keyS κ
  · rintro (⟨i,x⟩ | ⟨i,x⟩ | q) ⟨t,w⟩
    · simp only [common,StateT.run,Functor.map_map]
      have h := realInput t i x w.cursor
      change pure ((party ∅ i x (realState t w.cursor)).1,realState t (w.input i x).cursor) =
        (pure (party ∅ i x (realState t w.cursor)) : ProbOracleComp _ _)
      rw [input_cursor,h]
      rfl
    · rcases fin_two_cases i with rfl | rfl <;> rfl
    · cases q with
      | deliver i =>
        change pure (Sum.inr ((if i = 0 then senderStep (realState t w.cursor) else receiverStep true (realState t w.cursor)).1),
          realState t (advance t i w.cursor).2) = (pure _ : ProbOracleComp _ _)
        have h := realDelivery t i w.cursor
        rcases fin_two_cases i with rfl | rfl
        · change pure (Sum.inr _,_) = (pure (Sum.inr (senderStep (realState t w.cursor)).1,(senderStep (realState t w.cursor)).2) : ProbOracleComp _ _)
          dsimp at h ⊢
          erw [h]
          rfl
        · change pure (Sum.inr _,_) = (pure (Sum.inr (receiverStep true (realState t w.cursor)).1,(receiverStep true (realState t w.cursor)).2) : ProbOracleComp _ _)
          dsimp at h ⊢
          erw [h]
          rfl
      | inject i m => rcases fin_two_cases i with rfl | rfl <;> rfl
      | read _ | main | bind | first | challenge => rfl

end QromOT.BatchOT.FS.PassiveExchange
