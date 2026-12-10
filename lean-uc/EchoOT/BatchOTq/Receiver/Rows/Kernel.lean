module

public import EchoOT.BatchOTq.Receiver.Rows.Record

/-!
# Kernel steps between row worlds

`row_run_eq`: a copy of `Bind.flat_run_eq` for the row worlds (`rowWorld`, state `RState`). A
kernel step whose kernel draws `z ∼ ν` and fills it into the state reduces to the sender steps,
the party inputs and the initial laws. The proofs are those of `Bind.flat_run_eq`, with `BState`
replaced by `RState` and the gate `BState.gate` by `RState.Hb`.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Receiver.Rows

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum EchoOT.BatchOTq.Receiver.Bind

variable {P : Params}

section RowKernel

variable {Z : Type} (send₁ send₂ : RState P → Flight P → ProbComp (NetR P × RState P))
  (Inv : RState P → Prop) (ν : PMF Z) (fill : RState P → Z → RState P)

/-- A classical call that changes nothing on both sides. -/
theorem rnoop_fill (s : RState P) {ρ : Type} (r : ρ) :
    (ν.bind fun z => (pure (r, fill s z) : ProbComp (ρ × RState P)).eval) =
      (pure (r, s) : ProbComp (ρ × RState P)).eval.bind fun x => ν.map fun z => (x.1, fill x.2 z) :=
          by
  simp only [ProbComp.eval_pure, PMF.pure_bind]
  rfl

/-- The classical network calls, from the sender step. -/
theorem rNetP_fill
    (hrOut : ∀ s z, (fill s z).rOut = s.rOut) (hout : ∀ s z, (fill s z).out = s.out)
    (hset : ∀ s z r, fill { s with rOut := r } z = { fill s z with rOut := r })
    (hsetInv : ∀ s r, Inv s → Inv { s with rOut := r })
    (hsend : ∀ s m, Inv s → (ν.bind fun z => (send₁ (fill s z) m).eval) =
      (send₂ s m).eval.bind fun x => ν.map fun z => (x.1, fill x.2 z))
    (q : NetQ P) (s : RState P) (hs : Inv s) :
    (ν.bind fun z => (rNetP send₁ q (fill s z)).eval) =
      (rNetP send₂ q s).eval.bind fun x => ν.map fun z => (x.1, fill x.2 z) := by
  rcases q with i | i | ⟨i, m⟩ | c
  · simp only [rNetP]
    split_ifs
    · rcases hr : s.rOut with _ | m
      · simp only [hrOut, hr]
        exact rnoop_fill ν fill s none
      · simp only [hrOut, hr]
        exact hsend s m hs
    · exact rnoop_fill ν fill s none
  · simp only [rNetP, hout, hrOut]
    exact rnoop_fill ν fill s _
  · simp only [rNetP]
    split_ifs
    · exact rnoop_fill ν fill s none
    · simp only [← hset]
      exact hsend _ m (hsetInv s _ hs)
  · exact rnoop_fill ν fill s none

/-- The invariant is kept by the classical network calls. -/
theorem rNetP_keep (hsetInv : ∀ s r, Inv s → Inv { s with rOut := r })
    (hkeep : ∀ s m, Inv s → ∀ x ∈ (send₂ s m).eval.support, Inv x.2)
    (q : NetQ P) (s : RState P) (hs : Inv s) :
    ∀ x ∈ (rNetP send₂ q s).eval.support, Inv x.2 := by
  rcases q with i | i | ⟨i, m⟩ | c
  · simp only [rNetP]
    split_ifs
    · rcases hr : s.rOut with _ | m
      · simp [hs]
      · exact hkeep s m hs
    · simp [hs]
  · simp [rNetP, hs]
  · simp only [rNetP]
    split_ifs
    · simp [hs]
    · exact hkeep _ m (hsetInv s _ hs)
  · simp [rNetP, hs]

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **A kernel step between two row worlds** whose kernel draws `z ∼ ν` and fills it into the
state (`fill`), leaving the corrupted receiver's flight, the sender's last flight, the main table
and (under `Inv`) the packet hash alone. It reduces to the sender steps (`hsend`), the party
inputs (`hin`) and the initial laws (`hinit`). Copy of `Bind.flat_run_eq`. -/
theorem row_run_eq {WZ : Type} [Wires WZ] (init₁ init₂ : ProbComp (RState P))
    (hrOut : ∀ s z, (fill s z).rOut = s.rOut) (hout : ∀ s z, (fill s z).out = s.out)
    (hset : ∀ s z r, fill { s with rOut := r } z = { fill s z with rOut := r })
    (hT : ∀ s z, (fill s z).T = s.T) (hgate : ∀ s z, Inv s → (fill s z).Hb = s.Hb)
    (hin : ∀ i x s z, Inv s → rInput i x (fill s z) = ((rInput i x s).1, fill (rInput i x s).2 z))
    (hinInv : ∀ i x s, Inv s → Inv (rInput i x s).2)
    (hsetInv : ∀ s r, Inv s → Inv { s with rOut := r })
    (hsend : ∀ s m, Inv s → (ν.bind fun z => (send₁ (fill s z) m).eval) =
      (send₂ s m).eval.bind fun x => ν.map fun z => (x.1, fill x.2 z))
    (hkeep : ∀ s m, Inv s → ∀ x ∈ (send₂ s m).eval.support, Inv x.2)
    (hinit : init₁.eval = init₂.eval.bind fun s => ν.map (fill s))
    (hinitInv : ∀ s ∈ init₂.eval.support, Inv s)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (rowWorld P init₁ send₁).run Y ρ = (rowWorld P init₂ send₂).run Y ρ := by
  refine QMachine.run_eq_of_kernel (rowWorld P init₁ send₁) (rowWorld P init₂ send₂) Inv
    (fun s => ν.map (fill s)) (fun q s hs => ?step) (fun q s hs => ?keep) hinit hinitInv Y ρ
  case step =>
    have h : KStep (rowWorld P init₁ send₁) (rowWorld P init₂ send₂)
        (fun s => ν.map (fill s)) q s := by
      rcases q with ⟨i, x⟩ | y | q
      · refine kstep_sample (rowWorld P init₁ send₁) (rowWorld P init₂ send₂) ν fill (.inl (i, x))
          s id (fun s₁ => pure (rInput i x s₁)) (pure (rInput i x s)) (fun _ => rfl) rfl ?_
        simp only [hin i x s _ hs]
        exact rnoop_fill ν fill (rInput i x s).2 (rInput i x s).1
      · refine kstep_sample (rowWorld P init₁ send₁) (rowWorld P init₂ send₂) ν fill
          (.inr (.inl y)) s id (fun s₁ => pure (Sum.inl none, s₁))
          (pure (Sum.inl none, s)) (fun _ => rfl) rfl ?_
        exact rnoop_fill ν fill s _
      · rcases q with i | i | ⟨i, m⟩ | c
        · exact kstep_sample (rowWorld P init₁ send₁) (rowWorld P init₂ send₂) ν fill
            (.inr (.inr (.deliver i))) s Sum.inr
            (rNetP send₁ (.deliver i)) (rNetP send₂ (.deliver i) s) (fun _ => rfl) rfl
            (rNetP_fill send₁ send₂ Inv ν fill hrOut hout hset hsetInv hsend _ s hs)
        · exact kstep_sample (rowWorld P init₁ send₁) (rowWorld P init₂ send₂) ν fill
            (.inr (.inr (.read i))) s Sum.inr
            (rNetP send₁ (.read i)) (rNetP send₂ (.read i) s) (fun _ => rfl) rfl
            (rNetP_fill send₁ send₂ Inv ν fill hrOut hout hset hsetInv hsend _ s hs)
        · exact kstep_sample (rowWorld P init₁ send₁) (rowWorld P init₂ send₂) ν fill
            (.inr (.inr (.inject i m))) s Sum.inr
            (rNetP send₁ (.inject i m)) (rNetP send₂ (.inject i m) s) (fun _ => rfl) rfl
            (rNetP_fill send₁ send₂ Inv ν fill hrOut hout hset hsetInv hsend _ s hs)
        · rcases c with _ | _
          · refine kstep_query (rowWorld P init₁ send₁) (rowWorld P init₂ send₂) ν fill
              (.inr (.inr (.ro .mainQuery))) s
              (mainGateOp P s.T Function.Embedding.inr) (Sum.inr none) (fun z => ?_) rfl
            change rNet send₁ (.ro .mainQuery) (fill s z) = _
            simp only [rNet]
            rw [hT s z]
            rfl
          · refine kstep_query (rowWorld P init₁ send₁) (rowWorld P init₂ send₂) ν fill
              (.inr (.inr (.ro .bindQuery))) s
              (bindGateOp P s.Hb Function.Embedding.inr) (Sum.inr none) (fun z => ?_) rfl
            change rNet send₁ (.ro .bindQuery) (fill s z) = _
            simp only [rNet]
            rw [hgate s z hs]
            rfl
    intro τ oracle t
    refine (h oracle t).trans ?_
    congr 1
  case keep =>
    change KKeep (rowWorld P init₂ send₂) Inv q s
    rcases q with ⟨i, x⟩ | y | q
    · exact keep_pure (rowWorld P init₂ send₂) Inv (.inl (i, x)) s (rInput i x s).1
        (rInput i x s).2 rfl (hinInv i x s hs)
    · exact keep_pure (rowWorld P init₂ send₂) Inv (.inr (.inl y)) s (Sum.inl none) s rfl hs
    · rcases q with i | i | ⟨i, m⟩ | c
      · refine keep_sample (rowWorld P init₂ send₂) Inv (.inr (.inr (.deliver i))) s Sum.inr
          (rNetP send₂ (.deliver i) s) rfl ?_
        exact rNetP_keep send₂ Inv hsetInv hkeep _ s hs
      · refine keep_sample (rowWorld P init₂ send₂) Inv (.inr (.inr (.read i))) s Sum.inr
          (rNetP send₂ (.read i) s) rfl ?_
        exact rNetP_keep send₂ Inv hsetInv hkeep _ s hs
      · refine keep_sample (rowWorld P init₂ send₂) Inv (.inr (.inr (.inject i m))) s Sum.inr
          (rNetP send₂ (.inject i m) s) rfl ?_
        exact rNetP_keep send₂ Inv hsetInv hkeep _ s hs
      · rcases c with _ | _
        · exact keep_query (rowWorld P init₂ send₂) Inv (.inr (.inr (.ro .mainQuery))) s
            (mainGateOp P s.T Function.Embedding.inr) (Sum.inr none) rfl hs
        · exact keep_query (rowWorld P init₂ send₂) Inv (.inr (.inr (.ro .bindQuery))) s
            (bindGateOp P s.Hb Function.Embedding.inr) (Sum.inr none) rfl hs

end RowKernel

end EchoOT.BatchOTq.Receiver.Rows
