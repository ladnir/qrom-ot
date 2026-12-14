module

public import QromOT.Security.Passive.SimP.Sim
public import QromOT.Security.Sender.SimS.Ideal

/-!
# Step 7: the ideal execution with `simP` is the final hybrid

With no party corrupted, the ideal execution of `fbatchOT` with the adversary `A` in front of the
simulator `simP P encS H` (`Passive/SimP/Sim.lean`) is `A`, lifted past the party port, in front of
the final hybrid `POuter P encS keyS H PCfg.h6`.

1. The ideal execution is `A.liftRight` in front of one closed machine `WidP P encS H κ`, the
   simulator lifted past the party port composed with the corruption-routed `fbatchOT`
   (`liftRight_comp`, `run_comp_assoc`, as the receiver's `step8` and the sender's `step12S`).
2. `POuter … PCfg.h6` and `WidP` give every program the same law, by `QMachine.run_eq_of_kernel`
   with the deterministic kernel `toP` from the state of `WidP` (the simulator's and `fbatchOT`'s)
   to the state of the hybrid, under the invariant `IInv`.
   * `toP` takes the inputs `σ`, `msgs` from `fbatchOT`, the receiver's output `select msgs σ` once
     the simulated receiver is `done`, the correction `c = u − σ` from the simulator's flight 5,
     and the flight-6 pads `O j s = Y j (s + uⱼ) − msgs j (s + uⱼ)` from its flight 6.
   * The two lazy draws match by a bijection of uniform coins: `c ↦ σ + c` at flight 5
     (`corrEquiv`), `O ↦ (fun j h => msgs j h + O j (h + uⱼ))` at flight 6 (`padEquiv`).
   * `IInv`: `fbatchOT` never aborts; it is delivered exactly when the simulated receiver is
     `done`; the simulator's `u` is set exactly from flight 5 on, and then the receiver's input is
     present; its `y` is set exactly when the simulated sender is `done`, and then the sender's
     input is present; a pending flight 6 has been sent by a `done` sender.

## Main definitions

* `FqP`, `fStepP`: `fbatchOT`'s ideal protocol at `κ` with no party corrupted, and one call of its
  routed network port.
* `idealSend`, `idealRecv`, `idealNet`: the network activations of `WidP`, as samples.
* `WidP`: the closed ideal machine. `toP`, `IInv`: the kernel and the invariant.

## Main results

* `pouter_h6_eq_widP`: `(POuter P encS keyS H (PCfg.h6 P)).run Y ρ = (WidP P encS H κ).run Y ρ`.
* `step7P`: the ideal execution with `simP` is `A.liftRight` in front of `POuter … PCfg.h6`.
-/

@[expose] public section

namespace QromOT.BatchOTq.Passive.SimP

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.Passive QromOT.BatchOT.Passive.Proofs Cslib
  Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Rows (RowHiding)
open QromOT.BatchOTq.Receiver.Sim (FQ FRep FLend FSpec callF noWires lift ready)
open QromOT.BatchOTq.Sender.SimS (recvReady kstepD_sample kstepD_pure kstepD_query keepD_sample)

variable {P : Params}

/-! ### Helpers -/

private theorem zmod2_add_add_cancel (a b : ZMod 2) : a + b + b = a := by
  revert a b; decide

/-- A uniform draw is invariant under a bijection. -/
theorem eval_uniform_eq_map {X : Type} [Fintype X] [Nonempty X] (e : X ≃ X) :
    (ProbComp.uniform X).eval = (ProbComp.uniform X).eval.map e := by
  rw [ProbComp.eval_uniform, Cslib.Probability.PMF.uniformOfFintype_map_equiv]

/-- Two returned values, evaluated: the first is the second, mapped. -/
theorem eval_eq_map_pure {α β : Type} {x : α} {y : β} {f : β → α} (p : ProbComp α)
    (q : ProbComp β) (hp : p = pure x) (hq : q = pure y) (h : x = f y) :
    p.eval = q.eval.map f := by
  rw [hp, hq, ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map, h]

/-- A uniform draw followed by a return, against one changed by a bijection of the coin. -/
theorem uniform_bind_pure_equiv {X β : Type} [Fintype X] [Nonempty X] (e : X ≃ X) (f g : X → β)
    (h : ∀ x, f x = g (e x)) :
    (ProbComp.uniform X).eval.bind (fun x => PMF.pure (f x)) =
      (ProbComp.uniform X).eval.bind (fun x => PMF.pure (g x)) := by
  conv_rhs => rw [eval_uniform_eq_map e]
  rw [PMF.bind_map]
  exact congrArg _ (funext fun x => by rw [h]; rfl)

/-! ### `fbatchOT`, corruption-routed with no party corrupted, one call at a time -/

variable (P) in
/-- The ideal protocol of `fbatchOT` at `κ`, with no party corrupted. -/
noncomputable abbrev FqP (κ : ℕ) :=
  ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol κ ∅

/-- A call of `fbatchOT`'s routed network port, classically, with no party corrupted: a party input
of the adversary is refused; a backdoor query is `backdoorStep`. -/
def fStepP : FQ P → BatchState P → FRep P × BatchState P
  | .inl _, s => (.inl none, s)
  | .inr q, s => (.inr (backdoorStep q s).1, (backdoorStep q s).2)

/-- **A call of the routed network port of `fbatchOT`**, no party corrupted, is `fStepP`. -/
theorem FR_handleP (κ : ℕ) (g : FQ P) (s : BatchState P) :
    (((FqP P κ).routeCorrupt ∅).handle (.inr g)).run s = pure (fStepP g s) := by
  rcases g with ⟨i, x⟩ | q
  · rw [QMachine.routeCorrupt_handle_inr_inl_of_notMem _ _ (Finset.notMem_empty i)]
    rfl
  · rfl

/-- The inner machine of the closed ideal machine, as one simulator activation sees it. -/
noncomputable abbrev FBP (κ : ℕ) {L V : Type} (ρ : (Empty ⊕ Empty) ⊕ L ↪ V) :=
  ((FqP P κ).routeCorrupt ∅).below Empty ρ

/-- **A call of `fbatchOT` by the simulator** is one `fStepP`. -/
theorem runFrom_callFP (κ : ℕ) {L V β : Type} (ρ : (Empty ⊕ Empty) ⊕ L ↪ V) (g : FQ P)
    (k : FRep P → ProbOracleComp (QPorts (Empty ⊕ L) (FLend P) (FSpec P)) β) (s : BatchState P) :
    (FBP κ ρ).runFrom (lift (callF g >>= k)) s =
      (FBP κ ρ).runFrom (lift (k (fStepP g s).1)) (fStepP g s).2 := by
  have h : (FBP κ ρ).runFrom (lift (callF (V := Empty ⊕ L) g)) s = pure (fStepP g s) :=
    (Machine.runFrom_query (FBP κ ρ) _ s).trans (congrArg (ProbOracleComp.simulate _)
      (FR_handleP κ g s))
  refine (Machine.runFrom_bind (FBP κ ρ) (lift (callF g)) (fun a => lift (k a)) s).trans ?_
  exact (congrArg (· >>= _) h).trans (pure_bind _ _)

/-- **A private sample of the simulator** stays a private sample. -/
theorem runFrom_sampleP (κ : ℕ) {L V γ : Type} (ρ : (Empty ⊕ Empty) ⊕ L ↪ V) (X : ProbComp γ)
    (s : BatchState P) :
    (FBP κ ρ).runFrom
      (lift (ProbOracleComp.sample (spec := QPorts (Empty ⊕ L) (FLend P) (FSpec P)) X)) s =
        (fun a => (a, s)) <$> ProbOracleComp.sample X :=
  (congrArg (fun p => (FBP κ ρ).runFrom p s) (ProbOracleComp.simulate_sample _ X)).trans
    (Machine.runFrom_sample _ _ _)

/-! ### The network activations of the closed ideal machine, as samples -/

/-- The simulated sender against `fbatchOT`, as a sample. -/
noncomputable def idealSend (s : SimSt P) (F : BatchState P) (m : Flight P) :
    ProbComp ((NetR P × SimSt P) × BatchState P) :=
  match s.sph, m with
  | .wait1, .f1 _ =>
    pure ((some (.f2 s.v.h), { s with sph := .wait3, sout := some (.f2 s.v.h) }), F)
  | .wait3, .f3 _ =>
    pure ((some (.f4 (s.v.L, s.v.tg)),
      { s with sph := .wait5, sout := some (.f4 (s.v.L, s.v.tg)) }), F)
  | .wait5, .f5 f5 =>
    if F.senderMsgs.isSome then (fun r => (r, F)) <$> sendF6 s f5.2 else pure ((none, s), F)
  | _, _ => pure ((none, s), F)

/-- The simulated receiver against `fbatchOT`, as a sample. -/
noncomputable def idealRecv (s : SimSt P) (F : BatchState P) (m : Flight P) :
    ProbComp ((NetR P × SimSt P) × BatchState P) :=
  match s.rph, m with
  | .wait2, .f2 _ =>
    pure ((some (.f3 s.v.ρ), { s with rph := .wait4, rout := some (.f3 s.v.ρ) }), F)
  | .wait4, .f4 _ =>
    if F.receiverChoice.isSome then (fun r => (r, F)) <$> recvF5 s else pure ((none, s), F)
  | .wait6, .f6 _ => pure ((none, { s with rph := .done }), (backdoorStep .deliver F).2)
  | _, _ => pure ((none, s), F)

/-- A classical network activation of the closed ideal machine, as a sample. -/
noncomputable def idealNet : NetQ P → SimSt P → BatchState P →
    ProbComp ((RoutedNetR (OTOutput P.Output) (NetR P) × SimSt P) × BatchState P)
  | .deliver i, s, F =>
    if i = 0 then
      match s.rout with
      | some m => Prod.map (Prod.map .inr id) id <$> idealSend s F m
      | none => pure ((.inr none, s), F)
    else
      match s.rph with
      | .start =>
        pure ((.inr (some (.f1 s.v.f1)), { s with rph := .wait2, rout := some (.f1 s.v.f1) }), F)
      | _ =>
        match s.sout with
        | some m => Prod.map (Prod.map .inr id) id <$> idealRecv s F m
        | none => pure ((.inr none, s), F)
  | .read i, s, F => pure ((.inr (if i = 0 then s.sout else s.rout), s), F)
  | .inject _ _, s, F => pure ((.inr none, s), F)
  | .ro _, s, F => pure ((.inr none, s), F)

/-- **The simulated sender against `fbatchOT`** is the sample `idealSend`. -/
theorem runFrom_simSend (κ : ℕ) {L V : Type} (ρ : (Empty ⊕ Empty) ⊕ L ↪ V) (s : SimSt P)
    (F : BatchState P) (m : Flight P) :
    (FBP κ ρ).runFrom (lift (simSend (V := Empty ⊕ L) s m)) F =
      ProbOracleComp.sample (idealSend s F m) := by
  obtain ⟨v, u, y, rph, sph, rout, sout⟩ := s
  cases sph with
  | wait5 =>
    cases m with
    | f5 f5 =>
      show (FBP κ ρ).runFrom (lift (sendDecide _ f5.2)) F = _
      rw [sendDecide, runFrom_callFP]
      by_cases hc : F.senderMsgs.isSome = true
      · have hr : ready (fStepP (P := P) (.inr .query) F).1 = true := hc
        simp only [hr, ite_true]
        rw [runFrom_sampleP]
        simp only [idealSend, hc, ite_true, ProbOracleComp.sample_map]
        rfl
      · have hr : ready (fStepP (P := P) (.inr .query) F).1 = false := Bool.eq_false_iff.mpr hc
        have hc' : F.senderMsgs.isSome = false := Bool.eq_false_iff.mpr hc
        simp only [hr, Bool.false_eq_true, ite_false]
        simp only [idealSend, hc', Bool.false_eq_true, ite_false, ProbOracleComp.sample_pure]
        rfl
    | _ => rfl
  | _ => cases m <;> rfl

/-- **The simulated receiver against `fbatchOT`** is the sample `idealRecv`. -/
theorem runFrom_simRecv (κ : ℕ) {L V : Type} (ρ : (Empty ⊕ Empty) ⊕ L ↪ V) (s : SimSt P)
    (F : BatchState P) (m : Flight P) :
    (FBP κ ρ).runFrom (lift (simRecv (V := Empty ⊕ L) s m)) F =
      ProbOracleComp.sample (idealRecv s F m) := by
  obtain ⟨v, u, y, rph, sph, rout, sout⟩ := s
  cases rph with
  | wait4 =>
    cases m with
    | f4 f4 =>
      show (FBP κ ρ).runFrom (lift (recvDecide _)) F = _
      rw [recvDecide, runFrom_callFP]
      by_cases hc : F.receiverChoice.isSome = true
      · have hr : recvReady (fStepP (P := P) (.inr .query) F).1 = true := hc
        simp only [hr, ite_true]
        rw [runFrom_sampleP]
        simp only [idealRecv, hc, ite_true, ProbOracleComp.sample_map]
        rfl
      · have hr : recvReady (fStepP (P := P) (.inr .query) F).1 = false :=
          Bool.eq_false_iff.mpr hc
        have hc' : F.receiverChoice.isSome = false := Bool.eq_false_iff.mpr hc
        simp only [hr, Bool.false_eq_true, ite_false]
        simp only [idealRecv, hc', Bool.false_eq_true, ite_false, ProbOracleComp.sample_pure]
        rfl
    | _ => rfl
  | wait6 =>
    cases m with
    | f6 f6 =>
      show (FBP κ ρ).runFrom (lift (recvOutput _)) F = _
      rw [recvOutput, runFrom_callFP]
      rfl
    | _ => rfl
  | _ => cases m <;> rfl

/-- The simulated sender, its reply on the routed network port, against `fbatchOT`. -/
theorem runFrom_map_simSend (κ : ℕ) {L V : Type} (ρ : (Empty ⊕ Empty) ⊕ L ↪ V) (s : SimSt P)
    (F : BatchState P) (m : Flight P) :
    (FBP κ ρ).runFrom (lift (Prod.map (Sum.inr (α := Option (OTOutput P.Output))) id <$>
        simSend (V := Empty ⊕ L) s m)) F =
      ProbOracleComp.sample (Prod.map (Prod.map .inr id) id <$> idealSend s F m) := by
  refine (congrArg (fun X => (FBP κ ρ).runFrom X F) (ProbOracleComp.simulate_map _ _ _)).trans ?_
  refine (Machine.runFrom_map _ _ _ _).trans ?_
  rw [runFrom_simSend, ProbOracleComp.sample_map]
  rfl

/-- The simulated receiver, its reply on the routed network port, against `fbatchOT`. -/
theorem runFrom_map_simRecv (κ : ℕ) {L V : Type} (ρ : (Empty ⊕ Empty) ⊕ L ↪ V) (s : SimSt P)
    (F : BatchState P) (m : Flight P) :
    (FBP κ ρ).runFrom (lift (Prod.map (Sum.inr (α := Option (OTOutput P.Output))) id <$>
        simRecv (V := Empty ⊕ L) s m)) F =
      ProbOracleComp.sample (Prod.map (Prod.map .inr id) id <$> idealRecv s F m) := by
  refine (congrArg (fun X => (FBP κ ρ).runFrom X F) (ProbOracleComp.simulate_map _ _ _)).trans ?_
  refine (Machine.runFrom_map _ _ _ _).trans ?_
  rw [runFrom_simRecv, ProbOracleComp.sample_map]
  rfl

/-- **`deliver i` of the simulator against `fbatchOT`** is the sample `idealNet`. -/
theorem runFrom_simNet_deliver (κ : ℕ) (i : Fin 2) {V : Type}
    (ρ : (Empty ⊕ Empty) ⊕ LN P (.deliver i) ↪ V) (s : SimSt P) (F : BatchState P) :
    (FBP κ ρ).runFrom (lift (simNet (.deliver i) s)) F =
      ProbOracleComp.sample (idealNet (.deliver i) s F) := by
  obtain ⟨v, u, y, rph, sph, rout, sout⟩ := s
  rcases fin_two_cases i with rfl | rfl
  · cases rout with
    | none => rfl
    | some m => exact runFrom_map_simSend κ ρ _ F m
  · cases rph with
    | start => rfl
    | _ =>
      cases sout with
      | none => rfl
      | some m => exact runFrom_map_simRecv κ ρ _ F m

/-- **`read i` of the simulator against `fbatchOT`** is the sample `idealNet`. -/
theorem runFrom_simNet_read (κ : ℕ) (i : Fin 2) {V : Type}
    (ρ : (Empty ⊕ Empty) ⊕ LN P (.read i) ↪ V) (s : SimSt P) (F : BatchState P) :
    (FBP κ ρ).runFrom (lift (simNet (.read i) s)) F =
      ProbOracleComp.sample (idealNet (.read i) s F) :=
  rfl

/-- **`inject i m` of the simulator against `fbatchOT`** is the sample `idealNet`. -/
theorem runFrom_simNet_inject (κ : ℕ) (i : Fin 2) (m : Flight P) {V : Type}
    (ρ : (Empty ⊕ Empty) ⊕ LN P (.inject i m) ↪ V) (s : SimSt P) (F : BatchState P) :
    (FBP κ ρ).runFrom (lift (simNet (.inject i m) s)) F =
      ProbOracleComp.sample (idealNet (.inject i m) s F) :=
  rfl

/-! ### The kernel and the invariant -/

/-- The hybrid's receiver phase for a simulated phase, with the inputs `M`, `σ` of `fbatchOT`: the
output after flight 6 is `select M σ`. -/
def RPhS.toR (M : P.Pairs) (σ : P.Choice) : RPhS → RPh P
  | .start => .start
  | .wait2 => .wait2
  | .wait4 => .wait4
  | .wait6 => .wait6
  | .done => .done (select M σ)

/-- The simulated receiver is `done`. -/
def RPhS.isDone : RPhS → Bool
  | .done => true
  | _ => false

/-- The simulated receiver has sent flight 5. -/
def RPhS.isLate : RPhS → Bool
  | .wait6 => true
  | .done => true
  | _ => false

/-- The simulated sender is `done`. -/
def sDone : SPh → Bool
  | .done => true
  | _ => false

/-- The hybrid's flight-6 pads for the simulator's flight 6 `(u', Y)` and the sender's pairs `M`:
`O j s = Y j (s + u'ⱼ) − M j (s + u'ⱼ)`, so that `Y j h = M j h + O j (h + u'ⱼ)`. -/
def padOf (M : P.Pairs) (y : (Fin P.n → ZMod 2) × (Fin P.n → ZMod 2 → P.M)) :
    Fin P.n → ZMod 2 → P.M :=
  fun j t => y.2 j (t + y.1 j) - M j (t + y.1 j)

/-- **The kernel**: the state of the final hybrid for a state of the closed ideal machine. The
inputs are `fbatchOT`'s; the correction is `u − σ`; the pads are `padOf`. -/
def toP (x : SimSt P × BatchState P) : PSt P :=
  ⟨x.1.v.toEager, x.1.u.map (fun u j => u j - x.2.receiverChoice.getD 0 j),
    x.1.y.map (padOf (x.2.senderMsgs.getD 0)), x.2.receiverChoice, x.2.senderMsgs,
    x.1.rph.toR (x.2.senderMsgs.getD 0) (x.2.receiverChoice.getD 0), x.1.sph, x.1.rout,
    x.1.sout⟩

/-- **The invariant** of the closed ideal machine. -/
structure IInv (x : SimSt P × BatchState P) : Prop where
  aborted : x.2.aborted = false
  delivered : x.2.delivered = x.1.rph.isDone
  late : x.1.u.isSome = x.1.rph.isLate
  choice : x.1.rph.isLate = true → x.2.receiverChoice.isSome = true
  doneMsgs : x.1.rph.isDone = true → x.2.senderMsgs.isSome = true
  y : x.1.y.isSome = sDone x.1.sph
  sMsgs : sDone x.1.sph = true → x.2.senderMsgs.isSome = true
  out6 : ∀ f, x.1.sout = some (.f6 f) → sDone x.1.sph = true

/-- The invariant at the start. -/
theorem iinv_start (v : View P) : IInv (SimSt.start v, ({} : BatchState P)) where
  aborted := rfl
  delivered := rfl
  late := rfl
  choice h := by simp [SimSt.start, RPhS.isLate] at h
  doneMsgs h := by simp [SimSt.start, RPhS.isDone] at h
  y := rfl
  sMsgs h := by simp [SimSt.start, sDone] at h
  out6 f h := by simp [SimSt.start] at h

/-- The flight-5 bijection: `c ↦ σ + c`. -/
def corrEquiv (σ : Fin P.n → ZMod 2) : (Fin P.n → ZMod 2) ≃ (Fin P.n → ZMod 2) where
  toFun c j := σ j + c j
  invFun u j := u j - σ j
  left_inv c := by funext j; simp
  right_inv u := by funext j; simp

/-- The flight-6 bijection: `O ↦ (fun j h => M j h + O j (h + u'ⱼ))`. -/
def padEquiv (M : P.Pairs) (u' : Fin P.n → ZMod 2) :
    (Fin P.n → ZMod 2 → P.M) ≃ (Fin P.n → ZMod 2 → P.M) where
  toFun O j h := M j h + O j (h + u' j)
  invFun Y := padOf M (u', Y)
  left_inv O := by
    funext j t
    simp only [padOf, zmod2_add_add_cancel, add_sub_cancel_left]
  right_inv Y := by
    funext j h
    simp only [padOf, zmod2_add_add_cancel, add_sub_cancel]

/-! ### The activations, under the kernel -/

/-- **The receiver of the final hybrid is the simulated receiver against `fbatchOT`**, under the
invariant, on the sender's last flight `m`. -/
theorem recv_eq (s : SimSt P) (F : BatchState P) (m : Flight P) (hI : IInv (s, F))
    (hm : s.sout = some m) :
    (recvStep (toP (s, F)) m).eval =
      (idealRecv s F m).eval.map fun x => (x.1.1, toP (x.1.2, x.2)) := by
  obtain ⟨msgs, ch, del, abt⟩ := F
  obtain ⟨hA, hD, hL, hC, hDM, hY, hS, hO⟩ := hI
  obtain ⟨v, u, y, rph, sph, rout, sout⟩ := s
  dsimp only at hA hD hL hC hDM hY hS hO hm
  subst hA hm
  cases rph with
  | wait4 =>
    cases m with
    | f4 f4 =>
      cases u with
      | some _ => simp [RPhS.isLate] at hL
      | none =>
        cases ch with
        | none => exact eval_eq_map_pure _ _ rfl rfl rfl
        | some σ =>
          simp only [recvStep, toP, View.toEager, RPhS.toR, drawOpt, Option.map_none, idealRecv,
            Option.isSome_some, ite_true, recvF5, ProbComp.eval_bind, ProbComp.eval_map,
            ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
          refine uniform_bind_pure_equiv (corrEquiv σ) _ _ fun c => ?_
          simp only [corrEquiv, Equiv.coe_fn_mk, Option.map_some, Option.getD_some,
            add_sub_cancel_left]
    | _ => exact eval_eq_map_pure _ _ rfl rfl rfl
  | wait6 =>
    cases m with
    | f6 f6 =>
      obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.mp (hC rfl)
      obtain ⟨M, rfl⟩ := Option.isSome_iff_exists.mp (hS (hO f6 rfl))
      exact eval_eq_map_pure _ _ rfl rfl rfl
    | _ => exact eval_eq_map_pure _ _ rfl rfl rfl
  | _ => cases m <;> exact eval_eq_map_pure _ _ rfl rfl rfl

/-- **The sender of the final hybrid is the simulated sender against `fbatchOT`**, under the
invariant. -/
theorem send_eq (s : SimSt P) (F : BatchState P) (m : Flight P) (hI : IInv (s, F)) :
    (sendStep (toP (s, F)) m).eval =
      (idealSend s F m).eval.map fun x => (x.1.1, toP (x.1.2, x.2)) := by
  obtain ⟨msgs, ch, del, abt⟩ := F
  obtain ⟨hA, hD, hL, hC, hDM, hY, hS, hO⟩ := hI
  obtain ⟨v, u, y, rph, sph, rout, sout⟩ := s
  dsimp only at hA hD hL hC hDM hY hS hO
  cases sph with
  | wait5 =>
    cases m with
    | f5 f5 =>
      cases y with
      | some _ => simp [sDone] at hY
      | none =>
        cases msgs with
        | none => exact eval_eq_map_pure _ _ rfl rfl rfl
        | some M =>
          simp only [sendStep, toP, View.toEager, drawOpt, Option.map_none, idealSend,
            Option.isSome_some, ite_true, sendF6, ProbComp.eval_bind, ProbComp.eval_map,
            ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
          refine uniform_bind_pure_equiv (padEquiv M f5.2) _ _ fun O => ?_
          have hO' : padOf M (f5.2, padEquiv M f5.2 O) = O := (padEquiv M f5.2).left_inv O
          simp only [Option.map_some, Option.getD_some, hO']
          rfl
    | _ => exact eval_eq_map_pure _ _ rfl rfl rfl
  | _ => cases m <;> exact eval_eq_map_pure _ _ rfl rfl rfl

/-- A law equation, routed to the network port. -/
theorem eq_inr {A : Type} (p : ProbComp (NetR P × PSt P))
    (q : ProbComp ((NetR P × A) × BatchState P))
    (k : A × BatchState P → PSt P) (h : p.eval = q.eval.map fun x => (x.1.1, k (x.1.2, x.2))) :
    p.eval.map (fun r => ((Sum.inr r.1 : RoutedNetR (OTOutput P.Output) (NetR P)), r.2)) =
      (Prod.map (Prod.map .inr id) id <$> q).eval.map fun x => (x.1.1, k (x.1.2, x.2)) := by
  rw [h, PMF.map_comp, ProbComp.eval_map, PMF.map_comp]
  rfl

/-- **A classical network activation of the final hybrid is one of the closed ideal machine**,
under the invariant, carried by the kernel. -/
theorem net_eq (q : NetQ P) (s : SimSt P) (F : BatchState P) (hI : IInv (s, F)) :
    (netC q (toP (s, F))).eval.map
        (fun r => ((Sum.inr r.1 : RoutedNetR (OTOutput P.Output) (NetR P)), r.2)) =
      (idealNet q s F).eval.map fun x => (x.1.1, toP (x.1.2, x.2)) := by
  have hp : ∀ {x : NetR P × PSt P} {y : (RoutedNetR (OTOutput P.Output) (NetR P) × SimSt P) ×
      BatchState P} (p : ProbComp (NetR P × PSt P)) (q' : ProbComp _), p = pure x →
      q' = pure y → (Sum.inr x.1, x.2) = (y.1.1, toP (y.1.2, y.2)) →
        p.eval.map (fun r => ((Sum.inr r.1 : RoutedNetR (OTOutput P.Output) (NetR P)), r.2)) =
          q'.eval.map fun x => (x.1.1, toP (x.1.2, x.2)) := fun p q' hp hq h => by
    rw [hp, hq, ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map, PMF.pure_map, h]
  cases q with
  | deliver i =>
    rcases fin_two_cases i with rfl | rfl
    · obtain ⟨v, u, y, rph, sph, rout, sout⟩ := s
      cases rout with
      | none => exact hp _ _ rfl rfl rfl
      | some m => exact eq_inr _ _ toP (send_eq _ F m hI)
    · obtain ⟨v, u, y, rph, sph, rout, sout⟩ := s
      cases rph with
      | start => exact hp _ _ rfl rfl rfl
      | _ =>
        cases sout with
        | none => exact hp _ _ rfl rfl rfl
        | some m => exact eq_inr _ _ toP (recv_eq _ F m hI rfl)
  | read i => exact hp _ _ rfl rfl rfl
  | inject i m => exact hp _ _ rfl rfl rfl
  | ro g => exact hp _ _ rfl rfl rfl

/-- The receiver's output on `query` agrees with `fbatchOT`'s, under the invariant. -/
theorem outputOf_toR (s : SimSt P) (F : BatchState P) (hI : IInv (s, F)) :
    outputOf (s.rph.toR (F.senderMsgs.getD 0) (F.receiverChoice.getD 0)) = F.receiverOutput := by
  obtain ⟨msgs, ch, del, abt⟩ := F
  obtain ⟨hA, hD, -, hC, hDM, -, -, -⟩ := hI
  obtain ⟨v, u, y, rph, sph, rout, sout⟩ := s
  dsimp only at hA hD hC hDM
  subst hA hD
  cases rph with
  | done =>
    obtain ⟨M, rfl⟩ := Option.isSome_iff_exists.mp (hDM rfl)
    obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.mp (hC rfl)
    rfl
  | _ => rfl

/-- **A party input of the final hybrid is `fbatchOT`'s**, under the invariant, carried by the
kernel. -/
theorem inputP_toP (i : Fin 2) (x : BatchInput P) (s : SimSt P) (F : BatchState P)
    (hI : IInv (s, F)) :
    inputP i x (toP (s, F)) = ((inputStep i x F).1, toP (s, (inputStep i x F).2)) := by
  obtain ⟨msgs, ch, del, abt⟩ := F
  obtain ⟨hA, hD, hL, hC, hDM, hY, hS, hO⟩ := hI
  obtain ⟨v, u, y, rph, sph, rout, sout⟩ := s
  dsimp only at hA hD hL hC hDM hY hS hO
  rcases fin_two_cases i with rfl | rfl
  · cases x with
    | send M =>
      cases msgs with
      | some _ => rfl
      | none =>
        have hy : y = none := by
          cases y with
          | none => rfl
          | some _ => exact absurd (hS (hY.symm.trans rfl)) (by simp)
        subst hy
        cases rph with
        | done => exact absurd (hDM rfl) (by simp)
        | _ => rfl
    | choose _ => rfl
    | query => rfl
  · cases x with
    | choose σ =>
      cases ch with
      | some _ => rfl
      | none =>
        have hu : u = none := by
          cases u with
          | none => rfl
          | some _ => exact absurd (hC (hL.symm.trans rfl)) (by simp)
        subst hu
        cases rph with
        | wait6 => exact absurd (hC rfl) (by simp)
        | done => exact absurd (hC rfl) (by simp)
        | _ => rfl
    | query =>
      exact Prod.ext (outputOf_toR _ _ ⟨hA, hD, hL, hC, hDM, hY, hS, hO⟩) rfl
    | send _ => rfl

/-! ### The invariant is kept -/

/-- **`idealRecv` keeps the invariant**, on the sender's last flight. -/
theorem idealRecv_inv (s : SimSt P) (F : BatchState P) (m : Flight P) (hI : IInv (s, F))
    (hm : s.sout = some m) (x : (NetR P × SimSt P) × BatchState P)
    (hx : x ∈ (idealRecv s F m).eval.support) : IInv (x.1.2, x.2) := by
  have hpure : ∀ y : (NetR P × SimSt P) × BatchState P,
      x ∈ (pure y : ProbComp _).eval.support → x = y := fun y h => by
    simpa only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] using h
  obtain ⟨msgs, ch, del, abt⟩ := F
  obtain ⟨hA, hD, hL, hC, hDM, hY, hS, hO⟩ := hI
  obtain ⟨v, u, y, rph, sph, rout, sout⟩ := s
  dsimp only at hA hD hL hC hDM hY hS hO hm
  subst hA hm
  cases rph with
  | wait2 =>
    cases m with
    | f2 h =>
      obtain rfl := hpure _ hx
      exact ⟨rfl, hD, hL, fun h => by simp [RPhS.isLate] at h, fun h => by simp [RPhS.isDone] at h,
        hY, hS, hO⟩
    | _ => obtain rfl := hpure _ hx; exact ⟨rfl, hD, hL, hC, hDM, hY, hS, hO⟩
  | wait4 =>
    cases m with
    | f4 f4 =>
      cases ch with
      | none => obtain rfl := hpure _ hx; exact ⟨rfl, hD, hL, hC, hDM, hY, hS, hO⟩
      | some σ =>
        simp only [idealRecv, Option.isSome_some, ite_true, recvF5, ProbComp.eval_map,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
          PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hx
        obtain ⟨u', -, rfl⟩ := hx
        exact ⟨rfl, hD, rfl, fun _ => rfl, fun h => by simp [RPhS.isDone] at h, hY, hS, hO⟩
    | _ => obtain rfl := hpure _ hx; exact ⟨rfl, hD, hL, hC, hDM, hY, hS, hO⟩
  | wait6 =>
    cases m with
    | f6 f6 =>
      obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.mp (hC rfl)
      obtain ⟨M, rfl⟩ := Option.isSome_iff_exists.mp (hS (hO f6 rfl))
      obtain rfl := hpure _ hx
      exact ⟨rfl, rfl, hL, fun _ => rfl, fun _ => rfl, hY, hS, hO⟩
    | _ => obtain rfl := hpure _ hx; exact ⟨rfl, hD, hL, hC, hDM, hY, hS, hO⟩
  | _ => cases m <;> (obtain rfl := hpure _ hx; exact ⟨rfl, hD, hL, hC, hDM, hY, hS, hO⟩)

/-- **`idealSend` keeps the invariant.** -/
theorem idealSend_inv (s : SimSt P) (F : BatchState P) (m : Flight P) (hI : IInv (s, F))
    (x : (NetR P × SimSt P) × BatchState P) (hx : x ∈ (idealSend s F m).eval.support) :
    IInv (x.1.2, x.2) := by
  have hpure : ∀ y : (NetR P × SimSt P) × BatchState P,
      x ∈ (pure y : ProbComp _).eval.support → x = y := fun y h => by
    simpa only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] using h
  obtain ⟨msgs, ch, del, abt⟩ := F
  obtain ⟨hA, hD, hL, hC, hDM, hY, hS, hO⟩ := hI
  obtain ⟨v, u, y, rph, sph, rout, sout⟩ := s
  dsimp only at hA hD hL hC hDM hY hS hO
  cases sph with
  | wait1 =>
    cases m with
    | f1 f1 =>
      obtain rfl := hpure _ hx
      exact ⟨hA, hD, hL, hC, hDM, hY, fun h => by simp [sDone] at h, fun f h => by simp at h⟩
    | _ => obtain rfl := hpure _ hx; exact ⟨hA, hD, hL, hC, hDM, hY, hS, hO⟩
  | wait3 =>
    cases m with
    | f3 f3 =>
      obtain rfl := hpure _ hx
      exact ⟨hA, hD, hL, hC, hDM, hY, fun h => by simp [sDone] at h, fun f h => by simp at h⟩
    | _ => obtain rfl := hpure _ hx; exact ⟨hA, hD, hL, hC, hDM, hY, hS, hO⟩
  | wait5 =>
    cases m with
    | f5 f5 =>
      cases msgs with
      | none => obtain rfl := hpure _ hx; exact ⟨hA, hD, hL, hC, hDM, hY, hS, hO⟩
      | some M =>
        simp only [idealSend, Option.isSome_some, ite_true, sendF6, ProbComp.eval_map,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
          PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hx
        obtain ⟨Y, -, rfl⟩ := hx
        exact ⟨hA, hD, hL, hC, hDM, rfl, fun _ => rfl, fun _ _ => rfl⟩
    | _ => obtain rfl := hpure _ hx; exact ⟨hA, hD, hL, hC, hDM, hY, hS, hO⟩
  | done => cases m <;> (obtain rfl := hpure _ hx; exact ⟨hA, hD, hL, hC, hDM, hY, hS, hO⟩)

/-- **`idealNet` keeps the invariant.** -/
theorem idealNet_inv (q : NetQ P) (s : SimSt P) (F : BatchState P) (hI : IInv (s, F))
    (x : (RoutedNetR (OTOutput P.Output) (NetR P) × SimSt P) × BatchState P)
    (hx : x ∈ (idealNet q s F).eval.support) : IInv (x.1.2, x.2) := by
  have hpure : ∀ y : (RoutedNetR (OTOutput P.Output) (NetR P) × SimSt P) × BatchState P,
      x ∈ (pure y : ProbComp _).eval.support → x = y := fun y h => by
    simpa only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] using h
  have hmap : ∀ (p : ProbComp ((NetR P × SimSt P) × BatchState P)),
      (∀ z ∈ p.eval.support, IInv (z.1.2, z.2)) →
      x ∈ (Prod.map (Prod.map .inr id) id <$> p).eval.support → IInv (x.1.2, x.2) :=
    fun p hp h => by
      rw [ProbComp.eval_map, PMF.mem_support_map_iff] at h
      obtain ⟨z, hz, rfl⟩ := h
      exact hp z hz
  cases q with
  | deliver i =>
    rcases fin_two_cases i with rfl | rfl
    · obtain ⟨v, u, y, rph, sph, rout, sout⟩ := s
      cases rout with
      | none => obtain rfl := hpure _ hx; exact hI
      | some m => exact hmap _ (idealSend_inv _ F m hI) hx
    · obtain ⟨v, u, y, rph, sph, rout, sout⟩ := s
      cases rph with
      | start =>
        obtain rfl := hpure _ hx
        obtain ⟨hA, hD, hL, hC, hDM, hY, hS, hO⟩ := hI
        exact ⟨hA, hD, hL, fun h => by simp [RPhS.isLate] at h,
          fun h => by simp [RPhS.isDone] at h, hY, hS, hO⟩
      | _ =>
        cases sout with
        | none => obtain rfl := hpure _ hx; exact hI
        | some m => exact hmap _ (idealRecv_inv _ F m hI rfl) hx
  | read i => obtain rfl := hpure _ hx; exact hI
  | inject i m => obtain rfl := hpure _ hx; exact hI
  | ro g => obtain rfl := hpure _ hx; exact hI

/-- **A party input keeps the invariant**: it only sets an absent input. -/
theorem iinv_input (i : Fin 2) (x : BatchInput P) (s : SimSt P) (F : BatchState P)
    (hI : IInv (s, F)) : IInv (s, (inputStep i x F).2) := by
  have hm := BatchState.monotone_inputStep i x F
  have hsome : ∀ {α : Type} {a b : Option α}, (∀ z, a = some z → b = some z) →
      a.isSome = true → b.isSome = true := fun h ha => by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ha
    rw [h z hz]; rfl
  have hab : (inputStep i x F).2.aborted = F.aborted := by
    rcases fin_two_cases i with rfl | rfl <;> cases x <;> simp only [inputStep] <;>
      split_ifs <;> rfl
  have hdl : (inputStep i x F).2.delivered = F.delivered := by
    rcases fin_two_cases i with rfl | rfl <;> cases x <;> simp only [inputStep] <;>
      split_ifs <;> rfl
  obtain ⟨hA, hD, hL, hC, hDM, hY, hS, hO⟩ := hI
  exact ⟨hab.trans hA, hdl.trans hD, hL, fun h => hsome hm.receiverChoice_lock (hC h),
    fun h => hsome hm.senderMsgs_lock (hDM h), hY, fun h => hsome hm.senderMsgs_lock (hS h), hO⟩

/-! ### The closed ideal machine -/

section Machine

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

variable (P) in
/-- `simP`, lifted past the party port. -/
noncomputable abbrev simLiftP (encS : ProbComp P.EncCoins) (H : RowHiding P) :=
  (simP P encS H).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))

variable (P) in
/-- **The closed ideal machine**: `simP`, lifted past the party port, in front of the
corruption-routed `fbatchOT`. Its register is `Empty ⊕ Empty` and its interface is the routed one,
as `POuter`'s. -/
noncomputable def WidP (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ) :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) :=
  (simLiftP P encS H).comp ((FqP P κ).routeCorrupt ∅)

variable (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P) (κ : ℕ)

/-- A network activation of the closed ideal machine: the simulator against `fbatchOT`. -/
theorem widP_handle_net (q : NetQ P) (s : SimSt P) (F : BatchState P) :
    ((WidP P encS H κ).handle (.inr (.inr q))).run (s, F) =
      Equiv.prodAssoc _ _ _ <$>
        (FBP κ (Function.Embedding.refl _)).runFrom (lift (simNet q s)) F :=
  QMachine.comp_handle_run_below _ _ _ _

/-- A party-port activation of the closed ideal machine: `fbatchOT`'s `inputStep`. -/
theorem widP_handle_party (i : Fin 2) (x : BatchInput P) (s : SimSt P) (F : BatchState P) :
    ((WidP P encS H κ).handle (.inl (i, x))).run (s, F) =
      pure ((inputStep i x F).1, (s, (inputStep i x F).2)) := by
  rcases fin_two_cases i with rfl | rfl <;> rfl

/-- An adversary's party-port call on the routed network port is answered `.inl none` by
`simP`. -/
theorem widP_handle_advParty (i : Fin 2) (x : BatchInput P) (s : SimSt P) (F : BatchState P) :
    ((WidP P encS H κ).handle (.inr (.inl (i, x)))).run (s, F) = pure (.inl none, (s, F)) :=
  rfl

open QromOT.BatchOTq.Receiver.Bind (KStep KKeep keep_pure keep_query)

variable (P) in
/-- The final hybrid. -/
noncomputable abbrev H6 (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) :=
  POuter P encS keyS H (PCfg.h6 P)

/-- **A classical network activation**: both machines sample, and the laws agree after the kernel
(`net_eq`). -/
theorem widP_step_net (nq : NetQ P) (s : SimSt P) (F : BatchState P) (hI : IInv (s, F))
    (h₂ : ((WidP P encS H κ).handle (.inr (.inr nq))).run (s, F) =
      Equiv.prodAssoc _ _ _ <$> ProbOracleComp.sample (idealNet nq s F))
    (h₁ : ((H6 P encS keyS H).handle (.inr (.inr nq))).run (toP (s, F)) =
      (fun r => ((Sum.inr r.1 : RoutedNetR (OTOutput P.Output) (NetR P)), r.2)) <$>
        ProbOracleComp.sample (netC nq (toP (s, F)))) :
    KStep (H6 P encS keyS H) (WidP P encS H κ) (fun x => PMF.pure (toP x)) (.inr (.inr nq))
      (s, F) :=
  kstepD_sample (H6 P encS keyS H) (WidP P encS H κ) toP (.inr (.inr nq)) (s, F) _
    (Equiv.prodAssoc _ _ _) _ (idealNet nq s F) h₁ h₂ (net_eq nq s F hI)

/-- **The step hypothesis**: every activation of the final hybrid from the kernel's state is the
closed ideal machine's activation, carried by the kernel. -/
theorem widP_step (q : PIdx P) (x : SimSt P × BatchState P) (hI : IInv x) :
    KStep (H6 P encS keyS H) (WidP P encS H κ) (fun x => PMF.pure (toP x)) q x := by
  obtain ⟨s, F⟩ := x
  rcases q with ⟨i, y⟩ | ⟨i, y⟩ | nq
  · intro τ oracle t
    exact kstepD_pure (H6 P encS keyS H) (WidP P encS H κ) toP (.inl (i, y)) (s, F) _ _ rfl
      (widP_handle_party encS H κ i y s F) (inputP_toP i y s F hI) oracle t
  · intro τ oracle t
    exact kstepD_pure (H6 P encS keyS H) (WidP P encS H κ) toP (.inr (.inl (i, y))) (s, F) _ _
      rfl (widP_handle_advParty encS H κ i y s F) rfl oracle t
  · cases nq with
    | ro g =>
      intro τ oracle t
      cases g <;>
        exact kstepD_query (H6 P encS keyS H) (WidP P encS H κ) toP _ (s, F) _ _ rfl rfl oracle t
    | deliver i =>
      exact widP_step_net encS keyS H κ _ s F hI
        ((widP_handle_net encS H κ _ s F).trans (congrArg _ (runFrom_simNet_deliver κ i _ s F)))
        rfl
    | read i =>
      exact widP_step_net encS keyS H κ _ s F hI
        ((widP_handle_net encS H κ _ s F).trans (congrArg _ (runFrom_simNet_read κ i _ s F)))
        rfl
    | inject i m =>
      exact widP_step_net encS keyS H κ _ s F hI
        ((widP_handle_net encS H κ _ s F).trans
          (congrArg _ (runFrom_simNet_inject κ i m _ s F))) rfl

/-- **The invariant hypothesis**: every activation of the closed ideal machine keeps `IInv`. -/
theorem widP_keep (q : PIdx P) (x : SimSt P × BatchState P) (hI : IInv x) :
    KKeep (WidP P encS H κ) IInv q x := by
  obtain ⟨s, F⟩ := x
  rcases q with ⟨i, y⟩ | ⟨i, y⟩ | nq
  · intro τ oracle t
    exact keep_pure (WidP P encS H κ) IInv (.inl (i, y)) (s, F) _ _
      (widP_handle_party encS H κ i y s F) (iinv_input i y s F hI) oracle t
  · intro τ oracle t
    exact keep_pure (WidP P encS H κ) IInv (.inr (.inl (i, y))) (s, F) _ _
      (widP_handle_advParty encS H κ i y s F) hI oracle t
  · have hnet : ∀ nq : NetQ P,
        ((WidP P encS H κ).handle (.inr (.inr nq))).run (s, F) =
          Equiv.prodAssoc _ _ _ <$> ProbOracleComp.sample (idealNet nq s F) →
        KKeep (WidP P encS H κ) IInv (.inr (.inr nq)) (s, F) := fun nq h₂ =>
      keepD_sample (WidP P encS H κ) IInv (.inr (.inr nq)) (s, F) (Equiv.prodAssoc _ _ _)
        (idealNet nq s F) h₂ (fun x hx => idealNet_inv nq s F hI x hx)
    cases nq with
    | ro g =>
      intro τ oracle t
      cases g <;> exact keep_query (WidP P encS H κ) IInv _ (s, F) _ _ rfl hI oracle t
    | deliver i =>
      intro τ oracle t
      exact hnet _ ((widP_handle_net encS H κ _ s F).trans
        (congrArg _ (runFrom_simNet_deliver κ i _ s F))) oracle t
    | read i =>
      intro τ oracle t
      exact hnet _ ((widP_handle_net encS H κ _ s F).trans
        (congrArg _ (runFrom_simNet_read κ i _ s F))) oracle t
    | inject i m =>
      intro τ oracle t
      exact hnet _ ((widP_handle_net encS H κ _ s F).trans
        (congrArg _ (runFrom_simNet_inject κ i m _ s F))) oracle t

/-! ### The initial laws, and the run -/

/-- The view of the draws. -/
def viewOfD (d : Draws P H) : View P :=
  viewOf H d.T₀ d.Hb d.n d.ρ d.ab d.sc d.tl d.W

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
/-- **The final hybrid's initial state is the kernel's image of the simulator's start state**:
`PCfg.h6` reads only `T₀`, `Hb`, `n`, `ρ`, `ab`, the sender's coins, the tails and `W`. -/
theorem eagerOf_h6 (d : Draws P H) :
    eagerOf H (PCfg.h6 P) d = toP (SimSt.start (viewOfD H d), ({} : BatchState P)) :=
  rfl

/-- **The initial laws**: the final hybrid's is the closed ideal machine's, carried by the kernel.
The draws that the simulator does not make (`b`, the key coins, `K`, `c`, `U`) drop out. -/
theorem widP_init :
    (H6 P encS keyS H).init.eval =
      (WidP P encS H κ).init.eval.bind fun x => PMF.pure (toP x) := by
  show (init₀ P encS keyS H (PCfg.h6 P)).eval = ((((pure {} : ProbComp (BatchState P)) >>=
    fun sP => (simP P encS H).init >>= fun sA => pure (sA, sP)) :
      ProbComp (SimSt P × BatchState P)).eval.bind (fun x => PMF.pure (toP x)))
  rw [init₀_eval, show eagerOf H (PCfg.h6 P) = fun d => toP (SimSt.start (viewOfD H d), {}) from
    funext (eagerOf_h6 H)]
  simp only [drawAll, simP, simInit, viewOfD, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, PMF.bind_const]

/-- The invariant holds initially. -/
theorem widP_hinit : ∀ x ∈ (WidP P encS H κ).init.eval.support, IInv x := by
  show ∀ x : SimSt P × BatchState P, x ∈ ((((pure {} : ProbComp (BatchState P)) >>= fun sP =>
    (simP P encS H).init >>= fun sA => pure (sA, sP)) :
      ProbComp (SimSt P × BatchState P)).eval.support) → IInv x
  intro x hx
  simp only [simP, simInit, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := hx
  exact iinv_start _

/-- **The final hybrid is the closed ideal machine**, for every program on the routed interface
(`QMachine.run_eq_of_kernel`, with the deterministic kernel `toP` and the invariant `IInv`). -/
theorem pouter_h6_eq_widP {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    {α : Type} (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (POuter P encS keyS H (PCfg.h6 P)).run Y ρ = (WidP P encS H κ).run Y ρ :=
  QMachine.run_eq_of_kernel (H6 P encS keyS H) (WidP P encS H κ) IInv
    (fun x => PMF.pure (toP x)) (fun q x hx => widP_step encS keyS H κ q x hx)
    (fun q x hx => widP_keep encS H κ q x hx) (widP_init encS keyS H κ)
    (widP_hinit encS H κ) Y ρ

end Machine

/-! ### Step 7 -/

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

variable (P) in
/-- **Step 7: the ideal execution is the adversary in front of the final hybrid.** With no party
corrupted, the ideal execution of `fbatchOT` with the adversary `A` in front of `simP P encS H` is
`A`, lifted past the party port, in front of `POuter P encS keyS H PCfg.h6`, for every environment
program `Z` and every state `ρ` of its wires. -/
theorem step7P (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)
    {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
    {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {β : Type}
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (qExecMachine ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        (idealAdv A (fun _ => simP P encS H)) κ ∅).run Z ρ =
      (((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (POuter P encS keyS H (PCfg.h6 P))).run Z ρ := by
  have h1 :
      qExecMachine ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        (idealAdv A (fun _ => simP P encS H)) κ ∅ =
      (((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (simLiftP P encS H)).comp ((FqP P κ).routeCorrupt ∅) := by
    simp only [qExecMachine, idealAdv]
    rw [QMachine.liftRight_comp]
  refine (congrArg (fun M => QMachine.run M Z ρ) h1).trans ?_
  refine (QMachine.run_comp_assoc _ _ _ Z ρ).trans ?_
  exact QMachine.run_comp_congr _ (fun Y σ => (pouter_h6_eq_widP encS keyS H κ Y σ).symm) Z ρ

end QromOT.BatchOTq.Passive.SimP
