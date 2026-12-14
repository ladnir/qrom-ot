module

public import QromOT.Security.Receiver.Hidden.Salt
public import QromOT.Security.Receiver.Hidden.Embed
public import QromOT.Security.Receiver.Bind.Kernel

/-!
# Step 6, the merged oracle step: the coupled machine and side B

Step 6 compares the salt side of the rows-end core (`SaltEnd`) with the salt side of the hidden core
(`SaltHid`). Both are compared with one machine `CM` with two inits (S2), whose nonce is the
difference `Δ : OddL P`:

* the state `CState` is a side bit, a nonce `n` and a state `f` of the hidden salt world;
* a classical activation is the hidden salt world's activation `flatStep (Chid P R)` on `f`, and
  does not look at the side or the nonce;
* `ro mainQuery` applies the XOR gate of `mainFun (gateTab s)`, where `gateTab s` is
  `tabA n f` (`HiddenSpike.tableA` at the view of `f`) on side A and `f.cur` on side B;
* `ro bindQuery` applies the gate of the hidden core's bind table on both sides.

Side A's and side B's gates differ only on the cells `HiddenSpike.cells (vw f) n`, which are
disjoint over `n` (`HiddenSpike.code_cells_disjoint`), so the activations are coupled with constant
`2` and cost `1` per main query (`cm_handlerCoupled`), and `QMachine.abs_sub_run_withInit_le` gives
`2 Qm / √|OddL|` (`step6_core`).

Side B is the hidden salt world: `run_eq_of_kernel` with the deterministic kernel `s ↦ s.f` and the
invariant `side = false` (`saltHid_eq_CMB`). Side A is the rows-end salt world (`LazyU.lean`).

## Main definitions

* `CState`, `gateTab`, `cStep`, `cNet`, `CM`, `CR`, `initCM`; `CMA`, `CMB`.

## Main results

* `cm_handlerCoupled`, `step6_core`, `saltHid_eq_CMB`.
-/

@[expose] public section

namespace QromOT.BatchOTq.Receiver.Hidden

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability
open QromOT.BatchOTq.Receiver.SaltFlat (RQ FState flatStep flatNet flatMachine initSalt saltWorld)
open QromOT.BatchOTq.Receiver.HiddenSpike (OddL WTab tableA tableB cells code_cells_disjoint
  tableA_eq)
open QromOT.BatchOTq.Receiver.Bind (KStep KKeep kstep_sample kstep_query keep_pure keep_query)

variable {P : Params}

/-! ### The coupled machine -/

variable (P R) in
/-- The state of the coupled machine: a side (`true` for A), a nonce `n` and a state of the hidden
salt world. -/
structure CState (R : RowsPart P) : Type where
  /-- The side: `true` for A, `false` for B. -/
  side : Bool
  /-- The nonce, the difference `Δ` of side A. -/
  n : OddL P
  /-- The state of the hidden salt world. -/
  f : FState P (HState P R (HX P))

variable {R : RowsPart P}

/-- The table that `ro mainQuery` applies: `tabA n f` on side A, `f.cur` on side B. -/
noncomputable def gateTab (s : CState P R) : P.Table :=
  bif s.side then tabA s.n s.f else s.f.cur

/-- A classical activation: the hidden salt world's activation on `f`; side and nonce stay. -/
def cStep (q : RQ P) (s : CState P R) : RSpec P q × CState P R :=
  ((flatStep (Chid P R) q s.f).1, ⟨s.side, s.n, (flatStep (Chid P R) q s.f).2⟩)

/-- A network activation of the coupled machine. -/
noncomputable def cNet : (q : NetQ P) → CState P R →
    ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ LN P q) (fun _ : Empty => Empty) OracleSpec.empty)
      (RoutedNetR (OTOutput P.Output) (NetR P) × CState P R)
  | .ro .mainQuery, s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts ((Empty ⊕ Empty) ⊕ LN P (.ro .mainQuery)) (fun _ : Empty => Empty)
        OracleSpec.empty) (.inl (mainGateOp P (gateTab s) Function.Embedding.inr))
    return (.inr none, s)
  | .ro .bindQuery, s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts ((Empty ⊕ Empty) ⊕ LN P (.ro .bindQuery)) (fun _ : Empty => Empty)
        OracleSpec.empty) (.inl (bindGateOp P ((Chid P R).bt s.f.core) Function.Embedding.inr))
    return (.inr none, s)
  | .deliver i, s => pure (cStep (.inr (.inr (.deliver i))) s)
  | .read i, s => pure (cStep (.inr (.inr (.read i))) s)
  | .inject i m, s => pure (cStep (.inr (.inr (.inject i m))) s)

variable (P R) in
/-- **The coupled machine** of step 6, with initial law `init`. -/
noncomputable def CM (init : ProbComp (CState P R)) :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) where
  State := CState P R
  init := init
  handle
    | .inl x => fun s => pure (cStep (.inl x) s)
    | .inr (.inl x) => fun s => pure (cStep (.inr (.inl x)) s)
    | .inr (.inr q) => fun s => cNet q s

/-! ### The coupling -/

/-- The relation of the two sides: one hidden salt state `f`, on side A and on side B, for every
nonce. -/
def CR (sA sB : OddL P → CState P R) : Prop :=
  ∃ f, ∀ n, sA n = ⟨true, n, f⟩ ∧ sB n = ⟨false, n, f⟩

/-- **The main gates of the two sides differ on disjoint cells**: constant `2`. -/
theorem hidEnergy (f : FState P (HState P R (HX P))) :
    SumSqBound (fun n => (xorGate (mainFun P (tabA n f)) :
        Matrix (Fin (bits P.Addr + P.w) → Bool) (Fin (bits P.Addr + P.w) → Bool) ℂ) -
      (xorGate (mainFun P f.cur) :
        Matrix (Fin (bits P.Addr + P.w) → Bool) (Fin (bits P.Addr + P.w) → Bool) ℂ)) 2 :=
  sum_norm_sq_xorGate_sub_le (mainFun P f.cur) (fun n => mainFun P (tabA n f))
    (fun n => code P.Addr '' cells (vw f) n) (code_cells_disjoint (vw f))
    (fun n x hx => mainFun_eq_of_not_mem
      (fun a ha => (tableA_eq (vw f) n a ha).trans (by rw [tableB_vw])) x hx)

/-- **The activations of the coupled machine are coupled** along `CR`, with constant `2` and cost
`1` per coherent main-table query, for every initial law. -/
theorem cm_handlerCoupled (init : ProbComp (CState P R)) :
    (CM P R init).HandlerCoupled 2 CR (mainCost P) := by
  rintro q a b ⟨f, h⟩
  obtain rfl : a = fun n => ⟨true, n, f⟩ := funext fun n => (h n).1
  obtain rfl : b = fun n => ⟨false, n, f⟩ := funext fun n => (h n).2
  have hR : CR (P := P) (R := R) (fun n => ⟨true, n, f⟩) (fun n => ⟨false, n, f⟩) :=
    ⟨f, fun _ => ⟨rfl, rfl⟩⟩
  have hpost : ∀ q' : RQ P, HandlerCoupled.Post CR (fun n => cStep q' ⟨true, n, f⟩)
      (fun n => cStep q' ⟨false, n, f⟩) := fun q' =>
    Or.inl ⟨⟨(flatStep (Chid P R) q' f).1, fun _ => ⟨rfl, rfl⟩⟩,
      ⟨(flatStep (Chid P R) q' f).2, fun _ => ⟨rfl, rfl⟩⟩⟩
  rcases q with x | x | q
  · exact .ret _ _ (hpost (.inl x))
  · exact .ret _ _ (hpost (.inr (.inl x)))
  · cases q with
    | deliver i => exact .ret _ _ (hpost (.inr (.inr (.deliver i))))
    | read i => exact .ret _ _ (hpost (.inr (.inr (.read i))))
    | inject i m => exact .ret _ _ (hpost (.inr (.inr (.inject i m))))
    | ro c =>
      cases c with
      | mainQuery =>
        exact .query (q := 0) Function.Embedding.inr (fun n => xorGate (mainFun P (tabA n f)))
          (xorGate (mainFun P f.cur))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
            (⟨true, n, f⟩ : CState P R)))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
            (⟨false, n, f⟩ : CState P R))) (hidEnergy f)
          (.ret _ _ (Or.inl ⟨⟨.inr none, fun _ => ⟨rfl, rfl⟩⟩, hR⟩))
      | bindQuery =>
        exact .same Function.Embedding.inr (xorGate (bindFun P ((Chid P R).bt f.core)))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
            (⟨true, n, f⟩ : CState P R)))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
            (⟨false, n, f⟩ : CState P R)))
          (.ret _ _ (Or.inl ⟨⟨.inr none, fun _ => ⟨rfl, rfl⟩⟩, hR⟩))

/-! ### The two inits and the bound -/

section Inits

variable [Nonempty P.Table] [Nonempty (OddL P)] [Nonempty P.Salt] [Nonempty P.OutSalt]

variable (P R) in
/-- The initial law of side `b`: a state of the hidden salt world, then a uniform nonce. -/
noncomputable def initCM (b : Bool) : ProbComp (CState P R) := do
  let f ← initSalt (kInitH P R)
  let n ← ProbComp.uniform (OddL P)
  return ⟨b, n, f⟩

variable (P R) in
/-- Side A of step 6. -/
noncomputable abbrev CMA := CM P R (initCM P R true)

variable (P R) in
/-- Side B of step 6. -/
noncomputable abbrev CMB := CM P R (initCM P R false)

theorem initCM_eval (b : Bool) :
    (initCM P R b).eval = (initSalt (kInitH P R)).eval.bind fun f =>
      (PMF.uniformOfFintype (OddL P)).map fun n => (⟨b, n, f⟩ : CState P R) := by
  simp only [initCM, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rfl

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **Step 6, the merged oracle step**: `|Pr[CMA] − Pr[CMB]| ≤ 2 Qm / √|OddL|`. -/
theorem step6_core (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {Qm : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (mainCost P)) Y Qm)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((CMA P R).run Y ρ).toOuterMeasure S).toReal -
      (((CMB P R).run Y ρ).toOuterMeasure S).toReal| ≤
      2 * Qm / √(Fintype.card (OddL P)) := by
  refine (QMachine.abs_sub_run_withInit_le (M := CMA P R) (cm_handlerCoupled _)
    (by norm_num) Y hQ (initSalt (kInitH P R)).eval (fun f n => ⟨true, n, f⟩)
    (fun f n => ⟨false, n, f⟩) (fun f => ⟨f, fun _ => ⟨rfl, rfl⟩⟩) (initCM P R true)
    (initCM P R false) (initCM_eval true) (initCM_eval false) ρ S).trans (le_of_eq ?_)
  ring

/-! ### Side B is the hidden salt world -/

/-- A classical activation of side B is the hidden salt world's activation on `s.f`. -/
theorem kstepB_cl (q : RQ P) (s : CState P R)
    (h₁ : ((SaltHid P R).handle q).run s.f =
      (fun r => (id r.1, r.2)) <$> ProbOracleComp.sample (pure (flatStep (Chid P R) q s.f)))
    (h₂ : ((CMB P R).handle q).run s =
      (fun r => (id r.1, r.2)) <$> ProbOracleComp.sample (pure (cStep q s))) :
    KStep (SaltHid P R) (CMB P R) (fun s => (PMF.pure ()).map fun _ => s.f) q s :=
  kstep_sample (SaltHid P R) (CMB P R) (PMF.pure ()) (fun s _ => s.f) q s id
    (fun f => pure (flatStep (Chid P R) q f)) (pure (cStep q s)) (fun _ => h₁) h₂ (by
      change (PMF.pure ()).bind (fun _ => PMF.pure (flatStep (Chid P R) q s.f)) =
        (PMF.pure (cStep q s)).bind fun x => (PMF.pure ()).map fun _ => (x.1, x.2.f)
      rw [PMF.pure_bind, PMF.pure_bind, PMF.pure_map]
      rfl)

/-- The main query of side B is the hidden salt world's main query. -/
theorem kstepB_main (n : OddL P) (f : FState P (HState P R (HX P))) :
    KStep (SaltHid P R) (CMB P R) (fun s => (PMF.pure ()).map fun _ => s.f)
      (.inr (.inr (.ro .mainQuery))) (⟨false, n, f⟩ : CState P R) :=
  kstep_query (SaltHid P R) (CMB P R) (PMF.pure ()) (fun (s : CState P R) _ => s.f)
    (.inr (.inr (.ro .mainQuery))) ⟨false, n, f⟩ (mainGateOp P f.cur Function.Embedding.inr)
    (Sum.inr none) (fun _ => rfl) rfl

/-- The bind query of side B is the hidden salt world's bind query. -/
theorem kstepB_bind (s : CState P R) :
    KStep (SaltHid P R) (CMB P R) (fun s => (PMF.pure ()).map fun _ => s.f)
      (.inr (.inr (.ro .bindQuery))) s :=
  kstep_query (SaltHid P R) (CMB P R) (PMF.pure ()) (fun (s : CState P R) _ => s.f)
    (.inr (.inr (.ro .bindQuery))) s
    (bindGateOp P ((Chid P R).bt s.f.core) Function.Embedding.inr) (Sum.inr none)
    (fun _ => rfl) rfl

/-- **The step hypothesis for side B**, on states of side B. -/
theorem kstepB (q : RQ P) (s : CState P R) (hs : s.side = false) :
    KStep (SaltHid P R) (CMB P R) (fun s => (PMF.pure ()).map fun _ => s.f) q s := by
  obtain ⟨side, n, f⟩ := s
  change side = false at hs
  subst hs
  rcases q with x | x | q
  · exact kstepB_cl _ _ rfl rfl
  · exact kstepB_cl _ _ rfl rfl
  · rcases q with i | i | ⟨i, m⟩ | c
    · exact kstepB_cl _ _ rfl rfl
    · exact kstepB_cl _ _ rfl rfl
    · exact kstepB_cl _ _ rfl rfl
    · rcases c with _ | _
      · exact kstepB_main n f
      · exact kstepB_bind _

/-- Side B's activations keep the side. -/
theorem keepB (q : RQ P) (s : CState P R) (hs : s.side = false) :
    KKeep (CMB P R) (fun s : CState P R => s.side = false) q s := by
  rcases q with x | x | q
  · exact keep_pure (CMB P R) _ _ s _ _ rfl hs
  · exact keep_pure (CMB P R) _ _ s _ _ rfl hs
  · rcases q with i | i | ⟨i, m⟩ | c
    · exact keep_pure (CMB P R) _ _ s _ _ rfl hs
    · exact keep_pure (CMB P R) _ _ s _ _ rfl hs
    · exact keep_pure (CMB P R) _ _ s _ _ rfl hs
    · rcases c with _ | _
      · exact keep_query (CMB P R) _ _ s (mainGateOp P (gateTab s) Function.Embedding.inr)
          (Sum.inr none) rfl hs
      · exact keep_query (CMB P R) _ _ s
          (bindGateOp P ((Chid P R).bt s.f.core) Function.Embedding.inr) (Sum.inr none) rfl hs

/-- The kernel carries side B's initial law to the hidden salt world's. -/
theorem initB_eq :
    (initSalt (kInitH P R)).eval =
      (initCM P R false).eval.bind fun s => (PMF.pure ()).map fun _ => s.f := by
  rw [initCM_eval, PMF.bind_bind]
  conv_rhs => arg 2; ext f; rw [PMF.bind_map]
  simp only [Function.comp_def, PMF.pure_map, PMF.bind_const, PMF.bind_pure]

theorem initB_side (s : CState P R) (hs : s ∈ (initCM P R false).eval.support) :
    s.side = false := by
  rw [initCM_eval, PMF.mem_support_bind_iff] at hs
  obtain ⟨f, -, hs⟩ := hs
  rw [PMF.mem_support_map_iff] at hs
  obtain ⟨n, -, rfl⟩ := hs
  rfl

/-- **Side B of step 6 is the hidden salt world.** -/
theorem saltHid_eq_CMB (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (SaltHid P R).run Y ρ = (CMB P R).run Y ρ :=
  QMachine.run_eq_of_kernel (SaltHid P R) (CMB P R)
    (fun s : CState P R => s.side = false)
    (fun s : CState P R => (PMF.pure ()).map fun _ => s.f)
    (fun q s hs _ oracle t => kstepB q s hs oracle t)
    (fun q s hs _ oracle t => keepB q s hs oracle t) initB_eq initB_side Y ρ

end Inits

end QromOT.BatchOTq.Receiver.Hidden
