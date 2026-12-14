module

public import QromOT.Security.Sender.Pilot
public import CslibFrontier.Probability.PMF.Bind

/-!
# The back end of the corrupt-sender chain: shared tools

Tools shared by steps 6a, 6 and 7 (`Back/Lazy.lean`, `Back/Agree.lean`, `Back/Sim.lean`).

* **Routes.** A classical activation `netStepC scfg kn c q a` reads the core only through its
  phase, `sOut`, `σ` and `out` to decide what to do (`route c q : Route P`), and then runs one
  *leaf*: a stall, a read, flight 1, flight 3 (`front3`), the decision (`decision`) or flight 6
  (`flight6Core`) (`netStepC_eq_leaf`).
* **The decision, split.** `decision scfg kn c h f4 σ y` draws `b` and `ab` (`drawOpt`), forms the
  core `core1 c b ab h f4 y` (flags, mark, record) and runs the back end `backStep`
  (`decision_eq`). Only `backStep` reads the knobs.
* **Frames.** Updating the refresh slot (`setV`) or the lazy coins (`setB`) commutes with the
  leaves that do not read them (`leaf_setV`, `leaf_setB`).
* **Kernel steps of handlers with imports.** `KStepH h₁ h₂ μ s` is the `step` hypothesis of
  `QMachine.run_eq_of_kernel` for one activation, with the oracle ranging over **all** stateful
  oracles on the full port set (device ops and import calls together). `kstepH_of_runWith` reduces
  it to an identity of `PMF`s when the activation is a common prefix followed by a private sample.
  `coreHandle_kstep` applies it to every port of `coreHandle`, and `flatCore_kstep` to every port
  of the flat machine `SFlat` (where it is the closed `step` hypothesis itself).
-/

@[expose] public section

namespace QromOT.BatchOTq.Sender.Back

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Sender QromOT.BatchOT.CorruptSender
  QromOT.BatchOT.CorruptSender.Proofs Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params}

/-! ### Routes -/

variable (P) in
/-- What a classical activation does, read off the phase, `sOut`, `σ` and `out`. `via = some m`:
the core is first updated with `sOut := some m` (an injection). -/
inductive Route : Type
  /-- Nothing happens (but the injection, if any). -/
  | stall (via : Option (Flight P))
  /-- A read: the reply `r`, the core unchanged. -/
  | ret (r : NetR P)
  /-- Flight 1. -/
  | f1
  /-- Flight 3 on the digest `h`. -/
  | f3 (via : Option (Flight P)) (h : P.Flight2)
  /-- The decision on flight 4. -/
  | dec (via : Option (Flight P)) (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice)
  /-- Flight 6. -/
  | f6 (via : Option (Flight P)) (lab : P.Row → P.L) (σ : P.Choice) (f6 : P.Flight6)

/-- The injection of a route, applied to the core. -/
def upd (via : Option (Flight P)) (c : Core P) : Core P :=
  match via with
  | none => c
  | some m => { c with sOut := some m }

/-- The route of the receiver processing `m` (as `recvStep`). -/
def recvRoute (c : Core P) (m : Flight P) (via : Option (Flight P)) : Route P :=
  match c.phase, m with
  | .wait2, .f2 h => .f3 via h
  | .wait4 h, .f4 f4 =>
    match c.σ with
    | some σ => .dec via h f4 σ
    | none => .stall via
  | .wait6 lab, .f6 f6 =>
    match c.σ with
    | some σ => .f6 via lab σ f6
    | none => .stall via
  | _, _ => .stall via

/-- The route of a classical network activation (as `netStepC`). -/
def route (c : Core P) : NetQ P → Route P
  | .deliver i =>
    if i = 1 then
      match c.phase with
      | .start => .f1
      | _ =>
        match c.sOut with
        | some m => recvRoute c m none
        | none => .stall none
    else .stall none
  | .read i => .ret (if i = 0 then c.sOut else c.out)
  | .inject i m => if i = 0 then recvRoute c m (some m) else .stall none
  | .ro _ => .stall none

/-- The phase and choice that a route needs. -/
def Route.Fits (c : Core P) : Route P → Prop
  | .f1 => c.phase = .start
  | .f3 _ _ => c.phase = .wait2
  | .dec _ h _ σ => c.phase = .wait4 h ∧ c.σ = some σ
  | .f6 _ lab σ _ => c.phase = .wait6 lab ∧ c.σ = some σ
  | _ => True

/-- **The route fits the core**: flight 1 only at `start`, flight 3 only at `wait2`, the decision
only at `wait4 h` with the choice given, flight 6 only at `wait6 lab` with the choice given. -/
theorem route_fits (c : Core P) (q : NetQ P) : (route c q).Fits c := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ', ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  cases q with
  | deliver i =>
    simp only [route]
    split_ifs
    · cases ph <;> (rcases sOut with _ | m) <;> (try cases m) <;>
        (rcases σ' with _ | σ) <;> simp [recvRoute, Route.Fits]
    · trivial
  | read i => trivial
  | inject i m =>
    simp only [route]
    split_ifs
    · cases ph <;> cases m <;> (rcases σ' with _ | σ) <;> simp [recvRoute, Route.Fits]
    · trivial
  | ro _ => trivial

/-! ### The decision, split into the draws and the back end -/

open Classical in
/-- The core at the decision after the draws of `b` and `ab`: the coins stored, the decision
record, the mark and the two flags. -/
noncomputable def core1 (c : Core P) (b : P.Row → ZMod 2) (ab : P.OutSeed) (h : P.Flight2)
    (f4 : P.Flight4) (y : BitVec P.wb) : Core P :=
  { c with
    b := some b
    ab := some ab
    dec := some (f4, y)
    mark := c.mark || decide (y = h ∧ c.eS ≠ some f4.1)
    flag₁ := c.flag₁ || decide (ZeroAt c.T c.ρ c.coins c.eS ∨ SepAt c.T c.ρ c.coins c.eS)
    flag₂ := c.flag₂ || decide (RankAt c.T c.ρ c.coins b ab (some f4)) }

section Leaves

variable [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P)

open Classical in
/-- The back end of the decision, from the core `c₁` after the draws and the coins `s`. -/
noncomputable def backStep (kn : Knobs) (c₁ : Core P) (s : SimCoins P) (h : P.Flight2)
    (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) : ProbComp (NetR P × Core P) :=
  match kn.back with
  | .honest => pure (honestDecide c₁ s.recv kn.consistent h f4 σ y)
  | .sim => simDecide scfg c₁ s kn.consistent h f4 y
  | .mixed =>
    if badAt c₁.T s (some f4) then simDecide scfg c₁ s kn.consistent h f4 y
    else pure (honestDecide c₁ s.recv kn.consistent h f4 σ y)

omit [Nonempty P.Table] in
/-- **The decision, split**: the draws, then the back end on `core1`. -/
theorem decision_eq (kn : Knobs) (c : Core P) (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice)
    (y : BitVec P.wb) :
    decision scfg kn c h f4 σ y = drawOpt c.b >>= fun b => drawOpt c.ab >>= fun ab =>
      backStep scfg kn (core1 c b ab h f4 y) (c.sc b ab) h f4 σ y := rfl

/-- The leaf of a route. -/
noncomputable def leaf (kn : Knobs) : Route P → Core P → HAns P → ProbComp (NetR P × Core P)
  | .stall via, c, _ => pure (none, upd via c)
  | .ret r, c, _ => pure (r, c)
  | .f1, c, _ => pure (front1 c)
  | .f3 via h, c, a => front3 (upd via c) h a.1
  | .dec via h f4 σ, c, a => decision scfg kn (upd via c) h f4 σ a.2
  | .f6 via lab σ f6, c, _ => pure (flight6Core (upd via c) lab σ f6)

theorem recvStep_eq_leaf (kn : Knobs) (c : Core P) (m : Flight P) (a : HAns P)
    (via : Option (Flight P)) :
    recvStep scfg kn (upd via c) m a = leaf scfg kn (recvRoute c m via) c a := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ', ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  cases via <;> cases ph <;> cases m <;> (rcases σ' with _ | σ) <;> rfl

/-- **A classical activation is the leaf of its route.** -/
theorem netStepC_eq_leaf (kn : Knobs) (c : Core P) (q : NetQ P) (a : HAns P) :
    netStepC scfg kn c q a = leaf scfg kn (route c q) c a := by
  cases q with
  | deliver i =>
    by_cases hi : i = 1
    · simp only [netStepC, route, hi, ite_true]
      rcases hph : c.phase with _ | _ | h | lab | o | _
      · rfl
      all_goals
        rcases c.sOut with _ | m
        · rfl
        · exact recvStep_eq_leaf scfg kn c m a none
    · simp only [netStepC, route, hi, ite_false]
      rfl
  | read i => rfl
  | inject i m =>
    by_cases hi : i = 0
    · simp only [netStepC, route, hi, ite_true]
      exact recvStep_eq_leaf scfg kn c m a (some m)
    · simp only [netStepC, route, hi, ite_false]
      rfl
  | ro _ => rfl

end Leaves

/-! ### Frames: the refresh slot -/

/-- The core with the refresh slot `x`. -/
def setV (c : Core P) (x : VSlot P) : Core P := { c with vS := x }

section SetV

variable (c : Core P) (x : VSlot P)

@[simp] theorem setV_T : (setV c x).T = c.T := rfl
@[simp] theorem setV_b : (setV c x).b = c.b := rfl
@[simp] theorem setV_ab : (setV c x).ab = c.ab := rfl
@[simp] theorem setV_fin : (setV c x).fin = c.fin := rfl
@[simp] theorem setV_eS : (setV c x).eS = c.eS := rfl
@[simp] theorem setV_coins : (setV c x).coins = c.coins := rfl
@[simp] theorem setV_ρ : (setV c x).ρ = c.ρ := rfl
@[simp] theorem setV_vS : (setV c x).vS = x := rfl
@[simp] theorem setV_sc (b : P.Row → ZMod 2) (ab : P.OutSeed) : (setV c x).sc b ab = c.sc b ab :=
  rfl
theorem setV_self : setV c c.vS = c := rfl
theorem route_setV (q : NetQ P) : route (setV c x) q = route c q := rfl
theorem upd_setV (via : Option (Flight P)) : upd via (setV c x) = setV (upd via c) x := by
  cases via <;> rfl
theorem core1_setV (b : P.Row → ZMod 2) (ab : P.OutSeed) (h : P.Flight2) (f4 : P.Flight4)
    (y : BitVec P.wb) : core1 (setV c x) b ab h f4 y = setV (core1 c b ab h f4 y) x := rfl
theorem front1_setV : front1 (setV c x) = ((front1 c).1, setV (front1 c).2 x) := rfl

end SetV

theorem flight6Core_setV (c : Core P) (x : VSlot P) (lab : P.Row → P.L) (σ : P.Choice)
    (f6 : P.Flight6) :
    flight6Core (setV c x) lab σ f6 =
      ((flight6Core c lab σ f6).1, setV (flight6Core c lab σ f6).2 x) := by
  unfold flight6Core
  simp only [setV_fin, setV_b, setV_ab, setV_sc, setV_T]
  rcases c.fin with _ | fin
  · rcases c.b with _ | b <;> rcases c.ab with _ | ab
    · rfl
    · rfl
    · rfl
    · dsimp only
      rcases Receiver.output c.T (c.sc b ab).recv σ (some lab) (some f6) with _ | o <;> rfl
  · rfl

theorem honestDecide_setV (c₁ : Core P) (x : VSlot P) (rc : RecvCoins P) (cons : Bool)
    (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) :
    honestDecide (setV c₁ x) rc cons h f4 σ y =
      ((honestDecide c₁ rc cons h f4 σ y).1, setV (honestDecide c₁ rc cons h f4 σ y).2 x) := by
  unfold honestDecide
  simp only [setV_T, setV_eS]
  rcases honestState c₁.T rc cons c₁.eS (some h) (some f4) y with _ | lab
  · rfl
  · dsimp only
    rcases Receiver.flight5 rc σ (some lab) with _ | f5 <;> rfl

/-! ### Frames: the lazy coins -/

/-- The core with the coin slots `ob`, `oab`. -/
def setB (c : Core P) (ob : Option (P.Row → ZMod 2)) (oab : Option P.OutSeed) : Core P :=
  { c with b := ob, ab := oab }

section SetB

variable (c : Core P) (ob : Option (P.Row → ZMod 2)) (oab : Option P.OutSeed)

@[simp] theorem setB_T : (setB c ob oab).T = c.T := rfl
@[simp] theorem setB_b : (setB c ob oab).b = ob := rfl
@[simp] theorem setB_ab : (setB c ob oab).ab = oab := rfl
@[simp] theorem setB_K : (setB c ob oab).K = c.K := rfl
@[simp] theorem setB_vS : (setB c ob oab).vS = c.vS := rfl
@[simp] theorem setB_fin : (setB c ob oab).fin = c.fin := rfl
@[simp] theorem setB_eS : (setB c ob oab).eS = c.eS := rfl
@[simp] theorem setB_phase : (setB c ob oab).phase = c.phase := rfl
@[simp] theorem setB_coins : (setB c ob oab).coins = c.coins := rfl
@[simp] theorem setB_ρ : (setB c ob oab).ρ = c.ρ := rfl
theorem setB_self : setB c c.b c.ab = c := rfl
theorem route_setB (q : NetQ P) : route (setB c ob oab) q = route c q := rfl
theorem upd_setB (via : Option (Flight P)) : upd via (setB c ob oab) = setB (upd via c) ob oab := by
  cases via <;> rfl
theorem front1_setB (hK : c.K = none) :
    front1 (setB c ob oab) = ((front1 c).1, setB (front1 c).2 ob oab) := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ', ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  cases hK
  rfl

end SetB

theorem honestDecide_setB (c₁ : Core P) (ob : Option (P.Row → ZMod 2)) (oab : Option P.OutSeed)
    (rc : RecvCoins P) (cons : Bool) (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice)
    (y : BitVec P.wb) :
    honestDecide (setB c₁ ob oab) rc cons h f4 σ y =
      ((honestDecide c₁ rc cons h f4 σ y).1, setB (honestDecide c₁ rc cons h f4 σ y).2 ob oab) := by
  unfold honestDecide
  simp only [setB_T, setB_eS]
  rcases honestState c₁.T rc cons c₁.eS (some h) (some f4) y with _ | lab
  · rfl
  · dsimp only
    rcases Receiver.flight5 rc σ (some lab) with _ | f5 <;> rfl

section FramesSample

variable [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P)

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
theorem simDecide_setV (c₁ : Core P) (x : VSlot P) (s : SimCoins P) (cons : Bool)
    (h : P.Flight2) (f4 : P.Flight4) (y : BitVec P.wb) :
    (simDecide scfg (setV c₁ x) s cons h f4 y).eval =
      (simDecide scfg c₁ s cons h f4 y).eval.map (fun r => (r.1, setV r.2 x)) := by
  unfold simDecide
  simp only [setV_T, setV_eS]
  by_cases ha : simAccept c₁.T s cons c₁.eS (some h) (some f4) y = true
  · simp only [ha, ite_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rfl
  · simp only [ha, ite_false, Bool.false_eq_true, ProbComp.eval_pure, PMF.pure_map]
    rfl

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
theorem simDecide_setB (c₁ : Core P) (ob : Option (P.Row → ZMod 2)) (oab : Option P.OutSeed)
    (s : SimCoins P) (cons : Bool) (h : P.Flight2) (f4 : P.Flight4) (y : BitVec P.wb) :
    (simDecide scfg (setB c₁ ob oab) s cons h f4 y).eval =
      (simDecide scfg c₁ s cons h f4 y).eval.map (fun r => (r.1, setB r.2 ob oab)) := by
  unfold simDecide
  simp only [setB_T, setB_eS]
  by_cases ha : simAccept c₁.T s cons c₁.eS (some h) (some f4) y = true
  · simp only [ha, ite_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    rfl
  · simp only [ha, ite_false, Bool.false_eq_true, ProbComp.eval_pure, PMF.pure_map]
    rfl

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
theorem backStep_setV (kn : Knobs) (c₁ : Core P) (x : VSlot P) (s : SimCoins P) (h : P.Flight2)
    (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) :
    (backStep scfg kn (setV c₁ x) s h f4 σ y).eval =
      (backStep scfg kn c₁ s h f4 σ y).eval.map (fun r => (r.1, setV r.2 x)) := by
  rcases kn with ⟨bk, cons⟩
  cases bk
  · simp only [backStep, ProbComp.eval_pure, PMF.pure_map]
    exact congrArg PMF.pure (honestDecide_setV _ x _ _ _ _ _ _)
  · by_cases hb : badAt c₁.T s (some f4)
    · simp only [backStep, setV_T, hb, ite_true]
      exact simDecide_setV scfg _ x _ _ _ _ _
    · simp only [backStep, setV_T, hb, ite_false, ProbComp.eval_pure, PMF.pure_map]
      exact congrArg PMF.pure (honestDecide_setV _ x _ _ _ _ _ _)
  · exact simDecide_setV scfg _ x _ _ _ _ _

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
theorem backStep_setB (kn : Knobs) (c₁ : Core P) (ob : Option (P.Row → ZMod 2))
    (oab : Option P.OutSeed) (s : SimCoins P) (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice)
    (y : BitVec P.wb) :
    (backStep scfg kn (setB c₁ ob oab) s h f4 σ y).eval =
      (backStep scfg kn c₁ s h f4 σ y).eval.map (fun r => (r.1, setB r.2 ob oab)) := by
  rcases kn with ⟨bk, cons⟩
  cases bk
  · simp only [backStep, ProbComp.eval_pure, PMF.pure_map]
    exact congrArg PMF.pure (honestDecide_setB _ ob oab _ _ _ _ _ _)
  · by_cases hb : badAt c₁.T s (some f4)
    · simp only [backStep, setB_T, hb, ite_true]
      exact simDecide_setB scfg _ ob oab _ _ _ _ _
    · simp only [backStep, setB_T, hb, ite_false, ProbComp.eval_pure, PMF.pure_map]
      exact congrArg PMF.pure (honestDecide_setB _ ob oab _ _ _ _ _ _)
  · exact simDecide_setB scfg _ ob oab _ _ _ _ _

omit [Nonempty P.Table] in
theorem decision_setV (kn : Knobs) (c : Core P) (x : VSlot P) (h : P.Flight2) (f4 : P.Flight4)
    (σ : P.Choice) (y : BitVec P.wb) :
    (decision scfg kn (setV c x) h f4 σ y).eval =
      (decision scfg kn c h f4 σ y).eval.map (fun r => (r.1, setV r.2 x)) := by
  rw [decision_eq, decision_eq]
  simp only [ProbComp.eval_bind, PMF.map_bind, setV_b, setV_ab, core1_setV, setV_sc]
  refine congrArg _ (funext fun b => congrArg _ (funext fun ab => ?_))
  exact backStep_setV scfg kn _ x _ h f4 σ y

/-- A map of a law that fixes every value of it does not change it. -/
theorem map_eq_self_of_support {α : Type} (p : PMF α) (f : α → α)
    (hf : ∀ a ∈ p.support, f a = a) : p.map f = p :=
  calc p.map f = p.bind (fun a => PMF.pure (f a)) := rfl
    _ = p.bind PMF.pure :=
      Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun a ha => by rw [hf a ha]
    _ = p := PMF.bind_pure p

end FramesSample
/-! ### Kernel steps of handlers with imports -/

section KStep

variable {ι : Type} {spec : ι → Type} {σ₁ σ₂ β : Type}

/-- **The step hypothesis of `QMachine.run_eq_of_kernel` at one activation**, for handlers that may
call imports: the oracle answers every call of the activation (device operations and imports
together), from every state `t`. For a closed machine this is `run_eq_of_kernel`'s `step` at
`s`. -/
def KStepH (h₁ : σ₁ → ProbOracleComp spec (β × σ₁)) (h₂ : σ₂ → ProbOracleComp spec (β × σ₂))
    (μ : σ₂ → PMF σ₁) (s : σ₂) : Prop :=
  ∀ (τ : Type) (oracle : (x : ι) → StateT τ PMF (spec x)) (t : τ),
    (μ s).bind (fun s₁ => ProbOracleComp.runWith oracle (h₁ s₁) t) =
      (ProbOracleComp.runWith oracle (h₂ s) t).bind fun ((r, s'), t') =>
        (μ s').map fun s₁ => ((r, s₁), t')

/-- **The `keep` hypothesis of `QMachine.run_eq_of_kernel` at one activation**, for handlers that
may call imports. -/
def KKeepH (h₂ : σ₂ → ProbOracleComp spec (β × σ₂)) (Inv : σ₂ → Prop) (s : σ₂) : Prop :=
  ∀ (τ : Type) (oracle : (x : ι) → StateT τ PMF (spec x)) (t : τ), ∀ r s' t',
    ((r, s'), t') ∈ (ProbOracleComp.runWith oracle (h₂ s) t).support → Inv s'

/-- The activation `h s` runs as a common prefix `p`, then a private law `G a` of the reply (read
through `f`) and the new state. -/
def RunsAs {σ γ ρ : Type} (h : σ → ProbOracleComp spec (β × σ)) (s : σ)
    (p : ProbOracleComp spec γ) (G : γ → PMF (ρ × σ)) (f : ρ → β) : Prop :=
  ∀ (τ : Type) (oracle : (x : ι) → StateT τ PMF (spec x)) (t : τ),
    ProbOracleComp.runWith oracle (h s) t =
      (ProbOracleComp.runWith oracle p t).bind fun x => (G x.1).map fun r => ((f r.1, r.2), x.2)

/-- **A kernel step from a common prefix**: if both activations run as the prefix `p` and a
private law, it suffices that the kernel intertwines the private laws for every answer of `p`. -/
theorem kstepH_of_runsAs {γ ρ : Type} (h₁ : σ₁ → ProbOracleComp spec (β × σ₁))
    (h₂ : σ₂ → ProbOracleComp spec (β × σ₂)) (μ : σ₂ → PMF σ₁) (s : σ₂)
    (p : ProbOracleComp spec γ) (G₁ : σ₁ → γ → PMF (ρ × σ₁)) (G₂ : γ → PMF (ρ × σ₂)) (f : ρ → β)
    (h1 : ∀ s₁ ∈ (μ s).support, RunsAs h₁ s₁ p (G₁ s₁) f) (h2 : RunsAs h₂ s p G₂ f)
    (hG : ∀ a, (μ s).bind (fun s₁ => G₁ s₁ a) =
      (G₂ a).bind fun x => (μ x.2).map fun s₁ => (x.1, s₁)) :
    KStepH h₁ h₂ μ s := by
  intro τ oracle t
  rw [Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun s₁ hs₁ => h1 s₁ hs₁ τ oracle t, h2,
    PMF.bind_comm]
  simp only [PMF.bind_bind]
  refine congrArg _ (funext fun x => ?_)
  have hx := congrArg (fun q => q.map fun r : ρ × σ₁ => ((f r.1, r.2), x.2)) (hG x.1)
  simp only [PMF.map_bind] at hx
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] at hx ⊢
  exact hx

/-- The `keep` hypothesis from a common prefix. -/
theorem kkeepH_of_runsAs {γ ρ : Type} (h₂ : σ₂ → ProbOracleComp spec (β × σ₂)) (Inv : σ₂ → Prop)
    (s : σ₂) (p : ProbOracleComp spec γ) (G₂ : γ → PMF (ρ × σ₂)) (f : ρ → β)
    (h2 : RunsAs h₂ s p G₂ f) (hG : ∀ a, ∀ x ∈ (G₂ a).support, Inv x.2) : KKeepH h₂ Inv s := by
  intro τ oracle t r s' t' hx
  rw [h2, PMF.mem_support_bind_iff] at hx
  obtain ⟨y, -, hy⟩ := hx
  rw [PMF.mem_support_map_iff] at hy
  obtain ⟨x, hx, hxe⟩ := hy
  have : s' = x.2 := (congrArg (fun z => z.1.2) hxe).symm
  exact this ▸ hG _ x hx

/-- A private sample after a prefix runs as that prefix and the sample's law. -/
theorem runsAs_sample {σ γ ρ : Type} (h : σ → ProbOracleComp spec (β × σ)) (s : σ)
    (p : ProbOracleComp spec γ) (X : γ → ProbComp (ρ × σ)) (f : ρ → β)
    (hs : h s = p >>= fun a => ProbOracleComp.sample (X a) >>= fun r => pure (f r.1, r.2)) :
    RunsAs h s p (fun a => (X a).eval) f := by
  intro τ oracle t
  rw [hs, ProbOracleComp.runWith_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [ProbOracleComp.runWith_sample_bind]
  simp only [ProbOracleComp.runWith_pure]
  rfl

/-- A pure activation runs as the empty prefix and a point law. -/
theorem runsAs_pure {σ : Type} (h : σ → ProbOracleComp spec (β × σ)) (s : σ) (r : β × σ)
    (hs : h s = pure r) : RunsAs h s (pure ()) (fun _ => PMF.pure r) id := by
  intro τ oracle t
  rw [hs, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_pure, PMF.pure_bind, PMF.pure_map]
  rfl

/-- A call followed by a pure reply runs as the call and a point law. -/
theorem runsAs_query {σ : Type} (h : σ → ProbOracleComp spec (β × σ)) (s : σ) (o : ι) (r : β × σ)
    (hs : h s = ProbOracleComp.query (spec := spec) o >>= fun _ => pure r) :
    RunsAs h s (ProbOracleComp.query (spec := spec) o) (fun _ => PMF.pure r) id := by
  intro τ oracle t
  rw [hs, ProbOracleComp.runWith_bind]
  refine congrArg _ (funext fun x => ?_)
  rw [ProbOracleComp.runWith_pure, PMF.pure_map]
  rfl

/-- A map of a sample runs as the empty prefix and the mapped law. -/
theorem runsAs_mapSample {σ ρ' : Type} (h : σ → ProbOracleComp spec (β × σ)) (s : σ)
    (g : ρ' → β × σ) (X : ProbComp ρ') (hs : h s = g <$> ProbOracleComp.sample X) :
    RunsAs h s (pure ()) (fun _ => X.eval.map g) id := by
  intro τ oracle t
  rw [hs, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
    PMF.pure_bind, PMF.map_comp, PMF.map_comp]
  rfl

end KStep

end QromOT.BatchOTq.Sender.Back
