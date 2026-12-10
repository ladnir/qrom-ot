module

public import EchoOT.NativeReplayActors
import all EchoOT.LocalUC
import all EchoOT.NativeReplay
import all EchoOT.NativeReplayActors
import all EchoOT.NativeReplaySignature

/-!
# A common-carrier timeline for the native read-only scheduler

Classical cursor state stores the endpoint, mail and both independent
clocks. The timeline is fixed before the oracle table is supplied. It
executes the two native circuit generators, routes their actual measured
commands, and can return an unconsumed command at a proof cut.
-/

public section

namespace EchoOT.NativeReplayScheduler

open Cslib.Quantum LocalUC NativeReplayTimeline NativeReplay NativeReplayActors
open NativeReplaySharedActivation NativeReplaySignature NativeReplayFlatten Finset
open scoped BigOperators

structure Snapshot (T : Type) where
  endpoint : T
  next : Owner := .environment
  mail : Mail := .start
  envLeft : ℕ
  sideLeft : ℕ

variable {O : Oracle} {n W : ℕ} {T R : Type} [Fintype R]

@[expose] def Snapshot.restore (H : O.Table n) (s : Snapshot T) : Cursor O n T :=
  ⟨s.endpoint,H,s.next,s.mail,s.envLeft,s.sideLeft⟩

@[expose] def Snapshot.capture (s : Cursor O n T) : Snapshot T :=
  ⟨s.endpoint,s.next,s.mail,s.envLeft,s.sideLeft⟩

theorem Snapshot.restore_capture (s : Cursor O n T) :
    (Snapshot.capture s).restore s.table = s := by cases s; rfl

inductive Result (T : Type) where
  | output (b : Bool)
  | exhausted
  | pending (s : Snapshot T) (q : Request)

@[expose] def Result.restore (H : O.Table n) : Result T → Leaf O n T
  | .output b => .output b
  | .exhausted => .exhausted
  | .pending s q => .pending (s.restore H) q

variable (M : Endpoint O n T)

private noncomputable def placeholder : O.Table n := fun x => Classical.choice (O.nonempty n x)

noncomputable def dispatch (s : Snapshot T) (q : Request) : Bool ⊕ Snapshot T :=
  match q.route M (s.restore placeholder) with
  | .done b => .inl b
  | .resume t => .inr (Snapshot.capture t)

theorem dispatch_native (readOnly : M.writes = none) (H : O.Table n) (s : Snapshot T) (q : Request) :
    q.route M (s.restore H) =
      match dispatch M s q with
      | .inl b => .done b
      | .inr t => .resume (t.restore H) := by
  cases q with
  | environment a =>
    cases a with
    | output | send | invalid => rfl
    | party i w =>
      cases h : M.partyInput.decode w <;>
        simp [dispatch, Request.route, envStep, routeWord, h, call, acknowledge, Snapshot.restore, Snapshot.capture]
  | side a =>
    cases a with
    | send | halt | invalid => rfl
    | party i w =>
      cases h : M.partyInput.decode w <;>
        simp [dispatch, Request.route, sideStep, routeWord, h, call, acknowledge, Snapshot.restore, Snapshot.capture]
    | schedule w =>
      cases h : M.networkQuery.decode w <;>
        simp [dispatch, Request.route, sideStep, h, call, acknowledge, Snapshot.restore, Snapshot.capture]
    | program w =>
      simp [dispatch, Request.route, sideStep, readOnly, acknowledge, Snapshot.restore, Snapshot.capture]

variable (fits : O.addressWidth n + O.answerWidth n ≤ W) (Z A : Controller O) (pub : Word)

structure Room (Z A : Controller O) (n W : ℕ) where
  zMemory : Z.workspace n ≤ W
  aMemory : A.workspace n ≤ W
  zActivation : ∀ w, (CircuitPort.Description Z.circuit n (Z.read n w)).width ≤ W
  aActivation : ∀ w, (CircuitPort.Description A.circuit n (A.read n w)).width ≤ W

variable (room : Room Z A n W)

abbrev Flow := Timeline fits (Ref W R) (Result T)

noncomputable def route (stop : Snapshot T → Request → Bool) (s : Snapshot T) (q : Request)
    (advance : Snapshot T → Flow (R := R) (T := T) fits) : Flow (R := R) (T := T) fits :=
  if stop s q then .terminal (.pending s q) else
    match dispatch M s q with
    | .inl b => .terminal (.output b)
    | .inr t => advance t

/-- Each macro step executes its input-dependent native instructions.
The larger per-instruction budget is computed separately from this fuel. -/
@[expose] noncomputable def run (stop : Snapshot T → Request → Bool) :
    ℕ → Snapshot T → Flow (R := R) (T := T) fits
  | 0, _ => .terminal .exhausted
  | fuel+1, s =>
    match s.next with
    | .environment =>
      if s.envLeft = 0 then .terminal .exhausted else
        let incoming := frame pub s.mail
        let x := Z.read n incoming
        let width := room.zActivation incoming
        activation fits Z x width (fun word =>
          let q := EnvAction.decode (List.ofFn (word ∘ Fin.castLEEmb
            (NativeReplayFixedActivation.outputCap Z.circuit n x width)))
          route M fits stop s (.environment q) (run stop fuel))
    | .side =>
      if s.sideLeft = 0 then
        run stop fuel {s with next := .environment, mail := .inactive}
      else
        let incoming := frame pub s.mail
        let x := A.read n incoming
        let width := room.aActivation incoming
        .localStep (swap (R := R) fits).toLinearIsometry <|
          activation fits A x width (fun word =>
            let q := SideAction.decode (List.ofFn (word ∘ Fin.castLEEmb
              (NativeReplayFixedActivation.outputCap A.circuit n x width)))
            .localStep (swap (R := R) fits).symm.toLinearIsometry
              (route M fits stop s (.side q) (run stop fuel)))

variable (H : O.Table n) (readOnly : M.writes = none)

include readOnly

open scoped Classical in
theorem run_evaluate (stop : Snapshot T → Request → Bool) (fuel : ℕ) (s : Snapshot T)
    (read : Result T → Space fits (Ref W R) → ℝ) (zero : ∀ b, read b 0 = 0)
    (nativeRead : Leaf O n T → World Z A (R := R) n → ℝ)
    (agrees : ∀ result v, read result (environmentMemory fits Z A room.zMemory room.aMemory v) =
      nativeRead (result.restore H) v)
    (v : World Z A (R := R) n) :
    (run M fits Z A pub room stop fuel s).evaluate (sessionTable O n H) read
        (environmentMemory fits Z A room.zMemory room.aMemory v) =
      (NativeReplay.run Z A M pub (fun s q => stop (Snapshot.capture s) q) fuel (s.restore H)).score nativeRead v := by
  induction fuel generalizing s v with
  | zero => exact agrees .exhausted v
  | succ fuel ih =>
    have routeEq (q : Request) (ψ : World Z A (R := R) n) :
        (route M fits stop s q (run M fits Z A pub room stop fuel)).evaluate (sessionTable O n H) read
          (environmentMemory fits Z A room.zMemory room.aMemory ψ) =
        (routeNode M (fun s q => stop (Snapshot.capture s) q) (s.restore H) q
          (NativeReplay.run Z A M pub (fun s q => stop (Snapshot.capture s) q) fuel)).score nativeRead ψ := by
      unfold route routeNode
      have same : Snapshot.capture (s.restore H) = s := by cases s; rfl
      simp only [same, dispatch_native M readOnly H s q]
      split
      · exact agrees (.pending s q) ψ
      · cases h : dispatch M s q with
        | inl b => exact agrees (.output b) ψ
        | inr t => exact ih t ψ
    cases owner : s.next with
    | environment =>
      by_cases clock : s.envLeft = 0
      · simp only [run, NativeReplay.runWith, Snapshot.restore, owner, clock, ↓reduceIte]
        exact agrees .exhausted v
      · simp only [run, NativeReplay.runWith, Snapshot.restore, owner, clock, ↓reduceIte, Tree.score,
          nativeEmitters, environment_residual]
        rw [environment_evaluate _ _ _ _ _ _ H _ read zero]
        apply sum_congr rfl
        intro o _
        rw [token_eq Z _ (room.zActivation (frame pub s.mail)), glue_comp]
        simpa only [Snapshot.restore, owner, NativeReplay.run, nativeEmitters] using
          routeEq (.environment (EnvAction.decode (List.ofFn o)))
          (envBranch Z A (Z.read n (frame pub s.mail)) H o v)
    | side =>
      by_cases clock : s.sideLeft = 0
      · simp only [run, NativeReplay.runWith, Snapshot.restore, owner, clock, ↓reduceIte]
        exact ih {s with next := .environment, mail := .inactive, sideLeft := 0} v
      · simp only [run, NativeReplay.runWith, Snapshot.restore, owner, clock, ↓reduceIte, Tree.score,
          nativeEmitters, side_residual, Script.evaluate]
        change (activation fits A _ (room.aActivation (frame pub s.mail)) _).evaluate _ _
          ((swap (R := R) fits) (environmentMemory fits Z A room.zMemory room.aMemory v)) = _
        rw [swap_environment, side_evaluate _ _ _ _ _ _ H _ read zero]
        apply sum_congr rfl
        intro o _
        rw [token_eq A _ (room.aActivation (frame pub s.mail)), glue_comp]
        simp only [Script.evaluate]
        change (route M fits stop s _ (run M fits Z A pub room stop fuel)).evaluate _ _
          ((swap (R := R) fits).symm (sideMemory fits Z A room.zMemory room.aMemory _)) = _
        rw [swap_symm_side]
        simpa only [Snapshot.restore, owner, NativeReplay.run, nativeEmitters] using
          routeEq (.side (SideAction.decode (List.ofFn o)))
          (sideBranch Z A (A.read n (frame pub s.mail)) H o v)

theorem dispatch_clocks (s t : Snapshot T) (q : Request) (e : dispatch M s q = .inr t) :
    t.envLeft ≤ s.envLeft ∧ t.sideLeft ≤ s.sideLeft := by
  let H : O.Table n := placeholder
  have h := dispatch_native M readOnly H s q
  rw [e] at h
  cases q with
  | environment act =>
    rw [Request.route] at h
    obtain ⟨env,side⟩ := envStep_clocks M (s.restore H) act h
    change t.envLeft = s.envLeft - 1 at env
    change t.sideLeft = s.sideLeft at side
    exact ⟨env.le.trans (Nat.sub_le _ _),side.le⟩
  | side act =>
    have h' : sideStep M (s.restore H) act = t.restore H := Progress.resume.inj h
    obtain ⟨env,side⟩ := sideStep_clocks M (s.restore H) act
    rw [h'] at env side
    exact ⟨env.le,side.trans (Nat.sub_le _ _)⟩

@[expose] def Result.valid (stop : Snapshot T → Request → Bool) (root : Snapshot T) :
    Result T → Prop
  | .pending s q => stop s q = true ∧ s.envLeft ≤ root.envLeft ∧ s.sideLeft ≤ root.sideLeft
  | .output _ | .exhausted => True

theorem run_valid (stop : Snapshot T → Request → Bool) (fuel : ℕ) (s : Snapshot T) :
    (run (R := R) M fits Z A pub room stop fuel s).every (Result.valid stop s) := by
  induction fuel generalizing s with
  | zero => trivial
  | succ fuel ih =>
    have routed (q : Request) :
        (route (R := R) M fits stop s q (run M fits Z A pub room stop fuel)).every (Result.valid stop s) := by
      unfold route
      split
      · exact ⟨‹_›,le_rfl,le_rfl⟩
      · cases h : dispatch M s q with
        | inl b => trivial
        | inr t =>
          obtain ⟨e,a⟩ := dispatch_clocks M readOnly s t q h
          apply Script.every_mono _ (ih t)
          intro b ok
          cases b with
          | output | exhausted => trivial
          | pending u q => exact ⟨ok.1,ok.2.1.trans e,ok.2.2.trans a⟩
    cases owner : s.next with
    | environment =>
      by_cases clock : s.envLeft = 0
      · simp [run, owner, clock, Script.every, Result.valid]
      · simp only [run, owner, clock, ↓reduceIte]
        exact NativeReplaySharedActivation.every _ _ _ _ _ _ (fun _ => routed _)
    | side =>
      by_cases clock : s.sideLeft = 0
      · simp only [run, owner, clock, ↓reduceIte]
        apply Script.every_mono _ (ih {s with next := .environment, mail := .inactive, sideLeft := 0})
        intro b ok
        cases b with
        | output | exhausted => trivial
        | pending u q => exact ⟨ok.1,ok.2.1,ok.2.2.trans (Nat.zero_le _)⟩
      · simp only [run, owner, clock, ↓reduceIte, Script.every]
        exact NativeReplaySharedActivation.every _ _ _ _ _ _ (fun _ => routed _)

omit readOnly

/-- Every activation takes its native instruction count plus at most four
layers for input, output, and the two actor-selecting wire permutations. -/
theorem run_within (stop : Snapshot T → Request → Bool) (fuel : ℕ) (s : Snapshot T)
    (cap : ℕ)
    (zCap : ∀ w, (CircuitPort.Description Z.circuit n (Z.read n w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description A.circuit n (A.read n w)).instructions.length ≤ cap) :
    (run (R := R) M fits Z A pub room stop fuel s).within (fuel * (cap+4)) := by
  induction fuel generalizing s with
  | zero => trivial
  | succ fuel ih =>
    let steps := fuel * (cap+4)
    have routed (q : Request) :
        (route (R := R) M fits stop s q (run M fits Z A pub room stop fuel)).within steps := by
      unfold route
      split
      · trivial
      · cases dispatch M s q with
        | inl b => trivial
        | inr t => exact ih t
    cases owner : s.next with
    | environment =>
      by_cases clock : s.envLeft = 0
      · simp [run, owner, clock, Script.within]
      · simp only [run, owner, clock, ↓reduceIte]
        refine Script.within_mono _ (NativeReplaySharedActivation.within _ _ _ _ _ steps
          (fun word => routed _)) ?_
        have instructions := zCap (frame pub s.mail)
        rw [Nat.succ_mul]
        change _ + steps + 2 ≤ steps + (cap+4)
        omega
    | side =>
      by_cases clock : s.sideLeft = 0
      · simp only [run, owner, clock, ↓reduceIte]
        exact Script.within_mono _ (ih _) (Nat.mul_le_mul_right _ (Nat.le_succ _))
      · simp only [run, owner, clock, ↓reduceIte]
        have post : ∀ word : LocalUC.Bits W,
            (.localStep (swap (R := R) fits).symm.toLinearIsometry
              (route M fits stop s (.side (SideAction.decode (List.ofFn (word ∘ Fin.castLEEmb
                (NativeReplayFixedActivation.outputCap A.circuit n (A.read n (frame pub s.mail))
                  (room.aActivation (frame pub s.mail))))))) (run M fits Z A pub room stop fuel)) :
              Flow (R := R) (T := T) fits).within (steps+1) :=
          fun _ => routed _
        refine Script.within_mono _ (small :=
          (CircuitPort.Description A.circuit n (A.read n (frame pub s.mail))).instructions.length +
            (steps+1) + 2 + 1) ?_ ?_
        · exact NativeReplaySharedActivation.within _ _ _ _ _ (steps+1) post
        · have instructions := aCap (frame pub s.mail)
          rw [Nat.succ_mul]
          change _ + (steps+1) + 2 + 1 ≤ steps + (cap+4)
          omega

@[expose] def Snapshot.rank (s : Snapshot T) : ℕ :=
  2*s.envLeft + s.sideLeft + if s.next = .side then 1 else 0

@[simp] theorem Snapshot.restore_rank (s : Snapshot T) (G : O.Table n) :
    (s.restore G).rank = s.rank := rfl

/-- The full horizon includes the final environment timeout, even when
either actor stops early. All extra timeline layers preserve memory. -/
@[expose] def horizon (s : Snapshot T) (stepCap : ℕ) := (s.rank+1) * (stepCap+4)

noncomputable def schedule (stop : Snapshot T → Request → Bool) (s : Snapshot T)
    (stepCap : ℕ) (dummy : O.Address n) :=
  (run (R := R) M fits Z A pub room stop (s.rank+1) s).schedule
    (fun _ : Fin W => false) dummy (horizon s stepCap)

theorem schedule_queries (stop : Snapshot T → Request → Bool) (s : Snapshot T)
    (stepCap : ℕ) (dummy : O.Address n) :
    MeasuredQueries.queries (schedule (R := R) M fits Z A pub room stop s stepCap dummy) = horizon s stepCap :=
  Script.schedule_queries _ _ _ _

noncomputable def observed (stop : Snapshot T → Request → Bool) (s : Snapshot T) (stepCap : ℕ)
    (h : History (LocalUC.Bits W) (horizon s stepCap)) : Option (Result T) :=
  (state (Script.control (fun _ : Fin W => false)) (run (R := R) M fits Z A pub room stop (s.rank+1) s) h).result

theorem environmentMemory_norm (v : World Z A (R := R) n) :
    ‖environmentMemory fits Z A room.zMemory room.aMemory v‖ = ‖v‖ := by
  unfold environmentMemory commonMemory
  simp only [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]

@[expose] def Result.accepted : Result T → Bool
  | .output b => b
  | .exhausted | .pending _ _ => false

private def leafAccepted : Leaf O n T → Bool
  | .output b => b
  | .exhausted | .pending _ _ => false

private theorem leaf_score (s : Tree (Joint Z A n R) (Leaf O n T))
    (valid : s.every (Leaf.validCut (fun _ _ => false))) (v : World Z A (R := R) n) :
    s.score (fun l ψ => if leafAccepted l then ‖ψ‖ ^ 2 else 0) v =
      s.score (NativeReplay.native Z A M pub) v := by
  induction s generalizing v with
  | leaf l =>
    cases l with
    | output b => rfl
    | exhausted => rfl
    | pending t q => simp [Tree.every, Leaf.validCut] at valid
  | observe c emit next ih =>
    simp only [Tree.score]
    exact sum_congr rfl fun x _ => ih x (valid x) _

include readOnly

/-- With no proof cut the fixed-width timeline returns exactly the native
environment decision, for every incoming subnormalized joint state. -/
theorem evaluate_accept (s : Snapshot T) (v : World Z A (R := R) n) :
    (run (R := R) M fits Z A pub room (fun _ _ => false) (s.rank+1) s).evaluate (sessionTable O n H)
       (fun b ψ => if b.accepted then ‖ψ‖ ^ 2 else 0)
       (environmentMemory fits Z A room.zMemory room.aMemory v) =
      LocalUC.accept Z A M pub (s.restore H) v := by
  have eq := run_evaluate M fits Z A pub room H readOnly (fun _ _ => false) (s.rank+1) s
    (fun b ψ => if b.accepted then ‖ψ‖ ^ 2 else 0) (by intro b; simp)
    (fun b ψ => if leafAccepted b then ‖ψ‖ ^ 2 else 0)
    (fun b ψ => by rw [environmentMemory_norm fits Z A room]; cases b <;> rfl) v
  rw [eq]
  have valid := runWith_valid Z A M pub (nativeEmitters (R := R) Z A) (fun _ _ => false)
    (s.rank+1) (s.restore H)
  rw [leaf_score M Z A pub _ valid]
  exact run_native Z A M pub (fun _ _ => false) _ (s.restore H) v (by rw [Snapshot.restore_rank]; omega)

/-- The flattened schedule measures precisely the weighted leaf events
of the original cursor. A classifier may use the stopped command and
endpoint result when deciding which branches to count. -/
theorem schedule_weight (stop : Snapshot T → Request → Bool) (s : Snapshot T)
    (stepCap : ℕ) (dummy : O.Address n)
    (zCap : ∀ w, (CircuitPort.Description Z.circuit n (Z.read n w)).instructions.length ≤ stepCap)
    (aCap : ∀ w, (CircuitPort.Description A.circuit n (A.read n w)).instructions.length ≤ stepCap)
    (weight : Result T → ℝ) (nativeWeight : Leaf O n T → ℝ)
    (same : ∀ b, weight b = nativeWeight (b.restore H))
    (v : World Z A (R := R) n) :
    (compile Z A M pub (fun c q => stop (Snapshot.capture c) q) (s.restore H)).score
        (fun b ψ => nativeWeight b * ‖ψ‖ ^ 2) v =
      ∑ h, ((observed (R := R) M fits Z A pub room stop s stepCap h).map weight).getD 0 *
        ‖MeasuredQueries.branch (sessionTable O n H)
          (DomainQuery.attach dummy (DomainQuery.scale (O.answerWidth n))
            (environmentMemory fits Z A room.zMemory room.aMemory v))
          (schedule M fits Z A pub room stop s stepCap dummy) h‖ ^ 2 := by
  have eq := run_evaluate M fits Z A pub room H readOnly stop (s.rank+1) s
    (fun b v => weight b * ‖v‖ ^ 2) (by simp)
    (fun b v => nativeWeight b * ‖v‖ ^ 2)
    (fun b u => by rw [same b, environmentMemory_norm fits Z A room]) v
  have cover := run_within (R := R) M fits Z A pub room stop (s.rank+1) s stepCap zCap aCap
  unfold compile
  rw [Snapshot.restore_rank, ← eq]
  exact Script.schedule_weight _ _ _ _ _ cover weight _

omit readOnly

open Cslib Turing.MultiTapeTM

/-- The same polynomial covers every path of either program. It bounds
the flattened coherent slots by charging every native instruction layer. -/
theorem exists_global_caps :
    ∃ W J : ℕ → ℕ, PolynomiallyBounded W ∧ PolynomiallyBounded J ∧
      ∀ n, (∃ _ : O.addressWidth n + O.answerWidth n ≤ W n, Room Z A n (W n)) ∧
        (∀ w, (CircuitPort.Description Z.circuit n (Z.read n w)).instructions.length ≤ J n) ∧
        (∀ w, (CircuitPort.Description A.circuit n (A.read n w)).instructions.length ≤ J n) := by
  obtain ⟨bz,pz,hz⟩ := Z.exists_step_bound
  obtain ⟨ba,pa,ha⟩ := A.exists_step_bound
  let cap := fun i => bz i + ba i
  have poly : PolynomiallyBounded cap := pz.add pa
  refine ⟨cap,cap,poly,poly,fun n => ?_⟩
  have z w := (hz n w).trans (Nat.le_add_right (bz n) (ba n))
  have a w := (ha n w).trans (Nat.le_add_left (ba n) (bz n))
  have zw w : (CircuitPort.Description Z.circuit n (Z.read n w)).width ≤ cap n :=
    (Nat.le_add_right _ _).trans (z w)
  have aw w : (CircuitPort.Description A.circuit n (A.read n w)).width ≤ cap n :=
    (Nat.le_add_right _ _).trans (a w)
  have zm := (Z.circuit.wellFormed n (Z.read n []).length).input_le
  have am := (A.circuit.wellFormed n (A.read n []).length).input_le
  have ofZ : Z.workspace n ≤ cap n := by
    rw [← Z.input_width n (Z.read n []).length]
    exact (Nat.le_add_left _ _).trans (zm.trans (zw []))
  have ofA : A.workspace n ≤ cap n := by
    rw [← A.input_width n (A.read n []).length]
    exact (Nat.le_add_left _ _).trans (am.trans (aw []))
  exact ⟨⟨commonFit Z n (Z.read n []) (zw []), ⟨ofZ,ofA,zw,aw⟩⟩,
    fun w => (Nat.le_add_left _ _).trans (z w), fun w => (Nat.le_add_left _ _).trans (a w)⟩

end EchoOT.NativeReplayScheduler
