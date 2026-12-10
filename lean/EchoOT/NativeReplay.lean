module

public import EchoOT.LocalUC
import all EchoOT.LocalUC

/-!
# Measured replay of the native single-session cursor

An execution path carries the emitted outcome and its subnormalized joint
workspace at each activation. A proof can stop after a command is emitted
and before the owning endpoint consumes it. Filling that cut with ordinary
routing recovers the native execution, including all later activations.

The tree is a semantic representation of all possible paths. Resource
accounting charges each actual path and covers the actor circuits. Trusted
port encoding, sampling and endpoint computations have separate costs.
-/

public section

namespace EchoOT.NativeReplay

open LocalUC Cslib Cslib.Quantum Finset Turing.MultiTapeTM
open scoped BigOperators

/-- A proof boundary after the actor's activation and before command routing. -/
inductive Request where
  | environment (command : EnvAction)
  | side (command : SideAction)

namespace Request

@[expose] def route {O : Oracle} {n : ℕ} {T : Type} (M : Endpoint O n T)
    (s : Cursor O n T) : Request → Progress O n T
  | .environment command => envStep M s command
  | .side command => .resume (sideStep M s command)

end Request

inductive Leaf (O : Oracle) (n : ℕ) (T : Type) where
  | output (b : Bool)
  | exhausted
  | pending (s : Cursor O n T) (q : Request)

/-- Resource charge attached to a real measured activation. -/
structure Charge where
  owner : Owner
  qubits : ℕ
  gates : ℕ
  queries : ℕ
  descriptionBits : ℕ

def Charge.ofWord {O : Oracle} (owner : Owner) (C : Controller O) (n : ℕ) (incoming : Word) :
    Charge :=
  let D := C.circuit.description n (C.read n incoming).length
  ⟨owner, D.width, D.instructions.gateCount, D.instructions.queryCount,
    (encOracleCircuitDescription D).length⟩

/-- Total resource charge for one activation. Each named coordinate is
bounded by this sum. -/
def Charge.size (c : Charge) : ℕ := c.qubits + c.gates + c.queries + c.descriptionBits

/-- Use the encoded native descriptions to get a uniform polynomial bound
on all four charges over the controller's capped receive port. -/
theorem Charge.exists_step_bound {O : Oracle} (C : Controller O) :
    ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧
      ∀ owner n incoming, (Charge.ofWord owner C n incoming).size ≤ B n := by
  have poly : PolynomiallyBounded (fun n => C.receive.eval n + 1) := by
    refine polynomiallyBounded_iff_le.mpr ⟨C.receive.scale + 1, C.receive.degree, fun n => ?_⟩
    unfold Budget.eval
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
  obtain ⟨a,e,lengthCap⟩ := polynomiallyBounded_iff_le.mp poly
  obtain ⟨c,d,encoded⟩ := C.circuit.computableInPolyTime_description.polyBounded_length.exists_le
  have bound (n len : ℕ) : (encOracleCircuitDescription (C.circuit.description n len)).length ≤
      c * (2*n + len + 2)^d := by
    have size : (encOracleInputSize ⟨n,len⟩).length + 1 = 2*n + len + 2 := by
      simp only [encOracleInputSize_apply, encOracleInputSizeFields, length_encPair,
        encUnary_apply, List.length_replicate]
      omega
    simpa only [size] using encoded ⟨n,len⟩
  refine ⟨fun n => ((2 * c) * (a + 2)^d) * (n + 1)^((e+1)*d),
    polynomiallyBounded_iff_le.mpr ⟨(2*c)*(a+2)^d, (e+1)*d, fun _ => le_rfl⟩, ?_⟩
  intro owner n incoming
  let D := C.circuit.description n (C.read n incoming).length
  have total : (Charge.ofWord owner C n incoming).size ≤ 2 * (encOracleCircuitDescription D).length := by
    change D.width + D.instructions.gateCount + D.instructions.queryCount +
      (encOracleCircuitDescription D).length ≤ _
    rw [Nat.add_assoc D.width, D.instructions.gateCount_add_queryCount]
    have enc := D.width_add_length_le_encoding_length
    omega
  have len := (C.read_length_le n incoming).trans (lengthCap n)
  have growth : 2*n + (C.read n incoming).length + 2 ≤ (a+2) * (n+1)^(e+1) := by
    have powLe : (n+1)^e ≤ (n+1)^(e+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have linLe : n+1 ≤ (n+1)^(e+1) := by
      calc
        _ = (n+1)^1 := by simp
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    calc
      _ ≤ a * (n+1)^e + 2 * (n+1) := by omega
      _ ≤ (a+2) * (n+1)^(e+1) := by
        rw [Nat.add_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ powLe) (Nat.mul_le_mul_left _ linLe)
  calc
    _ ≤ 2 * (encOracleCircuitDescription D).length := total
    _ ≤ 2 * (c * (2 * n + (C.read n incoming).length + 2)^d) :=
      Nat.mul_le_mul_left 2 (bound n (C.read n incoming).length)
    _ ≤ (2*c) * (((a+2) * (n+1)^(e+1))^d) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left growth d)
    _ = _ := by simp only [mul_pow, ← pow_mul, Nat.mul_assoc]

/-- A finite adaptive tree whose nodes are measured isometries. The
interpreter supplies the incoming quantum state to the actual branch. -/
inductive Tree (W B : Type) [Fintype W] : Type 1
  | leaf (result : B)
  | observe {X : Type} [outcomes : Fintype X] (charge : Charge)
      (emit : EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ (X × W)) (next : X → Tree W B)

namespace Tree

variable {W B : Type} [Fintype W]

@[expose] noncomputable def score (read : B → EuclideanSpace ℂ W → ℝ) :
    Tree W B → EuclideanSpace ℂ W → ℝ
  | .leaf result, ψ => read result ψ
  | .observe (outcomes := _) _ emit next, ψ =>
    ∑ o, score read (next o) (ClassicalPort.residual o (emit ψ))

/-- The charges of a particular execution path, including zero-weight paths. -/
inductive Path : Tree W B → List Charge → B → Prop
  | leaf (result : B) : Path (.leaf result) [] result
  | observe {X : Type} [finite : Fintype X] {c : Charge}
      {emit : EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ (X × W)} {next : X → Tree W B}
      (o : X) {cost result} : Path (next o) cost result →
        Path (.observe (outcomes := finite) c emit next) (c :: cost) result

/-- An invariant of the result at every leaf. -/
@[expose] def every (p : B → Prop) : Tree W B → Prop
  | .leaf b => p b
  | .observe (outcomes := _) _ _ next => ∀ o, every p (next o)

theorem every_path {p : B → Prop} {tree : Tree W B} {cost : List Charge} {b : B}
    (each : tree.every p) (path : tree.Path cost b) : p b := by
  induction path with
  | leaf => exact each
  | observe o _ ih => exact ih (each o)

end Tree

section Replay

variable {O : Oracle} {n : ℕ} {T R : Type} [Fintype R]
variable (Z A : Controller O) (M : Endpoint O n T) (pub : Word)

abbrev World (n : ℕ) := EuclideanSpace ℂ (Joint Z A n R)

/-- Small interface for replaying a complete native activation as a measured
node. The linear residual operations, including its reference correlations,
are assembled into an isometry by the native total-weight identity. -/
private noncomputable def pack {X W : Type} [Fintype X] [Fintype W]
    (branch : X → EuclideanSpace ℂ W →ₗ[ℂ] EuclideanSpace ℂ W)
    (total : ∀ v, ∑ o, ‖branch o v‖ ^ 2 = ‖v‖ ^ 2) :
    EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ (X × W) where
  toFun v := WithLp.toLp 2 fun ow => branch ow.1 v ow.2
  map_add' v w := by ext p; simp
  map_smul' c v := by ext p; simp
  norm_map' v := by
    let u : EuclideanSpace ℂ (X × W) := WithLp.toLp 2 fun ow => branch ow.1 v ow.2
    apply (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg v)).mp
    exact (ClassicalPort.sum_weight u).symm.trans (total v)

noncomputable def environment (x : Word) (H : O.Table n) :
    World Z A (R := R) n →ₗᵢ[ℂ] EuclideanSpace ℂ (Z.Outcome n x × Joint Z A n R) :=
  pack (fun o => {
    toFun := envBranch Z A x H o
    map_add' v w := by simp [envBranch, Controller.branch]
    map_smul' c v := by simp [envBranch, Controller.branch] }) (envBranch_total Z A x H)

noncomputable def side (x : Word) (H : O.Table n) :
    World Z A (R := R) n →ₗᵢ[ℂ] EuclideanSpace ℂ (A.Outcome n x × Joint Z A n R) :=
  pack (fun o => {
    toFun := sideBranch Z A x H o
    map_add' v w := by simp [sideBranch, Controller.branch]
    map_smul' c v := by simp [sideBranch, Controller.branch] }) (sideBranch_total Z A x H)

@[simp] theorem environment_residual (x : Word) (H : O.Table n) (o : Z.Outcome n x)
    (v : World Z A (R := R) n) :
    ClassicalPort.residual o (environment Z A x H v) = envBranch Z A x H o v := by
  unfold environment pack
  rfl

@[simp] theorem side_residual (x : Word) (H : O.Table n) (o : A.Outcome n x)
    (v : World Z A (R := R) n) :
    ClassicalPort.residual o (side Z A x H v) = sideBranch Z A x H o v := by
  unfold side pack
  rfl

/-- The two measured actors' implementations share only the scheduler
interface. Both receive the native input and the current dependent table. -/
structure Emitters (Z A : Controller O) (n : ℕ) (R : Type) [Fintype R] where
  environment : (x : Word) → O.Table n →
    World Z A (R := R) n →ₗᵢ[ℂ] EuclideanSpace ℂ (Z.Outcome n x × Joint Z A n R)
  side : (x : Word) → O.Table n →
    World Z A (R := R) n →ₗᵢ[ℂ] EuclideanSpace ℂ (A.Outcome n x × Joint Z A n R)

@[expose] noncomputable def nativeEmitters : Emitters Z A n R :=
  ⟨environment Z A, side Z A⟩

noncomputable def routeNode {W : Type} [Fintype W] (stop : Cursor O n T → Request → Bool)
    (s : Cursor O n T) (q : Request)
    (advance : Cursor O n T → Tree W (Leaf O n T)) : Tree W (Leaf O n T) :=
  if stop s q then .leaf (.pending s q) else
    match q.route M s with
    | .done b => .leaf (.output b)
    | .resume t => advance t

/-- The fuel bounds the proof recursion. The actor clocks still decide runtime
activation, and only a native activation contributes to the charge. -/
@[expose] noncomputable def runWith (emitters : Emitters Z A n R)
    (stop : Cursor O n T → Request → Bool) :
    ℕ → Cursor O n T → Tree (Joint Z A n R) (Leaf O n T)
  | 0, _ => .leaf .exhausted
  | fuel + 1, s =>
    match s.next with
    | .environment =>
      if s.envLeft = 0 then .leaf .exhausted else
        let input := frame pub s.mail
        .observe (Charge.ofWord .environment Z n input) (emitters.environment (Z.read n input) s.table)
          fun o => routeNode M stop s (.environment (EnvAction.decode (List.ofFn o)))
            (runWith emitters stop fuel)
    | .side =>
      if s.sideLeft = 0 then
        runWith emitters stop fuel {s with next := .environment, mail := .inactive}
      else
        let input := frame pub s.mail
        .observe (Charge.ofWord .side A n input) (emitters.side (A.read n input) s.table)
          fun o => routeNode M stop s (.side (SideAction.decode (List.ofFn o)))
            (runWith emitters stop fuel)

noncomputable abbrev run := runWith Z A M pub (nativeEmitters (R := R) Z A)

/-- The native cursor rank supplies enough proof fuel for every branch. The
added one allows the final environment timeout to be recorded as a leaf. -/
noncomputable def compile (stop : Cursor O n T → Request → Bool) (s : Cursor O n T) :
    Tree (Joint Z A n R) (Leaf O n T) := run Z A M pub stop (s.rank + 1) s

/-- Continue a pending command with its native dispatch and the same residual
workspace. A proof filling the cut neither reruns the emitter nor introduces
an additional scheduled activation. -/
noncomputable def native : Leaf O n T → World Z A (R := R) n → ℝ
  | .output b, ψ => if b then ‖ψ‖ ^ 2 else 0
  | .exhausted, _ => 0
  | .pending s q, ψ =>
    match q.route M s with
    | .done b => if b then ‖ψ‖ ^ 2 else 0
    | .resume t => accept Z A M pub t ψ

theorem run_native (stop : Cursor O n T → Request → Bool) (fuel : ℕ) (s : Cursor O n T)
    (ψ : World Z A (R := R) n) (enough : s.rank < fuel) :
    (run Z A M pub stop fuel s).score (native Z A M pub) ψ = accept Z A M pub s ψ := by
  induction fuel generalizing s ψ with
  | zero => omega
  | succ fuel ih =>
    cases owner : s.next with
    | environment =>
      rw [accept_environment Z A M pub s ψ owner]
      by_cases clock : s.envLeft = 0
      · simp [runWith, owner, clock, Tree.score, native]
      · simp only [runWith, owner, clock, ↓reduceIte, Tree.score, nativeEmitters, environment_residual]
        apply sum_congr rfl
        intro o _
        let q := EnvAction.decode (List.ofFn o)
        change (routeNode M stop s (.environment q) (run Z A M pub stop fuel)).score
          (native Z A M pub) _ = _
        by_cases cut : stop s (.environment q)
        · simp only [routeNode, cut, ↓reduceIte, Tree.score, native, Request.route, q]
          rfl
        · simp only [routeNode, cut, Bool.false_eq_true, ↓reduceIte, Request.route]
          cases next : envStep M s q with
          | done b => simp [Tree.score, native, next, q] at *
          | resume t =>
            have decreases := envStep_rank M s q owner clock next
            change (run Z A M pub stop fuel t).score _ _ = _
            rw [ih t _ (by omega)]
    | side =>
      rw [accept_side Z A M pub s ψ owner]
      by_cases clock : s.sideLeft = 0
      · simp only [runWith, owner, clock, ↓reduceIte]
        apply ih
        simp [Cursor.rank, owner] at enough ⊢
        omega
      · simp only [runWith, owner, clock, ↓reduceIte, Tree.score, nativeEmitters, side_residual]
        apply sum_congr rfl
        intro o _
        let q := SideAction.decode (List.ofFn o)
        change (routeNode M stop s (.side q) (run Z A M pub stop fuel)).score
          (native Z A M pub) _ = _
        by_cases cut : stop s (.side q)
        · simp only [routeNode, cut, ↓reduceIte, Tree.score, native, Request.route, q]
        · simp only [routeNode, cut, Bool.false_eq_true, ↓reduceIte, Request.route]
          have decreases := sideStep_rank M s q owner clock
          exact ih _ _ (by omega)

theorem compile_native (stop : Cursor O n T → Request → Bool) (s : Cursor O n T)
    (ψ : World Z A (R := R) n) :
    (compile Z A M pub stop s).score (native Z A M pub) ψ = accept Z A M pub s ψ :=
  run_native Z A M pub stop _ s ψ (Nat.lt_succ_self _)

@[expose] def Request.live : Cursor O n T → Request → Prop
  | s, .environment _ => s.next = .environment ∧ s.envLeft ≠ 0
  | s, .side _ => s.next = .side ∧ s.sideLeft ≠ 0

@[expose] def Leaf.validCut (stop : Cursor O n T → Request → Bool) : Leaf O n T → Prop
  | .pending s q => stop s q = true ∧ q.live s
  | .output _ | .exhausted => True

private theorem routeNode_valid (stop : Cursor O n T → Request → Bool) (s : Cursor O n T)
    (q : Request) (live : q.live s)
    (advance : Cursor O n T → Tree (Joint Z A n R) (Leaf O n T))
    (preserve : ∀ t, (advance t).every (Leaf.validCut stop)) :
    (routeNode M stop s q advance).every (Leaf.validCut stop) := by
  unfold routeNode
  split
  · exact ⟨‹_›, live⟩
  · cases q.route M s with
    | done b => trivial
    | resume t => exact preserve t

/-- A pending result is the first matching measured command, at a live
activation of its owner. Exhausted clocks and unsuccessful dispatches
can never manufacture such a result. -/
theorem runWith_valid (emitters : Emitters Z A n R) (stop : Cursor O n T → Request → Bool)
    (fuel : ℕ) (s : Cursor O n T) :
    (runWith Z A M pub emitters stop fuel s).every (Leaf.validCut stop) := by
  induction fuel generalizing s with
  | zero => trivial
  | succ fuel ih =>
    cases who : s.next with
    | environment =>
      by_cases clock : s.envLeft = 0
      · simp [runWith, who, clock, Tree.every, Leaf.validCut]
      · simp only [runWith, who, clock, ↓reduceIte, Tree.every]
        intro o
        exact routeNode_valid Z A M stop s (.environment _) ⟨who, clock⟩ _ ih
    | side =>
      by_cases clock : s.sideLeft = 0
      · simpa only [runWith, who, clock, ↓reduceIte] using
          ih {s with next := .environment, mail := .inactive, sideLeft := 0}
      · simp only [runWith, who, clock, ↓reduceIte, Tree.every]
        intro o
        exact routeNode_valid Z A M stop s (.side _) ⟨who, clock⟩ _ ih

theorem compile_valid (stop : Cursor O n T → Request → Bool) (s : Cursor O n T) :
    (compile (R := R) Z A M pub stop s).every (Leaf.validCut stop) :=
  runWith_valid Z A M pub (nativeEmitters Z A) stop _ s

private theorem envStep_clocks (s : Cursor O n T) (command : EnvAction) {t : Cursor O n T}
    (next : envStep M s command = .resume t) :
    t.envLeft = s.envLeft - 1 ∧ t.sideLeft = s.sideLeft := by
  cases command with
  | output b => simp [envStep] at next
  | send w => cases next; exact ⟨rfl, rfl⟩
  | party i w =>
    cases next
    unfold routeWord
    split <;> exact ⟨rfl, rfl⟩
  | invalid => cases next; exact ⟨rfl, rfl⟩

private theorem sideStep_clocks (s : Cursor O n T) (command : SideAction) :
    (sideStep M s command).envLeft = s.envLeft ∧
      (sideStep M s command).sideLeft ≤ s.sideLeft - 1 := by
  cases command with
  | party i w => simp only [sideStep, routeWord]; split <;> exact ⟨rfl, le_rfl⟩
  | send w => simp [sideStep]
  | schedule w => simp only [sideStep]; split <;> exact ⟨rfl, le_rfl⟩
  | program w => simp only [sideStep]; split <;> exact ⟨rfl, le_rfl⟩
  | halt => simp [sideStep]
  | invalid => simp [sideStep, acknowledge]

/-- Charge only actual activations, even on malformed or zero-weight branches
and on the last activation before a cut. Bounds apply separately to each clock. -/
theorem run_path_bound (stop : Cursor O n T → Request → Bool) (fuel : ℕ) (s : Cursor O n T)
    (envCap sideCap : ℕ)
    (envBound : ∀ incoming, (Charge.ofWord .environment Z n incoming).size ≤ envCap)
    (sideBound : ∀ incoming, (Charge.ofWord .side A n incoming).size ≤ sideCap)
    {cost : List Charge} {result : Leaf O n T}
    (path : ((run Z A M pub stop fuel s : Tree (Joint Z A n R) _)).Path cost result) :
    (cost.map Charge.size).sum ≤ s.envLeft * envCap + s.sideLeft * sideCap := by
  induction fuel generalizing s cost result with
  | zero =>
    change (Tree.leaf (W := Joint Z A n R) (Leaf.exhausted (O := O) (n := n) (T := T))).Path
      cost result at path
    cases path
    simp
  | succ fuel ih =>
    cases owner : s.next with
    | environment =>
      by_cases clock : s.envLeft = 0
      · simp only [runWith, owner, clock, ↓reduceIte] at path
        cases path
        simp
      · simp only [runWith, owner, clock, ↓reduceIte] at path
        cases path with
        | observe o rest =>
          rename_i tailCost
          have step := envBound (frame pub s.mail)
          let q := EnvAction.decode (List.ofFn o)
          change (routeNode M stop s (.environment q) (run Z A M pub stop fuel)).Path tailCost result at rest
          have tail : (tailCost.map Charge.size).sum ≤
              (s.envLeft - 1) * envCap + s.sideLeft * sideCap := by
            by_cases cut : stop s (.environment q)
            · simp only [routeNode, cut, ↓reduceIte] at rest
              cases rest
              exact Nat.zero_le _
            · simp only [routeNode, cut, Bool.false_eq_true, ↓reduceIte, Request.route] at rest
              cases next : envStep M s q with
              | done b =>
                rw [next] at rest
                cases rest
                exact Nat.zero_le _
              | resume t =>
                rw [next] at rest
                obtain ⟨env,side⟩ := envStep_clocks M s q next
                simpa only [env, side] using ih t rest
          have h : s.envLeft - 1 + 1 = s.envLeft := by omega
          simp only [List.map_cons, List.sum_cons]
          rw [← h, Nat.add_mul, Nat.one_mul]
          omega
    | side =>
      by_cases clock : s.sideLeft = 0
      · simp only [runWith, owner, clock, ↓reduceIte] at path
        exact ih {s with next := .environment, mail := .inactive, sideLeft := 0} path |>.trans
          (by simp [clock])
      · simp only [runWith, owner, clock, ↓reduceIte] at path
        cases path with
        | observe o rest =>
          rename_i tailCost
          have step := sideBound (frame pub s.mail)
          let q := SideAction.decode (List.ofFn o)
          change (routeNode M stop s (.side q) (run Z A M pub stop fuel)).Path tailCost result at rest
          have tail : (tailCost.map Charge.size).sum ≤
              s.envLeft * envCap + (s.sideLeft - 1) * sideCap := by
            by_cases cut : stop s (.side q)
            · simp only [routeNode, cut, ↓reduceIte] at rest
              cases rest
              exact Nat.zero_le _
            · simp only [routeNode, cut, Bool.false_eq_true, ↓reduceIte, Request.route] at rest
              obtain ⟨env,side⟩ := sideStep_clocks M s q
              refine (ih _ rest).trans ?_
              rw [env]
              exact Nat.add_le_add_left (Nat.mul_le_mul_right _ side) _
          have h : s.sideLeft - 1 + 1 = s.sideLeft := by omega
          simp only [List.map_cons, List.sum_cons]
          rw [← h, Nat.add_mul, Nat.one_mul]
          omega

/-- Total circuit resource charge along any path beginning within the two
declared controller clocks. This bound also pays for every coherent query. -/
theorem exists_path_bound :
    ∃ B : ℕ → ℕ, PolynomiallyBounded B ∧
      ∀ n {T R : Type} [Fintype R] (M : Endpoint O n T) (pub : Word)
        (stop : Cursor O n T → Request → Bool) (s : Cursor O n T),
        s.envLeft ≤ Z.activations.eval n → s.sideLeft ≤ A.activations.eval n →
        ∀ {cost result}, (compile Z A M pub stop s : Tree (Joint Z A n R) _).Path cost result →
          (cost.map Charge.size).sum ≤ B n := by
  obtain ⟨BZ,pZ,hZ⟩ := Charge.exists_step_bound Z
  obtain ⟨BA,pA,hA⟩ := Charge.exists_step_bound A
  refine ⟨fun n => Z.activations.eval n * BZ n + A.activations.eval n * BA n,
    (Z.activations.polynomiallyBounded.mul pZ).add (A.activations.polynomiallyBounded.mul pA), ?_⟩
  intro n T R _ M pub stop s z a cost result path
  exact (run_path_bound Z A M pub stop _ s _ _ (hZ .environment n) (hA .side n) path).trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ z) (Nat.mul_le_mul_right _ a))

section Initialized

open scoped ENNReal

variable (I : Instance O) (C : Finset (Fin 2))

/-- Average over trusted native setup, oracle tables and private tapes. -/
noncomputable def average {X : Type} (law : PMF X) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x, law x * f x

theorem realAccept_eq
    (stop : ∀ p H, Cursor O n (Network.State ((I.routines n p).bind H)) → Request → Bool)
    (ψ : World Z A (R := R) n) :
    I.realAccept n C Z A ψ =
      (average (I.setup n).eval fun p => average (O.sample n) fun H =>
        average (I.realTapes n p H).eval fun tapes =>
          let M := I.real n C p H
          let pub := I.publicWord n C p
          let s : Cursor O n _ :=
            { endpoint := Network.initial tapes
              table := H
              envLeft := Z.activations.eval n
              sideLeft := A.activations.eval n }
          ENNReal.ofReal ((compile Z A M pub (stop p H) s).score (native Z A M pub) ψ)).toReal := by
  simp only [LocalUC.Instance.realAccept, compile_native, LocalUC.Instance.average, average]

theorem idealAccept_eq
    (stop : ∀ p, Cursor O n (Ideal.State (I.primitives n p).Message) → Request → Bool)
    (ψ : World Z A (R := R) n) :
    I.idealAccept n C Z A ψ =
      (average (I.setup n).eval fun p => average (O.sample n) fun H =>
        let M := I.ideal n C p
        let pub := I.publicWord n C p
        let s : Cursor O n _ :=
          { endpoint := Ideal.initial (I.primitives n p).Message C
            table := H
            envLeft := Z.activations.eval n
            sideLeft := A.activations.eval n }
        ENNReal.ofReal ((compile Z A M pub (stop p) s).score (native Z A M pub) ψ)).toReal := by
  simp only [LocalUC.Instance.idealAccept, compile_native, LocalUC.Instance.average, average]

end Initialized

end Replay

end EchoOT.NativeReplay
