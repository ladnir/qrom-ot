module

public import EchoOT.HonestSimulationDecision
public import EchoOT.NativeReplayTimeline
import all EchoOT.DomainQuery
import all EchoOT.Hybrid
import all EchoOT.LocalUC

/-!
# Trusted classical reads on the LWE decision circuit's scratch bus

The oracle answer is measured before it controls the next request. The
query registers then return to a fixed basis state, leaving the entire
retained quantum state and reference untouched.
-/

public section

namespace EchoOT.HonestSimulation.Decision

open Cslib.Quantum LocalUC Finset NativeReplayTimeline
open scoped BigOperators Classical

variable {O : Oracle} {n w : ℕ} {Z : Type} [Fintype Z]

abbrev Token (O : Oracle) (n w : ℕ) := O.Address n × BitVec w
abbrev Space (O : Oracle) (n w : ℕ) (Z : Type) [Fintype Z] :=
  Hybrid.Registers (O.Address n) w Z

@[expose] noncomputable def attachToken (r : Token O n w) (v : EuclideanSpace ℂ Z) : Space O n w Z :=
  WithLp.toLp 2 fun (y,z) => if y = r then v z else 0

theorem attachToken_norm (r : Token O n w) (v : EuclideanSpace ℂ Z) :
    ‖attachToken r v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Fintype.sum_prod_type]
  change (∑ t : Token O n w, ∑ z : Z, ‖if t = r then v z else 0‖ ^ 2) = _
  rw [sum_comm]
  exact sum_congr rfl (fun z _ => by simp [apply_ite norm, ite_pow])

@[expose] noncomputable def permToken (e : Equiv.Perm (Token O n w)) :
    Space O n w Z →ₗᵢ[ℂ] Space O n w Z :=
  DomainQuery.reindex (e.prodCongr (Equiv.refl Z))

theorem permToken_attach (e : Equiv.Perm (Token O n w)) (r : Token O n w) (v : EuclideanSpace ℂ Z) :
    permToken e (attachToken r v) = attachToken (e r) v := by
  ext ⟨x,z⟩
  change (if e.symm x = r then v z else 0) = (if x = e r then v z else 0)
  simp only [Equiv.symm_apply_eq]

theorem queryToken_attach (H : O.Address n → BitVec w) (a : O.Address n) (v : EuclideanSpace ℂ Z) :
    Hybrid.queryGate H (attachToken (a,0#w) v) = attachToken (a,H a) v := by
  change permToken (GlobalOracle.basisPermutation H) (attachToken (a,0#w) v) = _
  rw [permToken_attach, GlobalOracle.reference_read]

@[expose] noncomputable def emitToken :
    Space O n w Z →ₗᵢ[ℂ] EuclideanSpace ℂ (Token O n w × (Token O n w × Z)) where
  toFun v := WithLp.toLp 2 fun (c,r,z) => if c = r then v (r,z) else 0
  map_add' p q := by ext ⟨c,r,z⟩; by_cases h : c = r <;> simp [h]
  map_smul' a p := by ext ⟨c,r,z⟩; by_cases h : c = r <;> simp [h]
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq]
    rw [Fintype.sum_prod_type]
    change (∑ c : Token O n w, ∑ rz : Token O n w × Z, ‖if c = rz.1 then v rz else 0‖ ^ 2) = _
    rw [sum_comm]
    exact sum_congr rfl (fun rz _ => by simp [apply_ite norm, ite_pow])

theorem token_residual (c r : Token O n w) (v : EuclideanSpace ℂ Z) :
    ClassicalPort.residual c (emitToken (attachToken r v)) = if c = r then attachToken r v else 0 := by
  ext ⟨y,z⟩
  by_cases h : c = r
  · subst c
    change (if r = y then (if y = r then v z else 0) else 0) =
      (if r = r then attachToken r v else 0) (y,z)
    rw [ite_eq_left rfl]
    by_cases e : y = r
    · subst y
      simp [attachToken]
    · rw [ite_eq_right (Ne.symm e)]
      simp [attachToken, e]
  · change (if c = y then (if y = r then v z else 0) else 0) =
      (if c = r then attachToken r v else 0) (y,z)
    rw [ite_eq_right h]
    by_cases e : y = r
    · subst y
      rw [ite_eq_right h]
      rfl
    · rw [ite_eq_right e]
      split <;> rfl

abbrev ReadScript (O : Oracle) (n w : ℕ) (Z X : Type) [Fintype Z] :=
  Script (O.Address n) Z (Token O n w) w X

variable (scratch : O.Address n) (decode : ∀ a : O.Address n, BitVec w → O.Value n a)

@[expose] noncomputable def lowerRead {X : Type} : Reads O n X → ReadScript O n w Z X
  | .done x => .terminal x
  | .lookup a follow =>
    .localStep (permToken (Equiv.swap (scratch,0#w) (a,0#w))) <|
    .oracle some (fun _ => 0#w) <|
    .observe emitToken (fun out =>
      .localStep (permToken (Equiv.swap out (scratch,0#w))) (lowerRead (follow (decode a out.2))))

theorem script_zero {A Z X B : Type} {w : ℕ} [Fintype A] [Fintype Z] [Fintype X]
    (s : Script A Z X w B) (H : A → BitVec w) (score : B → Hybrid.Registers A w Z → ℝ)
    (zero : ∀ b, score b 0 = 0) : s.evaluate H score 0 = 0 := by
  induction s with
  | terminal b => exact zero b
  | localStep g rest ih => simpa only [Script.evaluate, map_zero] using ih
  | oracle a fixed rest ih => simpa only [Script.evaluate, map_zero] using ih
  | observe emit next ih => simp only [Script.evaluate, map_zero, ih, sum_const_zero]

theorem lowerRead_evaluate {X : Type}
    (G : O.Table n) (H : O.Address n → BitVec w) (faithful : ∀ a, decode a (H a) = G a)
    (p : Reads O n X) (score : X → Space O n w Z → ℝ) (zero : ∀ x, score x 0 = 0)
    (v : EuclideanSpace ℂ Z) :
    (lowerRead scratch decode p).evaluate H score (attachToken (scratch,0#w) v) =
      score (p.run G) (attachToken (scratch,0#w) v) := by
  induction p with
  | done => rfl
  | lookup a follow ih =>
    rw [lowerRead, Script.evaluate, permToken_attach, Equiv.swap_apply_left]
    have unchanged : DomainQuery.table some (fun _ : O.Address n => 0#w) H = H := rfl
    rw [Script.evaluate, unchanged, queryToken_attach, Script.evaluate, sum_eq_single (a,H a)]
    · rw [token_residual, ite_eq_left rfl, Script.evaluate, permToken_attach, Equiv.swap_apply_left, faithful]
      exact ih (G a)
    · intro c _ different
      rw [token_residual, ite_eq_right different, Script.evaluate, map_zero, script_zero _ _ _ zero]
    · simp

/-- Charge a uniform bound on every decoded transcript. An inconsistent
counterfactual answer has zero weight but still receives a circuit branch. -/
@[expose] def readWithin {X : Type} : Reads O n X → ℕ → Prop
  | .done _, _ => True
  | .lookup .., 0 => False
  | .lookup _ k, cap+1 => ∀ v, readWithin (k v) cap

theorem lowerRead_within {X : Type} (p : Reads O n X) (cap : ℕ)
    (proof : readWithin p cap) :
    (lowerRead (Z := Z) scratch decode p).within (4 * cap) := by
  induction p generalizing cap with
  | done => trivial
  | lookup a follow ih =>
    cases cap with
    | zero => exact False.elim proof
    | succ fuel =>
      rw [show 4 * (fuel+1) = 4*fuel+1+1+1+1 by omega]
      intro out
      exact ih (decode a out.2) fuel (proof _)

theorem readWithin_bind {X Y : Type} (p : Reads O n X) (next : X → Reads O n Y)
    (first last : ℕ) (start : readWithin p first) (finish : ∀ x, readWithin (next x) last) :
    readWithin (bindRead next p) (first + last) := by
  induction p generalizing first with
  | done x =>
    change readWithin (next x) (first + last)
    have mono (r : Reads O n Y) (small big : ℕ) (fits : readWithin r small) (le : small ≤ big) :
        readWithin r big := by
      induction r generalizing small big with
      | done => trivial
      | lookup _ _ ih =>
        cases small with
        | zero => exact False.elim fits
        | succ s =>
          cases big with
          | zero => omega
          | succ b =>
            intro v
            exact ih v s b (fits v) (by omega)
    exact mono _ last _ (finish x) (by omega)
  | lookup a k ih =>
    cases first with
    | zero => exact False.elim start
    | succ f =>
      rw [show f+1+last = f+last+1 by omega]
      intro v
      exact ih v f (start v)

omit [Fintype Z] in
theorem preprocess_within {K : Type} [AddCommGroup K] {P : Real.Primitives K}
    (Q : OracleRoutines O n P) (k a : K) (tape : Real.SenderTape P)
    (cap : ℕ) (proof : ∀ t keys c, readWithin (Q.prove t keys c tape.challenge tape.challengeCoins tape.proofCoins) cap) :
    readWithin (preprocess Q k a tape) (2 + 2*cap) := by
  unfold preprocess
  have Kbound : readWithin (cacheKeys Q k a) 2 := fun _ _ => trivial
  have Pbound (state : KeyCache K) (b : Bool) : readWithin (proveCached Q k a tape state b) cap :=
    proof _ _ _
  rw [show 2 + 2*cap = 2 + (cap + (cap+0)) by omega]
  apply readWithin_bind _ _ 2 _ Kbound
  intro keys
  apply readWithin_bind _ _ cap _ (Pbound keys false)
  intro π
  apply readWithin_bind _ _ cap 0 (Pbound keys true)
  intro _
  trivial

/-- Embedding a proof-domain script into the joint oracle preserves its
uniform depth bound, including counterfactual encoded answers. -/
theorem readProgram_within {K A V Pad : ℕ → Type}
    [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (D : ProofDomains.Family K A V Pad) (i : ℕ) {X : Type}
    (p : ProofInterface.Action (A i) (V i) false X) {cap : ℕ} (bound : p.within cap) :
    readWithin (D.readProgram i p) cap := by
  induction p generalizing cap with
  | done => trivial
  | read a k ih =>
    cases cap with
    | zero => exact False.elim bound
    | succ cap =>
      intro v
      exact ih _ (bound (D.proofAnswer i a v))
  | program permission => cases permission

end EchoOT.HonestSimulation.Decision
