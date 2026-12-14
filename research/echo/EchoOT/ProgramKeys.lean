module

public import EchoOT.SessionOracle
public import EchoOT.SenderSim
public import EchoOT.HiddenPair

/-!
# Programming two normal keys for the corrupt-sender simulator

For distinct addresses, the two writes affect different entries. By
reconstructing the public keys with the resulting table, a reference
obtains exactly the keys that the simulator chose. These are equalities
at the programmed endpoint. Hiding the transition to that endpoint is
a separate distributional claim.
-/

public section

namespace EchoOT.ProgramKeys

variable {Sid K : Type} [DecidableEq Sid] [AddCommGroup K] [DecidableEq K]

def twoWrites (tables : Sid → K → K) (sid : Sid) (t p : Real.Branches K) : Sid → K → K :=
  let first := SessionOracle.writeEntry tables sid (t false) (p true - t true)
  SessionOracle.writeEntry first sid (t true) (p false - t false)

theorem reconstruct (tables : Sid → K → K) (sid : Sid) (t p : Real.Branches K)
    (distinct : t false ≠ t true) (b : Bool) :
    t b + twoWrites tables sid t p sid (t (!b)) = p b := by
  cases b <;> simp [twoWrites, SessionOracle.writeEntry, distinct]

theorem outside (tables : Sid → K → K) (sid other : Sid) (t p : Real.Branches K) (x : K)
    (h : other ≠ sid ∨ (x ≠ t false ∧ x ≠ t true)) :
    twoWrites tables sid t p other x = tables other x := by
  obtain hs | ⟨h₀, h₁⟩ := h
  · simp [twoWrites, SessionOracle.writeEntry, Function.update_of_ne hs]
  · by_cases hs : other = sid
    · subst other
      simp [twoWrites, SessionOracle.writeEntry, h₀, h₁]
    · simp [twoWrites, SessionOracle.writeEntry, Function.update_of_ne hs]

/-- At the endpoint of the LWE and programming hybrids, the simulator
can use the secret key for branch zero to answer for either real receiver branch. -/
theorem same_echo (P : Real.Primitives K) (correct : Real.Correct P) (tables : Sid → K → K)
    (sid : Sid) (t : Real.Branches K) (sk : Real.Branches P.Secret)
    (e : Real.Branches P.Error) (c : Real.Branches P.ChallengeCipher)
    (distinct : t false ≠ t true) (b : Bool)
    (opening : let p := fun i => P.normalKey (sk i) (e i)
      SenderSim.commonOpening P (fun i => t i + twoWrites tables sid t p sid (t (!i))) c) :
    P.decC (sk false) (c false) = P.decC (sk b) (c b) := by
  let p := fun i => P.normalKey (sk i) (e i)
  exact SenderSim.echo_agrees P correct _ c sk
    (fun i => ⟨e i, reconstruct tables sid t p distinct i⟩) opening b

/-- The classical addresses are published after the prefix. The same
post-disclosure continuation, possibly chosen from the published pair,
acts on both endpoint states. The oracle response encodes a field vector
into the binary XOR target used by the coherent gate. -/
theorem two_writes_prefix_gap {w : Nat} {Z Out : Type} [Fintype K] [Nontrivial K]
    [Fintype Z] [Fintype Out] (tables : Sid → K → K) (sid : Sid) (encode : K → BitVec w)
    (p : {e : K // e ≠ 0} → K → Real.Branches K)
    (between : ℕ → Hybrid.Registers K w Z →ₗᵢ[ℂ] Hybrid.Registers K w Z)
    (ψ : Hybrid.Registers K w Z) (unit : ‖ψ‖ = 1) (queries : ℕ)
    (post : {e : K // e ≠ 0} → K → Hybrid.Registers K w Z →ₗᵢ[ℂ] EuclideanSpace ℂ Out)
    (event : {e : K // e ≠ 0} → K → Finset Out) :
    let t := fun (e : {e : K // e ≠ 0}) (a : K) (b : Bool) => if b then a + e.val else a
    let H := encode ∘ tables sid
    let G := fun e a => encode ∘ twoWrites tables sid (t e a) (p e a) sid
    let refRun := Hybrid.run (fun i => Hybrid.queryRound H (between i)) ψ queries
    let modRun := fun e a => Hybrid.run (fun i => Hybrid.queryRound (G e a) (between i)) ψ queries
    (∑ e, (∑ a, |Cslib.Quantum.measureProb (post e a (modRun e a)) (event e a) -
                  Cslib.Quantum.measureProb (post e a refRun) (event e a)|) / (Fintype.card K : ℝ)) /
      (Fintype.card {e : K // e ≠ 0} : ℝ) ≤ 2 * queries * √(2 / (Fintype.card K : ℝ)) := by
  dsimp only
  apply HiddenPair.without_replacement_gap
  · intro e a x h₀ h₁
    exact congrArg encode (outside tables sid sid _ (p e a) x (Or.inr ⟨h₀, h₁⟩))
  · exact unit

end EchoOT.ProgramKeys
