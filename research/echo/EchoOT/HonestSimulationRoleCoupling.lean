module

public import EchoOT.HonestSimulationRoleCircuit
import all EchoOT.LocalUC

/-!
# Local contracts for collapsing a native wrapper into one virtual role

The comparison uses the actual ordinary native branches. Silent chains
run while the side owns control. Each wrapped activation keeps the exact
virtual adversary outcome, then runs a silent tail before the next
observable boundary. This supports entangled environment advice.
-/

public section

namespace EchoOT.HonestSimulation.Role

open LocalUC Finset
open scoped BigOperators

variable {O : Oracle} {n : ℕ} {T U R : Type} [Fintype R]
variable (Z A S : Controller O)
variable (macroEndpoint : Endpoint O n T) (physicalEndpoint : Endpoint O n U) (pub : Word)

abbrev Virtual := EuclideanSpace ℂ (Joint Z A n R)
abbrev Physical := EuclideanSpace ℂ (Joint Z S n R)

@[expose] def virtualEnv (s : Cursor O n T) (c : Word) :=
  envStep macroEndpoint s (EnvAction.decode c)

@[expose] def physicalEnv (t : Cursor O n U) (c : Word) :=
  envStep physicalEndpoint t (EnvAction.decode c)

abbrev exitSide {T : Type} (s : Cursor O n T) :=
  {s with next := .environment, mail := .inactive}

structure LocalCoupling where
  related : Cursor O n T → Virtual Z A (R := R) (n := n) →
    Cursor O n U → Physical Z S (R := R) (n := n) → Prop
  envFrame : ∀ s v t u, related s v t u → s.next = .environment →
    t.next = .environment ∧ t.envLeft = s.envLeft ∧ t.mail = s.mail
  envResult : ∀ s v t u, related s v t u → s.next = .environment → s.envLeft ≠ 0 →
    let x := Z.read n (frame pub s.mail)
    ∀ o : Z.Outcome n x,
      let v' := envBranch Z A x s.table o v
      let u' := envBranch Z S x t.table o u
      match virtualEnv macroEndpoint s (List.ofFn o), physicalEnv physicalEndpoint t (List.ofFn o) with
      | .done a, .done b => a = b ∧ ‖v'‖ = ‖u'‖
      | .resume s', .resume t' => related s' v' t' u'
      | _, _ => False
  sideExhausted : ∀ s v t u, related s v t u → s.next = .side → s.sideLeft = 0 →
    ∃ t' u', Nonempty (QuietChain Z S physicalEndpoint pub t u t' u') ∧ related (exitSide s) v t' u'
  sideLive : ∀ s v t u, related s v t u → s.next = .side → s.sideLeft ≠ 0 →
    let x := A.read n (frame pub s.mail)
    ∃ t₀ u₀, Nonempty (QuietChain Z S physicalEndpoint pub t u t₀ u₀) ∧
      t₀.next = .side ∧ t₀.sideLeft ≠ 0 ∧
      let y := S.read n (frame pub t₀.mail)
      ∃ index : A.Outcome n x ↪ S.Outcome n y,
        (∀ o : S.Outcome n y, (∀ j, index j ≠ o) → sideBranch Z S y t₀.table o u₀ = 0) ∧
        ∀ j, let out := index j
          let s' := sideStep macroEndpoint s (SideAction.decode (List.ofFn j))
          let t₁ := sideStep physicalEndpoint t₀ (SideAction.decode (List.ofFn out))
          let v' := sideBranch Z A x s.table j v
          let u₁ := sideBranch Z S y t₀.table out u₀
          ∃ t' u', Nonempty (QuietChain Z S physicalEndpoint pub t₁ u₁ t' u') ∧ related s' v' t' u'

private theorem zero_accept (t : Cursor O n U) :
    accept Z S physicalEndpoint pub t (0 : Physical Z S (R := R) (n := n)) = 0 := by
  have bounded := accept_bounds Z S physicalEndpoint pub t (0 : Physical Z S (R := R) (n := n))
  exact le_antisymm (by simpa using bounded.2) bounded.1

set_option maxHeartbeats 700000 in
/-- Compile an execution by proving only local cursor and residual maps.
The physical acceptance probability follows for every live continuation. -/
theorem LocalCoupling.accept_eq (C : LocalCoupling Z A S (R := R) macroEndpoint physicalEndpoint pub)
    (s : Cursor O n T) (v : Virtual Z A (R := R) (n := n))
    (t : Cursor O n U) (u : Physical Z S (R := R) (n := n))
    (same : C.related s v t u) :
    accept Z A macroEndpoint pub s v = accept Z S physicalEndpoint pub t u := by
  cases current : s.next with
  | environment =>
    obtain ⟨owner, clock, mail⟩ := C.envFrame s v t u same current
    rw [accept_environment Z A macroEndpoint pub s v current,
      accept_environment Z S physicalEndpoint pub t u owner, clock, mail]
    by_cases exhausted : s.envLeft = 0
    · simp [exhausted]
    · simp only [exhausted, ↓reduceIte]
      let x := Z.read n (frame pub s.mail)
      apply sum_congr rfl
      intro o _
      have map := C.envResult s v t u same current exhausted o
      dsimp only at map
      cases first : envStep macroEndpoint s (EnvAction.decode (List.ofFn o)) with
      | done a =>
        cases second : envStep physicalEndpoint t (EnvAction.decode (List.ofFn o)) with
        | resume b => simp [virtualEnv, physicalEnv, first, second] at map
        | done b =>
          obtain ⟨truth, norm⟩ := (show _ ∧ _ from by simpa [virtualEnv, physicalEnv, first, second] using map)
          rw [truth, norm]
      | resume s' =>
        cases second : envStep physicalEndpoint t (EnvAction.decode (List.ofFn o)) with
        | done b => simp [virtualEnv, physicalEnv, first, second] at map
        | resume t' =>
          have smaller := envStep_rank macroEndpoint s _ current exhausted first
          apply LocalCoupling.accept_eq C s' _ t'
          simpa [virtualEnv, physicalEnv, first, second] using map
  | side =>
    rw [accept_side Z A macroEndpoint pub s v current]
    by_cases exhausted : s.sideLeft = 0
    · simp only [exhausted, ↓reduceIte]
      obtain ⟨t',u',⟨chain⟩,next⟩ := C.sideExhausted s v t u same current exhausted
      have smaller : (exitSide s).rank < s.rank := by simp [Cursor.rank, current]
      rw [QuietChain.accept_eq Z S physicalEndpoint pub chain]
      simpa only [exitSide, exhausted] using LocalCoupling.accept_eq C (exitSide s) v t' u' next
    · simp only [exhausted, ↓reduceIte]
      obtain ⟨t₀,u₀,⟨chain⟩,owner,cost,index,vanishes,resumeAt⟩ :=
        C.sideLive s v t u same current exhausted
      rw [QuietChain.accept_eq Z S physicalEndpoint pub chain,
        accept_side Z S physicalEndpoint pub t₀ u₀ owner, ite_eq_right cost]
      dsimp only
      classical
      let x := A.read n (frame pub s.mail)
      let y := S.read n (frame pub t₀.mail)
      let f (o : S.Outcome n y) := accept Z S physicalEndpoint pub
        (sideStep physicalEndpoint t₀ (SideAction.decode (List.ofFn o))) (sideBranch Z S y t₀.table o u₀)
      have clean : ∑ o, f o = ∑ o ∈ (univ : Finset (A.Outcome n x)).map index, f o := by
        symm
        apply sum_subset (fun _ _ => mem_univ _)
        intro o _ outside
        have none (j) : index j ≠ o := fun eq => outside
          (Finset.mem_map.mpr ⟨j, mem_univ _, eq⟩)
        unfold f
        rw [vanishes o none, zero_accept]
      change _ = ∑ o, f o
      rw [clean, sum_map]
      apply sum_congr rfl
      intro j _
      obtain ⟨t',u',⟨tail⟩,next⟩ := resumeAt j
      have smaller := sideStep_rank macroEndpoint s (SideAction.decode (List.ofFn j)) current exhausted
      unfold f
      rw [QuietChain.accept_eq Z S physicalEndpoint pub tail]
      exact LocalCoupling.accept_eq C _ _ t' u' next
termination_by s.rank
decreasing_by all_goals assumption


section Replica
variable (I : Instance O) (setup : I.Public n) (H : O.Table n)
variable (packets : Packets (PrimitivesAt I n setup H))

/-- Instantiate the local comparison with the actual empty-corruption
macro and ideal endpoints. The virtual adversary keeps its own clock;
the native role's hidden clock is part of the local physical chains. -/
theorem replica_to_native_of_local
    (L : LocalCoupling Z A S (R := R) (replicaEndpoint I n setup H packets)
      (I.ideal n ∅ setup) (I.publicWord n ∅ setup))
    (virtualCursor : Cursor O n (Replica (I.primitives n setup).Message))
    (native : Cursor O n (Ideal.State (I.primitives n setup).Message))
    (logicalInput : Virtual Z A (R := R) (n := n))
    (physicalInput : Physical Z S (R := R) (n := n))
    (remembered : L.related virtualCursor logicalInput native physicalInput) :
    accept Z A (replicaEndpoint I n setup H packets) (I.publicWord n ∅ setup) virtualCursor logicalInput =
    accept Z S (I.ideal n ∅ setup) (I.publicWord n ∅ setup) native physicalInput :=
  LocalCoupling.accept_eq Z A S _ _ _ L virtualCursor logicalInput native physicalInput remembered

end Replica

end EchoOT.HonestSimulation.Role
