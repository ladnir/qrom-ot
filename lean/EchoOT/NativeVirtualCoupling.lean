module

public import EchoOT.HonestSimulationRoleCoupling
import all EchoOT.LocalUC

/-! Table-changing virtual side commands and their stuttering semantics.
A macro command can incorporate several private writes. Each corresponding
physical branch still uses the ordinary ideal scheduler for each write.
Both controllers see the same current table at every observable boundary. -/

public section

namespace EchoOT.NativeVirtualCoupling

open LocalUC Finset HonestSimulation.Role
open scoped BigOperators

variable {O : Oracle} {n : ℕ} {T U R : Type} [Fintype R]

structure VirtualStepper (O : Oracle) (n : ℕ) (T : Type) where
  step : Cursor O n T → SideAction → Cursor O n T
  rank : ∀ s act, s.next = .side → s.sideLeft ≠ 0 → (step s act).rank < s.rank

namespace VirtualStepper

def ordinary (M : Endpoint O n T) : VirtualStepper O n T where
  step := sideStep M
  rank := sideStep_rank M

/-- Perform the ordinary virtual command and install its resulting table.
The callback has no power over mail, roles or clocks. -/
def afterSide (M : Endpoint O n T)
    (table : Cursor O n T → SideAction → Cursor O n T → O.Table n) :
    VirtualStepper O n T where
  step := fun s a =>
    let t := sideStep M s a
    {t with table := table s a t}
  rank := sideStep_rank M

end VirtualStepper

variable (Z A S : Controller O)
  (macroEndpoint : Endpoint O n T) (physicalEndpoint : Endpoint O n U)
  (macroSide : VirtualStepper O n T) (pub : Word)

noncomputable def virtualAccept (s : Cursor O n T)
    (v : Virtual Z A (R := R) (n := n)) : ℝ :=
  match owner : s.next with
  | .environment =>
    if _left : s.envLeft = 0 then 0 else
      let x := Z.read n (frame pub s.mail)
      ∑ o, let v' := envBranch Z A x s.table o v
        match h : envStep macroEndpoint s (EnvAction.decode (List.ofFn o)) with
        | .done b => if b then ‖v'‖ ^ 2 else 0
        | .resume t => virtualAccept t v'
  | .side =>
    if _left : s.sideLeft = 0 then
      virtualAccept (exitSide s) v
    else
      let x := A.read n (frame pub s.mail)
      ∑ o, virtualAccept (macroSide.step s (SideAction.decode (List.ofFn o)))
        (sideBranch Z A x s.table o v)
termination_by s.rank
decreasing_by
  · exact envStep_rank macroEndpoint s _ owner _left h
  · simp [Cursor.rank, owner]
  · exact macroSide.rank s _ owner _left

theorem virtual_environment
    (s : Cursor O n T) (v : Virtual Z A (R := R) (n := n)) (owner : s.next = .environment) :
    virtualAccept Z A macroEndpoint macroSide pub s v = if s.envLeft = 0 then 0 else
      let x := Z.read n (frame pub s.mail)
      ∑ o, let v' := envBranch Z A x s.table o v
        match envStep macroEndpoint s (EnvAction.decode (List.ofFn o)) with
        | .done b => if b then ‖v'‖ ^ 2 else 0
        | .resume t => virtualAccept Z A macroEndpoint macroSide pub t v' := by
  rw [virtualAccept.eq_1]
  split
  · by_cases left : s.envLeft = 0
    · simp [left]
    · simp only [left, ↓reduceIte, ↓reduceDIte]
      apply Finset.sum_congr rfl
      intro o _
      cases envStep macroEndpoint s (EnvAction.decode (List.ofFn o)) <;> rfl
  · rename_i other
    rw [owner] at other
    cases other

theorem virtual_side
    (s : Cursor O n T) (v : Virtual Z A (R := R) (n := n)) (owner : s.next = .side) :
    virtualAccept Z A macroEndpoint macroSide pub s v = if s.sideLeft = 0 then
      virtualAccept Z A macroEndpoint macroSide pub (exitSide s) v
    else
      let x := A.read n (frame pub s.mail)
      ∑ o, virtualAccept Z A macroEndpoint macroSide pub
        (macroSide.step s (SideAction.decode (List.ofFn o))) (sideBranch Z A x s.table o v) := by
  rw [virtualAccept.eq_1]
  split
  · rename_i other
    rw [owner] at other
    cases other
  · by_cases left : s.sideLeft = 0 <;> simp [left]

theorem ordinary_accept (M : Endpoint O n T)
    (s : Cursor O n T) (v : Virtual Z A (R := R) (n := n)) :
    virtualAccept Z A M (.ordinary M) pub s v = accept Z A M pub s v := by
  cases owner : s.next with
  | environment =>
    rw [virtual_environment Z A M (.ordinary M) pub s v owner, accept_environment Z A M pub s v owner]
    by_cases exhausted : s.envLeft = 0
    · simp only [exhausted, ↓reduceIte]
    · simp only [exhausted, ↓reduceIte]
      apply sum_congr rfl
      intro o _
      cases step : envStep M s (EnvAction.decode (List.ofFn o)) with
      | done => rfl
      | resume t =>
        have smaller := envStep_rank M s _ owner exhausted step
        exact ordinary_accept M t _
  | side =>
    rw [virtual_side Z A M (.ordinary M) pub s v owner, accept_side Z A M pub s v owner]
    by_cases exhausted : s.sideLeft = 0
    · simp only [exhausted, ↓reduceIte]
      have smaller : (exitSide s).rank < s.rank := by simp [Cursor.rank, owner]
      simpa only [exitSide, exhausted] using ordinary_accept M (exitSide s) v
    · simp only [exhausted, ↓reduceIte]
      apply sum_congr rfl
      intro o _
      have smaller := sideStep_rank M s (SideAction.decode (List.ofFn o)) owner exhausted
      exact ordinary_accept M _ _
termination_by s.rank
decreasing_by all_goals assumption


structure Coupling where
  related : Cursor O n T → Virtual Z A (R := R) (n := n) →
    Cursor O n U → Physical Z S (R := R) (n := n) → Prop
  envFrame : ∀ s v t u, related s v t u → s.next = .environment →
    t.next = .environment ∧ t.envLeft = s.envLeft ∧ t.mail = s.mail ∧ t.table = s.table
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
      t₀.next = .side ∧ t₀.sideLeft ≠ 0 ∧ t₀.table = s.table ∧
      let y := S.read n (frame pub t₀.mail)
      ∃ index : A.Outcome n x ↪ S.Outcome n y,
        (∀ o : S.Outcome n y, (∀ j, index j ≠ o) → sideBranch Z S y t₀.table o u₀ = 0) ∧
        ∀ j, let out := index j
          let s' := macroSide.step s (SideAction.decode (List.ofFn j))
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
theorem Coupling.accept_eq (C : Coupling Z A S (R := R) macroEndpoint physicalEndpoint macroSide pub)
    (s : Cursor O n T) (v : Virtual Z A (R := R) (n := n))
    (t : Cursor O n U) (u : Physical Z S (R := R) (n := n))
    (same : C.related s v t u) :
    virtualAccept Z A macroEndpoint macroSide pub s v = accept Z S physicalEndpoint pub t u := by
  cases current : s.next with
  | environment =>
    obtain ⟨owner, clock, mail, table⟩ := C.envFrame s v t u same current
    rw [virtual_environment Z A macroEndpoint macroSide pub s v current,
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
          apply Coupling.accept_eq C s' _ t'
          simpa [virtualEnv, physicalEnv, first, second] using map
  | side =>
    rw [virtual_side Z A macroEndpoint macroSide pub s v current]
    by_cases exhausted : s.sideLeft = 0
    · simp only [exhausted, ↓reduceIte]
      obtain ⟨t',u',⟨chain⟩,next⟩ := C.sideExhausted s v t u same current exhausted
      have smaller : (exitSide s).rank < s.rank := by simp [Cursor.rank, current]
      rw [QuietChain.accept_eq Z S physicalEndpoint pub chain]
      simpa only [exitSide, exhausted] using Coupling.accept_eq C (exitSide s) v t' u' next
    · simp only [exhausted, ↓reduceIte]
      obtain ⟨t₀,u₀,⟨chain⟩,owner,cost,table,index,vanishes,resumeAt⟩ :=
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
      have smaller := macroSide.rank s (SideAction.decode (List.ofFn j)) current exhausted
      unfold f
      rw [QuietChain.accept_eq Z S physicalEndpoint pub tail]
      exact Coupling.accept_eq C _ _ t' u' next
termination_by s.rank
decreasing_by all_goals assumption


end EchoOT.NativeVirtualCoupling
