module

public import QromOT.Security.OracleSimulation.TableHandler
public import QromOT.Security.OracleSimulation.ClosedPair
import CslibFrontier.Probability.PMF.Expect

/-! # Pair scores evaluated on the final OT handler state -/

public section

namespace QromOT.BatchOT

open Cslib Cslib.Quantum Cslib.Quantum.TableRegister
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum OracleHistory

variable {X : Type} [Fintype X] [DecidableEq X] {Val : X → Type} [∀ x, Fintype (Val x)]
  [∀ x, Nonempty (Val x)]
variable {O ιE : Type} {LE : ιE → Type} {Rp : ιE → Type}
  {M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE Rp}
  {Rest : Type} {e : M.State ≃ Table Val × Rest} {μ : PMF Rest} {cost : ιE → ℕ}
  {WZ : Type} [Wires WZ] [Wires O] {β : Type}

/-- A handler may keep arbitrary auxiliary state independent of its uniform table.
Only accesses to the distinguished table contribute to the pair bound. -/
theorem runState_score_le_of_outerCell
    [Fintype β] [Fintype M.State] {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] (hM : HandlerTableLocal M Rest e μ cost)
    {Z : ProbOracleComp (QPorts WZ LE Rp) β} {Q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost cost) Z Q) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (t : β → X × X) (G : β → Table Val → ℝ) (adm : X → X → Prop) (o : (z w : X) → Val z → X)
    (Γ : X → X → Table Val → ℝ) (ε : ℝ) (κ : ℕ)
    (ht : ∀ b, (t b).1 ≠ (t b).2) (hG : ∀ b T, 0 ≤ G b T)
    (hGΓ : ∀ b T, G b T ≤ Γ (t b).1 (t b).2 T ∧ G b T ≤ Γ (t b).2 (t b).1 T)
    (hΓ0 : ∀ z w T, 0 ≤ Γ z w T) (hΓ1 : ∀ z w T, Γ z w T ≤ 1) (hκ : 0 < κ)
    (hadm : ∀ z w T, ¬ adm z w → Γ z w T = 0)
    (hinj : ∀ z w, adm z w → Function.Injective (o z w))
    (hne : ∀ z w, adm z w → ∀ y, o z w y ≠ z)
    (hH2 : ∀ z w, adm z w → ∀ T : Table Val, (Fintype.card (Val (o z w (T z))) : ℝ)⁻¹ *
      ∑ v : Val (o z w (T z)), Γ z w (Function.update T (o z w (T z)) v) ≤ ε)
    (hκV : ∀ z w, adm z w → κ ≤ Fintype.card (Val z)) :
    ∑ x, (M.runState Z ρ x).toReal * G x.1 (e x.2).1 ≤
      pairLoss Q * (√ε + √((Q : ℝ) / κ)) ^ 2 := by
  classical
  let : Fintype (Table Val × Rest) := Fintype.ofEquiv M.State e
  let : Fintype Rest := Fintype.prodRight (α := Table Val)
  -- the run, split by the initial law
  have hA : M.runState Z ρ = (Cslib.Probability.PMF.uniformOfFintype (Table Val)).bind fun T =>
      μ.bind fun r => (ProbOracleComp.runWith (closedHandler (WZ ⊕ O))
        ((M.host WZ).runFrom Z (e.symm (T, r))) (zeroExtend ρ (Wires.card O))).map Prod.fst := by
    rw [QMachine.runState, ProbOracleComp.runWith_sample_bind, PMF.map_bind, hM.init,
      PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun T => ?_)
    rw [PMF.bind_map]
    rfl
  -- moving the final table out of the run
  have hmap : ∀ {γ : Type} (g : β × M.State → γ)
      (P : ProbOracleComp (ClosedPorts (WZ ⊕ O)) (β × M.State)),
      (ProbOracleComp.runWith (closedHandler (WZ ⊕ O)) (g <$> P)
        (zeroExtend ρ (Wires.card O))).map Prod.fst =
      ((ProbOracleComp.runWith (closedHandler (WZ ⊕ O)) P
        (zeroExtend ρ (Wires.card O))).map Prod.fst).map g := by
    intro γ g P
    rw [ProbOracleComp.runWith_map, PMF.map_comp, PMF.map_comp]
    rfl
  have hr : ∀ r, (Fintype.card (Table Val) : ℝ)⁻¹ * ∑ T, ∑ x,
      (((ProbOracleComp.runWith (closedHandler (WZ ⊕ O)) ((M.host WZ).runFrom Z (e.symm (T, r)))
        (zeroExtend ρ (Wires.card O))).map Prod.fst) x).toReal * G x.1 (e x.2).1 ≤
      pairLoss Q * (√ε + √((Q : ℝ) / κ)) ^ 2 := by
    intro r
    have hh := gatesTableLocal_runFrom hM hZ r
    have hl : TableLocal Ref Q fun T => Prod.fst <$> (M.host WZ).runFrom Z (e.symm (T, r)) := by
      refine (hh.map Prod.fst (P' := fun b => ∃ a, ∀ T, b T = a) ?_).toTableLocal Ref fun _ h => h
      rintro b ⟨y, r', hb⟩
      exact ⟨y, fun T => congrArg Prod.fst (hb T)⟩
    refine le_of_eq_of_le ?_ (closed_pair_le_of_outerCell hl (zeroExtend ρ (Wires.card O))
      t G adm o Γ ε κ ht hG hGΓ hΓ0 hΓ1 hκ hadm hinj hne hH2 hκV)
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    let restore (x : β × M.State) := (x.1, e.symm (T, (e x.2).2))
    have fixed := hh.map_eq_self T restore (by
      rintro b ⟨y, r', hb⟩
      simp only [restore, hb T, Equiv.apply_symm_apply])
    simp_rw [mul_comm (G _ T)]
    conv_lhs => rw [← fixed]
    rw [hmap, hmap, Cslib.Probability.PMF.sum_map_mul _ restore,
      Cslib.Probability.PMF.sum_map_mul _ (Prod.fst : β × M.State → β)]
    simp only [restore, Equiv.apply_symm_apply]
  have hu : ∀ T, ((Cslib.Probability.PMF.uniformOfFintype (Table Val)) T).toReal =
      (Fintype.card (Table Val) : ℝ)⁻¹ := fun T => by
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [hA, Cslib.Probability.PMF.sum_bind_mul]
  simp only [hu, Cslib.Probability.PMF.sum_bind_mul, ← Finset.mul_sum]
  exact average_initial_le μ _ _ hr

end QromOT.BatchOT
