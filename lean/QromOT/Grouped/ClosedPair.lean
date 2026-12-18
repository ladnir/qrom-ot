import QromOT.Grouped.Quantum
import QromOT.Grouped.Scene

/-! # Fresh-pair bound on a caller stopped at its first accepted packet -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Cells

open Layout Cslib Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.FreshPair
open scoped BigOperators

variable {A K P X D : Type} {V : X → Type} (C : Cells A K P X V)
  (ℓ : Layout A D P) [AddCommGroup P] [AddCommGroup K]
  [DecidableEq A] [DecidableEq X] [Fintype K] [∀ x, Fintype (V x)]
  [Fintype X] [∀ x, Nonempty (V x)] [Fintype P]

  {WZ : Type} [Wires WZ] {β : Type}
  [Fintype β] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
  {Z : Table V → ProbOracleComp (ClosedPorts WZ) β} {Q : ℕ}

open Shape.Encoding

def weight (Y : Table V → ProbOracleComp (ClosedPorts WZ) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (x : β × Table V) : ℝ :=
  (Fintype.card (Table V) : ℝ)⁻¹ * (closed (Y x.2) ρ x.1).toReal

private theorem outer_closed (hz : TableLocal Ref Q Z) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (t : β → X × X) (G : β → Table V → ℝ) (adm : X → X → Prop) (o : (z w : X) → V z → X)
    (Γ : X → X → Table V → ℝ) (ε : ℝ) (κ : ℕ)
    (ht : ∀ b, (t b).1 ≠ (t b).2) (hG : ∀ b T, 0 ≤ G b T)
    (hGΓ : ∀ b T, G b T ≤ Γ (t b).1 (t b).2 T ∧ G b T ≤ Γ (t b).2 (t b).1 T)
    (hΓ0 : ∀ z w T, 0 ≤ Γ z w T) (hΓ1 : ∀ z w T, Γ z w T ≤ 1) (hκ : 0 < κ)
    (hadm : ∀ z w T, ¬ adm z w → Γ z w T = 0)
    (hinj : ∀ z w, adm z w → Function.Injective (o z w))
    (hne : ∀ z w, adm z w → ∀ y, o z w y ≠ z)
    (hH2 : ∀ z w, adm z w → ∀ T : Table V, (Fintype.card (V (o z w (T z))) : ℝ)⁻¹ *
      ∑ v : V (o z w (T z)), Γ z w (Function.update T (o z w (T z)) v) ≤ ε)
    (hκV : ∀ z w, adm z w → κ ≤ Fintype.card (V z)) :
    ∑ x, weight Z ρ x * G x.1 x.2 ≤ freshLoss Q * (√ε + √((Q : ℝ) / κ)) ^ 2 := by
  classical
  have hsplit := splitBound_of_outerCell adm o Γ Q hΓ0 hΓ1 hκ hadm hinj hne hH2 hκV
  have hS : Eq4Setup (V := WZ) (Ref := Ref) Sparse Q t G Γ (√ε + √((Q : ℝ) / κ)) :=
    { sparsity := sparsityModel_sparse
      pair_ne := ht
      G_nonneg := hG
      Γ_nonneg := hΓ0
      G_le := fun b T => (hGΓ b T).1
      G_le_swap := fun b T => (hGΓ b T).2
      split := fun z w ξ hzw hξ hE => hsplit _ z w ξ hzw hξ hE }
  refine le_trans (le_of_eq ?_) (expect_score_le_deviceState hS hz le_rfl
    (fun ψ => sparse_allPlus ψ) ρ)
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [weight,closed,Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun b _ => by ring

/-- Bound the smaller score for any two distinct branches. An incomplete
execution can be assigned any default packet and only increases the bound. -/
theorem pair_closed {s : Score A K V} {ε : ℝ} (hs : C.Fresh s ε)
    (hz : TableLocal Ref Q Z) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (p : β → Packet K D) {a b : A} (hab : a ≠ b) :
    ∑ x, weight Z ρ x *
      min (s x.2 (C.keys ℓ x.2 (p x.1)) a)
          (s x.2 (C.keys ℓ x.2 (p x.1)) b) ≤
      freshLoss Q * (√ε + √((Q : ℝ) / Fintype.card P)) ^ 2 := by
  have : Nonempty P := ⟨0⟩
  let adm (z w : X) := ∃ r : Location A K D, z = C.addr ℓ r.p r.a ∧ w = C.addr ℓ r.p r.b
  refine outer_closed hz ρ
    (fun y => (C.addr ℓ (p y) a, C.addr ℓ (p y) b))
    (fun y T => min (s T (C.keys ℓ T (p y)) a) (s T (C.keys ℓ T (p y)) b))
    adm (C.next ℓ) (C.pairScore ℓ s) ε (Fintype.card P)
    (fun y he => hab (C.addr_inj ℓ he).1)
    (fun _ _ => le_min (hs.nonneg ..) (hs.nonneg ..)) ?_ ?_ ?_ Fintype.card_pos
    ?_ ?_ ?_ ?_ ?_
  · intro y T
    constructor
    · rw [C.score_place ℓ s ⟨p y,a,b,hab⟩ T]
      exact min_le_left _ _
    · rw [C.score_place ℓ s ⟨p y,b,a,Ne.symm hab⟩ T]
      exact min_le_right _ _
  · intro z w T
    unfold pairScore
    split
    · exact le_rfl
    · exact hs.nonneg ..
  · intro z w T
    unfold pairScore
    split
    · exact zero_le_one
    · exact hs.le_one ..
  · intro z w T hn
    unfold pairScore
    split
    · rfl
    · next r he =>
        have hplace := C.locate_eq ℓ he
        exact absurd ⟨r, (Prod.mk.inj hplace).1, (Prod.mk.inj hplace).2⟩ hn
  · rintro _ _ ⟨r,rfl,rfl⟩
    exact C.next_injective ℓ r
  · rintro _ _ ⟨r,rfl,rfl⟩ v
    rw [C.next_place ℓ r]
    exact C.disjoint _ _ _ _
  · rintro _ _ ⟨r,rfl,rfl⟩ T
    exact C.resample ℓ hs r T
  · rintro _ _ ⟨r,rfl,rfl⟩
    exact (Fintype.card_congr (Equiv.ofBijective _ (C.read_bij r.a (ℓ.inner r.p r.a)))).symm.le

end QromOT.BatchOT.Grouped.Cells
