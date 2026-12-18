module

public import QromOT.Grouped.Score
public import CslibFrontier.Crypto.Protocols.UC.Quantum.FreshPair.TableOracle

/-!
# Quantum freshness for any two branches of a group

The experiment ends with a classical packet, possibly selected by a quantum
caller after querying the whole table. The score sees that same final table.
The two branches need not share a ciphertext head.
-/

@[expose] public section

namespace QromOT.BatchOT.Grouped.Cells

open Layout Cslib Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.FreshPair
open scoped BigOperators

variable {A K P X D : Type} {V : X → Type} (C : Cells A K P X V)
  (ℓ : Layout A D P) [AddCommGroup P] [AddCommGroup K]
  [DecidableEq A] [DecidableEq X] [Fintype K] [∀ x, Fintype (V x)]
  [Fintype X] [∀ x, Nonempty (V x)] [Fintype P]
  {O ιE : Type} {LE : ιE → Type} {Rp : ιE → Type}
  {M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE Rp}
  {Rest : Type} {e : M.State ≃ Table V × Rest} {μ : PMF Rest} {cost : ιE → ℕ}
  {WZ : Type} [Wires WZ] [Wires O] {β : Type}
  [Fintype β] [Fintype M.State] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- Bound the smaller score for any two distinct branches. An incomplete
execution can be assigned any default packet and only increases the bound. -/
theorem pair_quantum {s : Score A K V} {ε : ℝ} (hs : C.Fresh s ε)
    (hM : M.HandlerTableLocal Rest e μ cost)
    {Z : ProbOracleComp (QPorts WZ LE Rp) β} {Q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost cost) Z Q) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (p : β → Packet K D) {a b : A} (hab : a ≠ b) :
    ∑ x, (M.runState Z ρ x).toReal *
      min (s (e x.2).1 (C.keys ℓ (e x.2).1 (p x.1)) a)
          (s (e x.2).1 (C.keys ℓ (e x.2).1 (p x.1)) b) ≤
      freshLoss Q * (√ε + √((Q : ℝ) / Fintype.card P)) ^ 2 := by
  have : Nonempty P := ⟨0⟩
  let adm (z w : X) := ∃ r : Location A K D, z = C.addr ℓ r.p r.a ∧ w = C.addr ℓ r.p r.b
  refine QMachine.runState_score_le_of_outerCell hM hZ ρ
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
