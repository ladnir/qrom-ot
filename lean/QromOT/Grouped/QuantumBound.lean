module

public import QromOT.Grouped.Clip
public import QromOT.Grouped.Quantum

@[expose] public section

namespace QromOT.BatchOT.Grouped.Cells

open Layout Cslib Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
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


variable [Fintype A] [Nonempty A]

/-- Expected cost of discarding all but a maximum-score branch, for a
classical packet that the caller can choose adaptively. The maximizer is
defined on the packet and table alone. For four choices the two coefficients
are 3 and 6. Q bounds calls to the table, independently of running time. -/
theorem discarded_quantum (s : Score A K V)
    (hs : ∀ T k a, s T k a ≤ 1)
    (hside : ∀ T a p (v : V (C.f a p)), s (Function.update T (C.f a p) v) = s T)
    {τ c : ℝ} (hc : 0 < c)
    (hme : ∀ T k a, (𝔼 v : K, s T (Function.update k a v) a ^ 2) ≤ τ^2)
    (hM : HandlerTableLocal M Rest e μ cost)
    {Z : ProbOracleComp (QPorts WZ LE Rp) β} {Q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost cost) Z Q) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (p : β → Packet K D) :
    ∃ keep : Packet K D → Table V → A,
      (∀ q T a, s T (C.keys ℓ T q) a ≤ s T (C.keys ℓ T q) (keep q T)) ∧
      (∑ x, (M.runState Z ρ x).toReal *
        ∑ a ∈ Finset.univ.erase (keep (p x.1) (e x.2).1),
          s (e x.2).1 (C.keys ℓ (e x.2).1 (p x.1)) a) ≤
      (↑(Fintype.card A - 1) : ℝ) * c +
        (Fintype.card A : ℝ) * (↑(Fintype.card A - 1) : ℝ) / 2 *
          (pairLoss Q * (√(τ^2 / (4*c)) + √((Q : ℝ) / Fintype.card P)) ^ 2) := by
  have hm (q : Packet K D) (T : Table V) :
      ∃ a, ∀ b, s T (C.keys ℓ T q) b ≤ s T (C.keys ℓ T q) a := by
    obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ
      (s T (C.keys ℓ T q)) Finset.univ_nonempty
    exact ⟨a, fun b => ha b (Finset.mem_univ _)⟩
  choose keep hk using hm
  refine ⟨keep,hk, ?_⟩
  refine clip_discard (fun x => (M.runState Z ρ x).toReal)
    (fun _ => ENNReal.toReal_nonneg) (Cslib.Probability.PMF.sum_toReal _)
    (fun x => s (e x.2).1 (C.keys ℓ (e x.2).1 (p x.1)))
    (fun x => keep (p x.1) (e x.2).1) (fun x => hk _ _) c ?_
  exact fun _ _ hab => C.pair_quantum ℓ (clip_fresh s hs hside hc hme) hM hZ ρ p hab

end QromOT.BatchOT.Grouped.Cells
