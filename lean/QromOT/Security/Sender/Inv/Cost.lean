module

public import QromOT.Security.Sender.Inv.Reach
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Potential

/-!
# The packet-hash calls of `SFix kn cfg`

The program that `(SFix kn cfg).host W` links from the environment's program `Y` calls the packet
hash (`HashSpec P`) only at a forwarded `query` (the environment's `bindQuery`), at the extraction
of flight 3, and at the receiver's verification read at the decision. With the potential
`sPot c = 1` before the decision and `0` after (G3), on port costs `hc` with `hc extract = 0` and
`hc read ≤ 1`, the linked program costs at most `Q + 1` when `Y` costs at most `Q` with
`hc query` per `bindQuery`.

## Main results

* `coreHandle_pot`: G3's per-activation hypothesis for `coreHandle`.
* `SFix_link_cost`: the general bound `Q + 1`.
* `SFix_link_cost_bind`: at most `Qb + 1` calls of `query` and `read` together (port costs with
  `hc query ≤ 1`, e.g. `hashCost`), given `bindCost ≤ Qb` on the environment.
* `SFix_link_cost_read`: at most one `read` (port costs with `hc query = 0`, e.g. `hashReadCost`),
  for every environment program.
-/

@[expose] public section

namespace QromOT.BatchOTq.Sender.Inv

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Sender QromOT.BatchOT.CorruptSender
  QromOT.BatchOT.CorruptSender.Proofs Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params}

/-- The potential of the cost: `1` before the decision (the read is still to come), `0` after. -/
def sPot (c : Core P) : ℕ :=
  if isPre c.phase = true then 1 else 0

theorem sPot_le_one (c : Core P) : sPot c ≤ 1 := by
  unfold sPot
  split <;> omega

theorem Quiet.sPot_le {c c' : Core P} (h : Quiet c c') : sPot c' ≤ sPot c := by
  rcases h with h | ⟨hph, rfl⟩ | ⟨c₀, lab, o, h₀, hph, rfl⟩
  · unfold sPot
    rw [h.phase]
  · simp [sPot, hph, front1, isPre]
  · simp [sPot, isPre]

theorem Step.sPot_le {c c' : Core P} (h : Step c c') : sPot c' ≤ sPot c := by
  rcases h with h | ⟨c₀, h, e, v, h₀, hph, rfl⟩ | ⟨c₀, h, f4, y, b, ab, ph, o, fi, h₀, hph, rfl, hp⟩
  · exact h.sPot_le
  · simp [sPot, hph, front3Post, isPre]
  · simp [sPot, hp]

section Machine

variable [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P) (kn : Knobs)

/-- **G3's hypothesis for the core handler**: an activation answering `q` costs at most
`hc query * bindCost q + sPot c - sPot c'` on the packet hash, if `hc extract = 0` and
`hc read ≤ 1`. -/
theorem coreHandle_pot (hc : HashQ P → ℕ) (hext : ∀ t, hc (.extract t) = 0)
    (hread : ∀ p, hc (.read p) ≤ 1) (q : RIdx P) (c : Core P) :
    OracleComp.IsCostBoundedWithPotential (portCost (LE := HashLend P) (WZ := Empty ⊕ RLend P q) hc)
      (fun x : RSpec P q × Core P => sPot x.2) ((coreHandle scfg kn q).run c)
      (hc .query * bindCost P q + sPot c) := by
  have hcost := coreHandle_cost scfg kn hc q c
  rcases coreHandle_cases scfg kn q c with ⟨hq, hcall⟩ | ⟨w, c₀, h, h₀, hph, hcall, he⟩ |
    ⟨w, c₀, h, f4, σ, h₀, hph, hσ, hcall, he⟩
  · rw [hcall] at hcost
    refine (OracleComp.IsCostBoundedWithPotential.of_isCostBounded_support hcost fun x hx =>
      (hq x hx).sPot_le).mono ?_
    simp only [callCost]
    omega
  · rw [hcall] at hcost
    refine (OracleComp.IsCostBoundedWithPotential.of_isCostBounded_support hcost fun x hx =>
      (coreHandle_step scfg kn q c x hx).sPot_le).mono ?_
    simp only [callCost, hext]
    omega
  · rw [hcall] at hcost
    have h0 : ∀ x ∈ OracleComp.support ((coreHandle scfg kn q).run c), sPot x.2 ≤ 0 := by
      intro x hx
      rw [he] at hx
      obtain ⟨y, b, ab, ph, o, fi, hx', hp⟩ := decision_shape_support scfg kn c₀ h f4 σ w x hx
      rw [hx']
      simp [sPot, hp]
    have h1 : sPot c = 1 := by simp [sPot, hph, isPre]
    refine (OracleComp.IsCostBoundedWithPotential.of_isCostBounded_support hcost h0).mono ?_
    simp only [callCost, h1]
    have := hread f4.1
    omega

variable [Nonempty P.Seed] (keyS : ProbComp P.KeyCoins) (cfg : HybCfg) {α : Type}

/-- **The packet-hash cost of the linked program** (G3 for `SFix kn cfg`): if the environment's
program `Y` costs at most `Q` with `hc query` per `bindQuery`, and `hc extract = 0`,
`hc read ≤ 1`, the program linked against `(SFix kn cfg).host W` costs at most `Q + 1` on the
packet hash. -/
theorem SFix_link_cost (hc : HashQ P → ℕ) (hext : ∀ t, hc (.extract t) = 0)
    (hread : ∀ p, hc (.read p) ≤ 1) (W : Type) {Y : ProbOracleComp (QPorts W (RLend P) (RSpec P)) α}
    {Q : ℕ}
    (hY : OracleComp.IsCostBounded
      (portCost (LE := RLend P) (WZ := W) fun q => hc .query * bindCost P q) Y Q) :
    OracleComp.IsCostBounded (portCost (LE := HashLend P) (WZ := W ⊕ Empty) hc)
      (((SFix P keyS scfg kn cfg).host W).link Y) (Q + 1) :=
  QMachine.isCostBounded_host_link_of_potential (SFix P keyS scfg kn cfg) W sPot 1
    (fun s _ => sPot_le_one s)
    (fun q s => coreHandle_pot scfg kn hc hext hread q s) hY

/-- **At most `Qb + 1` calls of `query` and `read` together**: for port costs with
`hc query ≤ 1`, `hc read ≤ 1`, `hc extract = 0` (e.g. `hashCost`), given `bindCost ≤ Qb` on the
environment's program. -/
theorem SFix_link_cost_bind (hc : HashQ P → ℕ) (hq1 : hc .query ≤ 1)
    (hext : ∀ t, hc (.extract t) = 0) (hread : ∀ p, hc (.read p) ≤ 1) (W : Type)
    {Y : ProbOracleComp (QPorts W (RLend P) (RSpec P)) α} {Qb : ℕ}
    (hY : OracleComp.IsCostBounded (portCost (LE := RLend P) (WZ := W) (bindCost P)) Y Qb) :
    OracleComp.IsCostBounded (portCost (LE := HashLend P) (WZ := W ⊕ Empty) hc)
      (((SFix P keyS scfg kn cfg).host W).link Y) (Qb + 1) := by
  refine SFix_link_cost scfg kn keyS cfg hc hext hread W (hY.of_le fun q => ?_)
  rcases q with k | op | ⟨q, e⟩
  · exact le_rfl
  · exact le_rfl
  · show hc .query * bindCost P q ≤ bindCost P q
    calc hc .query * bindCost P q ≤ 1 * bindCost P q := Nat.mul_le_mul_right _ hq1
      _ = bindCost P q := Nat.one_mul _

/-- **At most one `read`**: for port costs with `hc query = 0`, `hc read ≤ 1`,
`hc extract = 0` (e.g. `hashReadCost`), for every environment program. -/
theorem SFix_link_cost_read (hc : HashQ P → ℕ) (hq0 : hc .query = 0)
    (hext : ∀ t, hc (.extract t) = 0) (hread : ∀ p, hc (.read p) ≤ 1) (W : Type)
    (Y : ProbOracleComp (QPorts W (RLend P) (RSpec P)) α) :
    OracleComp.IsCostBounded (portCost (LE := HashLend P) (WZ := W ⊕ Empty) hc)
      (((SFix P keyS scfg kn cfg).host W).link Y) 1 := by
  have := SFix_link_cost scfg kn keyS cfg hc hext hread W (Y := Y) (Q := 0)
    (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun q => by
      rcases q with k | op | ⟨q, e⟩
      · rfl
      · rfl
      · show hc .query * bindCost P q = 0
        rw [hq0, Nat.zero_mul]) Y)
  simpa using this

end Machine

end QromOT.BatchOTq.Sender.Inv
