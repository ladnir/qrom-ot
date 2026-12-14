import EchoOT.BatchOT.Global.ReceiverDummy
import CslibFrontier.Crypto.Protocols.UC.Quantum.Potential

/-! # Public query accounting when the environment runs the adversary

The shared port exposes a single coherent random-oracle evaluation. The
environment can query it directly or invoke the real adversary, which can make
additional queries on any activation. Charges are in oracle calls; local
device operations and runtime are measured separately.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.ReceiverDummyCost
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open OracleComp (IsCostBounded IsCostBoundedPot)

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR G V O α : Type}
  {LG : G → Type} {GSpec : G → Type} {LP : Fin n × In → Type}
  {LN : NetQ → Type} {LAdv : AdvQ → Type}

/-- A coherent call to the shared setup costs one irrespective of its lent wires. -/
def shared {N G : Type} : N ⊕ G → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Prepay the queries made by each adversary activation in a caller's schedule. -/
def activated {I Adv G : Type} (k : Adv → ℕ) : (I ⊕ Adv) ⊕ G → ℕ
  | .inl (.inr a) => k a
  | _ => 0

theorem add_budget {ι : Type} {spec : ι → Type} {c₁ c₂ : ι → ℕ}
    {p : OracleComp spec α} {Q₁ Q₂ : ℕ}
    (h₁ : IsCostBounded c₁ p Q₁) (h₂ : IsCostBounded c₂ p Q₂) :
    IsCostBounded (fun q => c₁ q + c₂ q) p (Q₁ + Q₂) := by
  induction p generalizing Q₁ Q₂ with
  | pure a => exact .pure _ _
  | liftBind q cont ih =>
    obtain ⟨h₁,ha⟩ := IsCostBounded.liftBind_iff.mp h₁
    obtain ⟨h₂,hb⟩ := IsCostBounded.liftBind_iff.mp h₂
    apply IsCostBounded.liftBind_iff.mpr
    exact ⟨by omega, fun a => (ih a (ha a) (hb a)).mono (by omega)⟩

private theorem lift_potential {φ : α → ℕ}
    {p : ProbOracleComp (QPorts V (Sum.elim LN LG) (netSpec NetQ NetR ⊕ₒ GSpec)) α} {b : ℕ}
    (h : IsCostBoundedPot (portCost shared) φ p b) :
    IsCostBoundedPot (portCost shared) φ
      (ProbOracleComp.simulate (liftNetImportsWithG (n := n) (In := In) (Out := Out) (LP := LP)) p) b := by
  induction h with
  | pure a b h => exact .pure a b h
  | liftBind q cont b _ ih =>
    rw [ProbOracleComp.simulate_bind]
    rcases q with k | op | ⟨net | g,e⟩
    · have hq : ProbOracleComp.simulate (liftNetImportsWithG (n := n) (In := In) (Out := Out) (LP := LP))
          (OracleComp.query (spec := probOracleSpec (QPorts V (Sum.elim LN LG) (netSpec NetQ NetR ⊕ₒ GSpec))) (.inl k)) =
          OracleComp.query (spec := probOracleSpec (QPorts V (Sum.elim (Sum.elim LP LN) LG)
            (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec))) (.inl k) := OracleComp.substitute_query _ _
      rw [hq]; exact .liftBind _ _ b ih
    · erw [ProbOracleComp.simulate_query,liftNetImportsWithG_inl]; exact .liftBind _ _ b ih
    · erw [ProbOracleComp.simulate_query,liftNetImportsWithG_net]; exact .liftBind _ _ b ih
    · erw [ProbOracleComp.simulate_query,liftNetImportsWithG_setup]; exact .liftBind _ _ b ih

variable (A : QMachine O (Sum.elim LN LG) (netSpec NetQ NetR ⊕ₒ GSpec) LAdv (netSpec AdvQ AdvR))

/-- A caller with direct budget `QZ`, activation allowance `QA`, and a
one-time adversary reserve `F` makes at most `QZ + QA + F` public queries.
The reserve can pay for a stateful adversary across arbitrarily many activations. -/
theorem linked (W : Type) (k : AdvQ → ℕ) (φ : A.State → ℕ) (F : ℕ) (hφ : ∀ s, φ s ≤ F)
    (hA : ∀ a s, IsCostBoundedPot (portCost shared) (fun p => φ p.2) ((A.handle a).run s)
      (k a + φ s))
    (Z : ProbOracleComp (QPorts W (Sum.elim (Sum.elim LP LAdv) LG)
      (execSpec n In Out AdvQ AdvR ⊕ₒ GSpec)) α) {QZ QA : ℕ}
    (hZ : IsCostBounded (portCost shared) Z QZ)
    (hZA : IsCostBounded (portCost (activated k)) Z QA) :
    IsCostBounded (portCost shared)
      (((A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).host W).link Z) (QZ + QA + F) := by
  let charge := fun i : ((Fin n × In) ⊕ AdvQ) ⊕ G => shared i + activated k i
  have hsum : IsCostBounded (portCost charge) Z (QZ + QA) :=
    (add_budget hZ hZA).of_le fun q => by rcases q with _ | _ | ⟨g,e⟩ <;> exact le_rfl
  apply QMachine.isCostBounded_host_link_of_pot (A.gLiftAdversary (LP := LP) (In := In) (Out := Out)) W φ F hφ _ hsum
  intro q s
  rcases q with (p | a) | g
  · rw [QMachine.gLiftAdversary_handle_party]
    rw [show charge (.inl (.inl p)) = 0 from rfl,Nat.zero_add]
    apply IsCostBoundedPot.map
    exact .liftBind _ _ (φ s) (fun _ => .pure _ _ le_rfl)
  · rw [QMachine.gLiftAdversary_handle_adv]
    rw [show charge (.inl (.inr a)) = k a by simp [charge,shared,activated]]
    exact lift_potential (LP := LP) (Out := Out) (hA a s)
  · rw [QMachine.gLiftAdversary_handle_setup]
    rw [show charge (.inr g) = 1 from rfl,Nat.add_comm]
    apply IsCostBoundedPot.map
    exact .liftBind _ _ (φ s) (fun _ => .pure _ _ le_rfl)

section Receiver
open EchoOT.BatchOTq Programmable ReceiverDummy

variable {P : Params} {Sid W : Type} [Session Sid] {L : ℕ → AdvQ → Type}

/-- The public projection forwards each shared-oracle call once. Routed party
rejections, device instructions, and sampling have zero oracle cost. -/
theorem narrow_budget (Y : ProbOracleComp (Expanded P Sid W) α) {Q : ℕ}
    (h : IsCostBounded (portCost shared) Y Q) :
    IsCostBounded (portCost ReceiverPublicCaller.price) (ProbOracleComp.simulate narrow Y) Q := by
  let src : QOp W ⊕ (Σ i, WireL P Sid i ↪ W) → ℕ := fun q => match q with
    | .inl _ => 0
    | .inr ⟨i,_⟩ => shared i
  let dst : QOp W ⊕ (Σ i, ReceiverPublicCaller.Lends P Sid i ↪ W) → ℕ := fun q => match q with
    | .inl _ => 0
    | .inr ⟨i,_⟩ => ReceiverPublicCaller.price i
  have hs : portCost (WZ := W) (LE := WireL P Sid) shared = Sum.elim (fun _ => 0) src := by
    funext q; rcases q with k | op | ⟨i,e⟩ <;> rfl
  have ht : portCost (WZ := W) (LE := ReceiverPublicCaller.Lends P Sid) ReceiverPublicCaller.price =
      Sum.elim (fun _ => 0) dst := by
    funext q; rcases q with k | op | ⟨i,e⟩ <;> rfl
  rw [hs] at h
  rw [ht]
  apply ProbOracleComp.isCostBounded_simulate (cost := src) _ h
  rintro (op | ⟨(p | (i | j)) | ⟨⟩,e⟩)
  · exact IsCostBounded.query _
  · exact IsCostBounded.query _
  · exact .pure _ _
  · exact (OracleComp.isCostBounded_map_iff _ _ _).2 (.query _)
  · exact IsCostBounded.query _

/-- A sufficient combined budget for the actual joint environment. Both the
per-command allowances and the reserve are optional and may be set to zero. -/
theorem joint_budget (A : Adv P Sid AdvQ AdvR L) (Z : Env P Sid AdvQ AdvR L)
    (κ : ℕ) (z : List Bool) (k : AdvQ → ℕ) (φ : (A κ {1}).State → ℕ) (F : ℕ)
    (hφ : ∀ s, φ s ≤ F)
    (hA : ∀ a s, IsCostBoundedPot (portCost shared) (fun p => φ p.2) (((A κ {1}).handle a).run s)
      (k a + φ s))
    {QZ QA : ℕ} (hZ : IsCostBounded (portCost shared) (Z κ z) QZ)
    (hZA : IsCostBounded (portCost (activated k)) (Z κ z) QA) :
    IsCostBounded (portCost ReceiverPublicCaller.price) ((joint A Z) κ z) (QZ + QA + F) :=
  narrow_budget _ (linked (A κ {1}) _ k φ F hφ hA (Z κ z) hZ hZA)

/-- With a per-command public-query bound, no one-time reserve is needed. -/
theorem joint_add (A : Adv P Sid AdvQ AdvR L) (Z : Env P Sid AdvQ AdvR L)
    (κ : ℕ) (z : List Bool) (k : AdvQ → ℕ)
    (hA : ∀ a s, IsCostBounded (portCost shared) (((A κ {1}).handle a).run s) (k a))
    {QZ QA : ℕ} (hZ : IsCostBounded (portCost shared) (Z κ z) QZ)
    (hZA : IsCostBounded (portCost (activated k)) (Z κ z) QA) :
    IsCostBounded (portCost ReceiverPublicCaller.price) ((joint A Z) κ z) (QZ + QA) := by
  apply joint_budget A Z κ z k (fun _ => 0) 0 (fun _ => le_rfl) _ hZ hZA
  intro a s
  simpa only [Nat.zero_add,Nat.add_zero] using
    (IsCostBoundedPot.of_isCostBounded (Φ := fun _ => 0) (m := 0) (hA a s) (fun _ => le_rfl))

end Receiver
end EchoOT.BatchOT.Global.ReceiverDummyCost
