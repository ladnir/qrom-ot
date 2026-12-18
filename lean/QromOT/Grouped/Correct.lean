module

public import QromOT.Grouped.Protocol

/-! # Correctness of the four messages, conditional on the selected decryptions -/

@[expose] public section

namespace QromOT.BatchOT.Grouped.Shape

variable {P : Params} {S : Shape P} (T : S.Table) (r : S.Receiver) (s : S.Sender)

theorem selected_key (hp : ∀ u : P.Pad, u + u = 0) (i : S.G) :
    keys T (first T r) i (r.choice i) = pub T r i :=
  S.layout.open_hide (fun a z => T ⟨.outer,i,a,z⟩)
    (fun a t l => T ⟨.inner,i,a,t,l⟩) hp _ _ _ _

def raw (p : P.Row) : ZMod 2 :=
  S.bits (r.choice (S.coord.symm p).1) (S.coord.symm p).2

/-- One required decryption per group. The other tails may use arbitrary
public keys. No correctness assumption is made on them. -/
def Decodes (δ : P.L) : Prop :=
  ∀ i, plain T (body T s (first T r) δ) i (r.choice i) (P.secret (r.key i)) =
    (encode T s δ i (r.choice i)).1

theorem decode_selected (δ : P.L) (hd : Decodes T r s δ) (i : S.G) :
    decoded T (body T s (first T r) δ) i (r.choice i) (P.secret (r.key i)) =
      fun j => s.base (S.coord (i,j)) + S.bits (r.choice i) j • δ := by
  unfold decoded
  rw [hd]
  exact S.codec.correct _ _ _

theorem labels_eff (ρ : P.Seed) (δ : P.L) (hd : Decodes T r s δ) :
    labels T r ρ (body T s (first T r) δ) =
      eff s.base (fun _ => δ + gamma T ρ) (raw r) := by
  funext p
  simp only [labels, decode_selected T r s δ hd, raw, eff, Prod.mk.eta,
    Equiv.apply_symm_apply, smul_add, add_assoc]

/-- In the split experiment the pre-tweak difference is exactly the
public tweak. No knowledge of the selected branch is needed. -/
theorem cancel_tweak (ρ : P.Seed) (hd : Decodes T r s (gamma T ρ)) :
    labels T r ρ (body T s (first T r) (gamma T ρ)) = s.base := by
  rw [labels_eff T r s ρ _ hd]
  ext i
  simp [eff, add_self_eq_zero_of_zmod2]

theorem extract_choice (ρ : P.Seed) (hd : Decodes T r s (gamma T ρ)) (σ : P.Choice) :
    let x := labels T r ρ (body T s (first T r) (gamma T ρ))
    let u := correct r σ x
    (fun j => u.2 j + P.π (mix (P.outRow u.1 j) s.base)) = σ := by
  rw [cancel_tweak T r s ρ hd]
  ext i
  simp [correct, add_assoc, zmod2_add_self]

def challenge (T : S.Table) (r : S.Receiver) (s : S.Sender) : P.Seed :=
  hash T (first T r) (body T s (first T r) s.difference.val)

theorem odd (ρ : P.Seed) : P.π (s.difference.val + gamma T ρ) = 1 := by
  rw [map_add, s.difference.property, gamma, P.tweak_even, add_zero]

theorem verified (hd : Decodes T r s s.difference.val)
    (hv : valid (body T s (first T r) s.difference.val)) :
    verify T r (T ⟨.first,first T r⟩) (respond T s (first T r)).1 =
      some (eff s.base (fun _ => s.difference.val + gamma T (challenge T r s)) (raw r)) := by
  let ρ := challenge T r s
  let L := body T s (first T r) s.difference.val
  let δ := s.difference.val + gamma T ρ
  have ht : Accept P.π (checks T ρ) (tag T s.salt ρ) (tags T s ρ δ)
      (labels T r ρ L) := by
    intro j
    unfold tags
    rw [honest_check P.π (odd T s ρ) _ s.base (raw r)
      (congrArg (mix (checks T ρ j)) (labels_eff T r s ρ _ hd))]
  unfold verify
  dsimp only
  split
  · exact congrArg some (labels_eff T r s ρ _ hd)
  · next hn => exact absurd ⟨hv,ht⟩ hn

theorem run_correct (hd : Decodes T r s s.difference.val)
    (hv : valid (body T s (first T r) s.difference.val))
    (σ : P.Choice) (M : P.Pairs) :
    run T r s σ M = some (fun j => M j (σ j)) := by
  unfold run
  dsimp only
  rw [verified T r s hd hv, Option.map_some]
  congr 1
  funext j
  let ρ := challenge T r s
  let x := eff s.base (fun _ => s.difference.val + gamma T ρ) (raw r)
  exact honest_recover P.π add_self_eq_zero_of_zmod2 (output T s.finalSalt j) (M j)
    (odd T s ρ) (P.outRow r.matrix j) s.base (raw r) rfl
    (σ := σ j) (u := (correct r σ x).2 j) rfl

end QromOT.BatchOT.Grouped.Shape
