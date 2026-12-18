module

public import QromOT.Grouped.PadPacket
public import QromOT.Grouped.Program
public import QromOT.Security.Receiver.Rows.Shift

/-! # Exact base and private pad translations

The change of variables fixes the retained plaintext and every public
ciphertext, even though the discarded branches may encode unrelated bits.
It preserves every final reply as a function of the correction.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape

open QromOT.BatchOTq.Receiver.Rows PadSwap
open scoped BigOperators
variable {P : Params} {S : Shape P} (b : S.G → S.A)

def only (i : S.G) (a : S.A) := decide (a = b i)
def bit (p : P.Row) := S.bits (b (S.coord.symm p).1) (S.coord.symm p).2

def translateBase (δ : P.L) : Equiv.Perm (P.Row → P.L) :=
  Equiv.addRight (fun p => bit b p • δ)

theorem retained_label (r : P.Row → P.L) (Δ γ : P.L) (i : S.G) :
    branchLabel (S := S) (translateBase b (Δ + γ) r) γ (i,b i) =
      branchLabel (S := S) r Δ (i,b i) := by
  funext j
  simp [branchLabel, translateBase, bit, smul_add, add_assoc, add_self_eq_zero_of_zmod2]

theorem slot_eq {δ : P.L} (hd : P.π δ = 1) (r : P.Row → P.L) (a : P.Row → ZMod 2)
    (u : ZMod 2) :
    lam P.π δ u (mix a (translateBase b δ r)) = lam P.π δ u (mix a r) := by
  change lam P.π δ u (mix a (eff r (fun _ => δ) (bit b))) = _
  rw [mix_eff_const, lam_add_smul hd]

def rebase (s : S.Sender) (δ : P.L) : S.Sender :=
  {s with base := translateBase b δ s.base}

theorem tags_eq (T : S.Table) (s : S.Sender) (ρ : P.Seed) {δ : P.L} (hd : P.π δ = 1) :
    tags T (rebase b s δ) ρ δ = tags T s ρ δ := by
  funext j v
  simp only [tags, rebase, slot_eq b hd]

theorem send_eq (T : S.Table) (s : S.Sender) (M : P.Pairs) {δ : P.L} (hd : P.π δ = 1) :
    send T (rebase b s δ) M δ = send T s M δ := by
  funext u
  simp only [send, rebase, slot_eq b hd]

def translatePads (r : P.Row → P.L) (Δ γ : P.L) : Equiv.Perm S.Draw :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight
    (fun j => branchLabel (S := S) r Δ j - branchLabel (S := S) (translateBase b (Δ + γ) r) γ j)))

variable [Disclosure S.codec] (H : RowHiding P)

def masked (r : P.Row → P.L) (Δ : P.L) (x : S.Draw) :=
  exposed (S := S) r Δ (fakeView (Function.uncurry (only b)) x)

theorem masked_packet (both : Passive.BothTails P H) (T : S.Table) (s : S.Sender)
    (k : S.First) (v : Tails H S) (Δ γ : P.L) (x : S.Draw) :
    packet H T s k (only b) v (masked b s.base Δ x) =
    packet H T (rebase b s (Δ + γ)) k (only b) v
      (masked b (translateBase b (Δ + γ) s.base) γ (translatePads b s.base Δ γ x)) := by
  change _ = packet H T s k (only b) v _
  apply packet_eq H both
  · intro i a ha
    simp only [only, decide_eq_true_eq] at ha
    subst a
    simp only [masked, exposed, fakeView, translatePads, Equiv.prodCongr_apply,
      Function.uncurry, only, decide_true, ↓reduceIte, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, retained_label]
  · intro i a
    by_cases ha : a = b i
    · subst a
      simp only [masked, exposed, fakeView, translatePads, Equiv.prodCongr_apply,
        Function.uncurry, only, decide_true, ↓reduceIte, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, retained_label]
    · simp [masked, exposed, fakeView, only, ha, translatePads, Disclosure.shift]

/-- Equality of the whole middle transcript, with all possible responses
to a later correction. A test also sees the unchanged public pad table. -/
theorem middle (both : Passive.BothTails P H) (T : S.Table) (s : S.Sender)
    (k : S.First) (v : Tails H S) (ρ : P.Seed)
    (f : (S.G × S.A → P.L → S.I → P.L) → S.Response → (P.Pairs → Correction P → Payload P) → ℝ) :
    let Δ := s.difference.val
    let γ := gamma T ρ
    let δ := Δ + γ
    let world (D : P.L) (r : P.Row → P.L) (x : S.Draw) :=
      let t := { s with base := r }
      f x.2.1 (packet H T t k (only b) v (masked b r D x), tags T t ρ δ)
        (fun M => send T t M δ)
    (𝔼 r, 𝔼 x, world Δ r x) = (𝔼 r, 𝔼 x, world γ r x) := by
  intro Δ γ δ world
  have hd : P.π δ = 1 := odd T s ρ
  refine Fintype.expect_equiv (translateBase b δ) _ _ fun r => ?_
  refine Fintype.expect_equiv (translatePads b r Δ γ) _ _ fun x => ?_
  let t := {s with base := r}
  change f x.2.1 (packet H T t k (only b) v (masked b t.base Δ x), tags T t ρ δ)
      (fun M => send T t M δ) =
    f x.2.1 (packet H T (rebase b t δ) k (only b) v
      (masked b (translateBase b δ t.base) γ (translatePads b t.base Δ γ x)),
        tags T (rebase b t δ) ρ δ) (fun M => send T (rebase b t δ) M δ)
  rw [tags_eq b T t ρ hd, funext (fun M => send_eq b T t M hd), masked_packet b H both T t k v Δ γ x]

end QromOT.BatchOT.Grouped.Shape
