module

public import QromOT.Grouped.Correct

/-! # Programming the digest of the split response -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape

variable {P : Params} {S : Shape P} (T : S.Table)

def install (L : S.Body) (h : BitVec P.wb) : S.Table :=
  Function.update T ⟨.bind,L⟩ h

theorem install_other (L : S.Body) (h : BitVec P.wb) {d : Purpose} (hd : d ≠ .bind)
    (v : S.Input d) :
    install T L h ⟨d,v⟩ = T ⟨d,v⟩ :=
  Function.update_of_ne (fun e => hd (congrArg Sigma.fst e)) _ _

/-- The challenge can be computed before the simulator samples the body. -/
def preview (k : S.First) (h : BitVec P.wb) : P.Seed :=
  T ⟨.challenge,T ⟨.first,k⟩,h⟩

theorem programmed_challenge (L : S.Body) (h : BitVec P.wb) (k : S.First) :
    hash (install T L h) k L = preview T k h := by
  unfold hash preview
  rw [install_other T L h (d := .challenge) (by decide),
    install_other T L h (d := .first) (by decide)]
  have e : install T L h ⟨.bind,L⟩ = h := Function.update_self _ _ _
  rw [e]

def splitBody (s : S.Sender) (k : S.First) (h : BitVec P.wb) : S.Body :=
  body T s k (gamma T (preview T k h))

/-- One slot per check is evaluated on the base labels. The other slot
contains an independent bit supplied as simulator randomness. -/
def splitResponse (s : S.Sender) (k : S.First) (h : BitVec P.wb)
    (noise : P.Check → ZMod 2) : S.Response :=
  let ρ := preview T k h
  (splitBody T s k h, fun j v =>
    let x := mix (checks T ρ j) s.base
    if v = P.π x then tag T s.salt ρ j v x else noise j)

def recover (s : S.Sender) (u : Correction P) : P.Choice :=
  fun j => u.2 j + P.π (mix (P.outRow u.1 j) s.base)

/-- A receiver with a correct selected decryption sees the intended label
vector after programming. Changing the digest never changes a seed pad. -/
theorem programmed_labels (r : S.Receiver) (s : S.Sender) (h : BitVec P.wb)
    (hd : Decodes T r s (gamma T (preview T (first T r) h))) :
    let k := first T r
    let L := splitBody T s k h
    let T' := install T L h
    labels T' r (hash T' k L) L = s.base := by
  dsimp only
  rw [programmed_challenge]
  refine Eq.trans ?_ (cancel_tweak T r s (preview T (first T r) h) hd)
  funext p
  unfold labels decoded plain pad gamma
  simp only [install_other T _ h (d := .shared) (by decide),
    install_other T _ h (d := .pad) (by decide),
    install_other T _ h (d := .tweak) (by decide)]
  rfl

theorem programmed_verify (r : S.Receiver) (s : S.Sender) (h : BitVec P.wb)
    (noise : P.Check → ZMod 2)
    (hd : Decodes T r s (gamma T (preview T (first T r) h)))
    (hv : valid (splitBody T s (first T r) h)) :
    let k := first T r
    let L := splitBody T s k h
    let T' := install T L h
    verify T' r (T' ⟨.first,k⟩) (splitResponse T s k h noise) = some s.base := by
  dsimp only
  let k := first T r
  let L := splitBody T s k h
  let T' := install T L h
  let ρ := hash T' k L
  have hx := programmed_labels T r s h hd
  have ha : Accept P.π (checks T' ρ) (tag T' L.1 ρ)
      (splitResponse T s k h noise).2 (labels T' r ρ L) := by
    intro j
    have he : labels T' r ρ L = s.base := hx
    rw [he]
    unfold ρ T'
    rw [programmed_challenge]
    unfold checks tag
    rw [install_other T L h (d := .check) (by decide),
      install_other T L h (d := .tag) (by decide)]
    simp [splitResponse, checks, tag, L, splitBody, body]
  unfold verify
  dsimp only
  split
  · exact congrArg some hx
  · next hn => exact absurd ⟨hv,ha⟩ hn

/-- This extraction equation holds for every correction, including one
fabricated by a malicious receiver. -/
theorem recover_iff (s : S.Sender) (u : Correction P) (σ : P.Choice) :
    recover s u = σ ↔ u.2 = fun j => σ j + P.π (mix (P.outRow u.1 j) s.base) := by
  constructor
  · rintro rfl
    ext j
    simp [recover, add_assoc, zmod2_add_self]
  · intro hu
    ext j
    simp [recover, hu, add_assoc, zmod2_add_self]

end QromOT.BatchOT.Grouped.Shape
