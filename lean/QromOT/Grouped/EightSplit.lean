module

public import QromOT.Grouped.EightBudget

/-! # Extracting with the sampled base

The split response uses the anticipated public tweak as the mask
difference. Its base depends on the packet received. A single authenticated
digest write makes the receiver derive the anticipated challenge. -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight
open Cslib Protocol QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 900000

namespace Suite
variable {S : Suite}

namespace Split

variable (T : S.Book) (s : S.TapeS) (k : S.KeysMsg) (h : Digest) (noise : S.J → Bit)

def install (L : Body S.G) (d : Digest) : S.Book := Function.update T ⟨.bind,L⟩ d

theorem other (L : Body S.G) (d : Digest) {p : Purpose} (hp : p ≠ .bind)
    (x : S.Input p) : install T L d ⟨p,x⟩ = T ⟨p,x⟩ :=
  Function.update_of_ne (fun e => hp (congrArg Sigma.fst e)) _ _

def preview := (table T).challenge ((table T).first k) h

theorem challenge (L : Body S.G) : rho (table (install T L h)) k L = preview T k h := by
  change install T L h ⟨.challenge,install T L h ⟨.first,k⟩,install T L h ⟨.bind,L⟩⟩ = _
  rw [other T L h (p := .challenge) (by decide),other T L h (p := .first) (by decide)]
  have e : install T L h ⟨.bind,L⟩ = h := Function.update_self _ _ _
  rw [e]
  rfl

def responseAt : S.ReplyMsg × Rows S.G :=
  let ρ := preview T k h
  let b := base (table T) S.parity s k
  let L := body (table T) S.parity s k ((table T).tweak ρ)
  ((L,fun j v =>
    let z := mix ((table T).checks ρ j) b
    if v = S.π z then (table T).tag s.η ρ j (S.π z) z else noise j),b)

def response : S.Code (S.ReplyMsg × Rows S.G) := do
  let d ← fetch S .first k
  let ρ ← fetch S .challenge (d,h)
  let γ ← fetch S .tweak ρ
  let (L,b) ← prepare {s with difference := γ.val} k
  let c ← fetch S .check ρ
  let z := fun j => mix (S.columns c j) b
  let tags ← gather fun j => fetch S .tag (s.η,ρ,j,S.π (z j),z j)
  return ((L,fun j v => if v = S.π (z j) then tags j else noise j),b)

theorem response_runs :
    Runs T (response s k h noise) (responseAt T s k h noise)
      (1 + (1 + (1 + (S.prepCost + (1 + Fintype.card S.J * 1))))) := by
  unfold response
  refine (fetched T .first k).bind ?_
  refine (fetched T .challenge _).bind ?_
  refine (fetched T .tweak _).bind ?_
  refine (prepare_runs T _ k).bind ?_
  refine (fetched T .check _).bind ?_
  let ρ := preview T k h
  let z := fun j => mix ((table T).checks ρ j) (base (table T) S.parity s k)
  let f := fun j => (table T).tag s.η ρ j (S.π (z j)) (z j)
  refine (gathered T _ f (fun j => fetched T .tag _)).bind (n := 0) ?_
  exact done T _

theorem verified (r : S.TapeR) (hd : Decodes (table T) S.decode S.parity r s k) :
    let R := responseAt T s k h noise
    verify (table (install T R.1.1 h)) S.decode r S.π k R.1 = some R.2 := by
  let b := base (table T) S.parity s k
  let ρ := preview T k h
  let L := body (table T) S.parity s k ((table T).tweak ρ)
  let U := install T L h
  have he : labels (table U) S.decode r L ρ = b := by
    have h₁ : labels (table U) S.decode r L ρ = labels (table T) S.decode r L ρ := by
      funext p
      simp only [labels,readSeed,table,U,other T L h (p := .pad) (by decide),
        other T L h (p := .shift) (by decide),other T L h (p := .tweak) (by decide),
        other T L h (p := .offset) (by decide)]
    rw [h₁,labels_eq (table T) S.decode S.parity r s hd]
    funext p
    simp [b,eff,add_self_eq_zero_of_zmod2]
  dsimp only [verify,responseAt]
  rw [challenge,he,ite_eq_left]
  intro j
  have hc : (table U).checks ρ = (table T).checks ρ :=
    congrArg S.columns (other T L h (p := .check) (by decide) _)
  change _ = (table U).tag s.η ρ j (S.π (mix ((table U).checks ρ j) b))
    (mix ((table U).checks ρ j) b)
  erw [hc]
  simp only [b,ρ,↓reduceIte,table,U,other T L h (p := .tag) (by decide),
    other T L h (p := .check) (by decide)]

def recover (b : Rows S.G) (u : Correction S.n) : Bits S.n :=
  fun j => u.2 j + S.π (mix (S.B u.1 j) b)

theorem extracts (r : S.TapeR) (σ : Bits S.n) (hd : Decodes (table T) S.decode S.parity r s k) :
    let R := responseAt T s k h noise
    (verify (table (install T R.1.1 h)) S.decode r S.π k R.1).map
      (fun x => recover (S := S) R.2 (correct r S.π S.B σ x)) = some σ := by
  dsimp only
  rw [verified T s k h noise r hd,Option.map_some]
  congr 1
  funext j
  simp [recover,correct,add_assoc,add_self_eq_zero_of_zmod2]

end Split

end Suite
end QromOT.BatchOT.Grouped.Eight
