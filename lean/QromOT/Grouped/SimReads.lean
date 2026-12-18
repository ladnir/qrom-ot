module

public import QromOT.Grouped.Chosen
public import QromOT.Grouped.Offers
public import QromOT.Grouped.BankWrite

/-! # Public hash calls made by the two simulators -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Reads

variable {P : Params} {S : Shape P} (T : S.Table)
variable (s : S.Sender) (k : S.First) (h : BitVec P.wb) (noise : P.Check → ZMod 2)
  (u : Correction P) (mask : Hidden.Masks P)

def selectedPayload (v : P.Output) : S.Code (Payload P) := do
  let hashes ← gather (Equiv.refl (Fin P.n)) fun j =>
    let y := Hidden.z s u j
    fetch S .output (s.finalSalt,j,P.π y,y)
  return (s.finalSalt,fun j b => if b = recover s u j then v j + hashes j else mask j)

theorem selectedPayload_returns (v : P.Output) : Returns T
    (selectedPayload s u mask v) (Hidden.hiddenPayload T s u mask v) := by
  unfold selectedPayload
  refine (gather_returns T _ (fun j => output T s.finalSalt j (P.π (Hidden.z s u j))
    (Hidden.z s u j)) (fun _ => fetched T .output _)).bind ?_
  exact done T _

variable (K : S.G → S.A → P.KeyCoins)
def publicKeys : S.Code S.Keys := do
  let A ← gather S.enumG fun i => fetch S .matrix i
  return fun p => P.pubKey (A p.1) (K p.1 p.2)

theorem publicKeys_returns : Returns T (publicKeys K)
    (fun j => P.pubKey (T ⟨.matrix,j.1⟩) (K j.1 j.2)) := by
  unfold publicKeys
  exact (gather_returns T _ _ (fun i => fetched T .matrix i)).bind (done T _)

def unmask (x : S.G × S.I → P.L) (δ : P.L) (Y : Payload P) : S.Code P.Pairs := do
  let hash ← gather (Equiv.refl (Fin P.n)) fun j => gather bitEnum fun b =>
    fetch S .output (Y.1,j,b + u.2 j,
      lam P.π δ (b + u.2 j) (mix (P.outRow u.1 j ∘ S.coord) x))
  return fun j b => Y.2 j b + hash j b

theorem unmask_returns (d : BitVec P.wb) (R : S.Response) (anchor : S.G → S.A) (Y : Payload P) :
    let c := effective T d R K
    Returns T (unmask u (selected c anchor) (extract c anchor S.cands) Y)
      (offer T d R K anchor u Y) := by
  let c := effective T d R K
  let H := fun j b => output T Y.1 j (b + u.2 j)
    (lam P.π (extract c anchor S.cands) (b + u.2 j) (mix (P.outRow u.1 j ∘ S.coord) (selected c anchor)))
  unfold unmask
  refine (gather_returns T _ H fun j => gather_returns T _ (H j) fun b =>
    fetched T .output _).bind ?_
  exact done T _

variable [LocalCodec S.codec]

def split (s : S.Sender) (k : S.First) (h : BitVec P.wb) (noise : P.Check → ZMod 2) :
    S.Code S.Response := do
  let d ← fetch S .first k
  let ρ ← fetch S .challenge (d,h)
  let v ← fetch S .tweak ρ
  let L ← makeBody s k (P.tweak v)
  let a ← fetch S .check ρ
  let known ← gather S.enumCheck fun j =>
    let z := mix (P.column a j) s.base
    fetch S .tag (s.salt,ρ,j,P.π z,z)
  return (L,fun j b =>
    if b = P.π (mix (P.column a j) s.base) then known j else noise j)

theorem split_returns : Returns T (split s k h noise) (splitResponse T s k h noise) := by
  unfold split
  refine (fetched T .first k).bind ?_
  refine (fetched T .challenge _).bind ?_
  refine (fetched T .tweak _).bind ?_
  refine (makeBody_returns T s k _).bind ?_
  refine (fetched T .check _).bind ?_
  let f (j : P.Check) := mix (checks T (preview T k h) j) s.base
  refine (gather_returns T _ (fun j => tag T s.salt (preview T k h) j (P.π (f j)) (f j))
    (fun j => fetched T .tag _)).bind ?_
  generalize hv : splitResponse T s k h noise = value
  suffices eq : value = (splitBody T s k h,fun j b =>
      if b = P.π (f j) then tag T s.salt (preview T k h) j (P.π (f j)) (f j) else noise j) by
    rw [eq]
    exact done T _
  rw [← hv]
  refine Prod.ext rfl ?_
  funext j b
  change (if b = P.π (f j) then tag T s.salt (preview T k h) j b (f j) else noise j) = _
  by_cases hb : b = P.π (f j) <;> simp [hb]

end QromOT.BatchOT.Grouped.Shape.Reads
