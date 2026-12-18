module

public import QromOT.Grouped.Wire

/-! # The honest sender's read programs and their exact semantics -/

@[expose] public noncomputable section

namespace QromOT.BatchOT.Grouped.Shape.Reads

variable {P : Params} {S : Shape P} [LocalCodec S.codec]

def makeBody (s : S.Sender) (k : S.First) (δ : P.L) : S.Code S.Body := do
  let DU ← fetch S .shared ()
  let A ← gather S.enumG (fun i => fetch S .matrix i)
  let keys ← gather S.enumG (fun i => gather S.enumA (key k i))
  let values ← gather S.enumG (fun i => gather S.enumA (prepare s δ i))
  return (s.salt, s.offsets 0, s.offsets 1,
    (fun i h => P.encrypt (A i) DU
      (fun b => keys i (S.tail.symm (h,b))) (fun b => (values i (S.tail.symm (h,b))).1)
      s.offsets (s.coins i h)), fun i a => (values i a).2)

theorem makeBody_returns (T : S.Table) (s : S.Sender) (k : S.First) (δ : P.L) :
    Returns T (makeBody s k δ) (body T s k δ) := by
  unfold makeBody
  refine (fetched T .shared ()).bind ?_
  refine (gather_returns T _ _ (fun i => fetched T .matrix i)).bind ?_
  refine (gather_returns T _ _ (fun i => gather_returns T _ _ (key_returns T k i))).bind ?_
  refine (gather_returns T _ _ (fun i => gather_returns T _ _ (prepare_returns T s δ i))).bind ?_
  exact done T _

def reply (s : S.Sender) (k : S.First) : S.Code (S.Response × P.L) := do
  let L ← makeBody s k s.difference.val
  let d ← fetch S .first k
  let h ← fetch S .bind L
  let ρ ← fetch S .challenge (d,h)
  let v ← fetch S .tweak ρ
  let A ← fetch S .check ρ
  let δ := s.difference.val + P.tweak v
  let tags ← gather S.enumCheck fun j => gather bitEnum fun b =>
    fetch S .tag (s.salt,ρ,j,b,lam P.π δ b (mix (P.column A j) s.base))
  return ((L,tags),δ)

theorem reply_returns (T : S.Table) (s : S.Sender) (k : S.First) :
    Returns T (reply s k) (respond T s k) := by
  unfold reply
  refine (makeBody_returns T s k _).bind ?_
  refine (fetched T .first k).bind ?_
  refine (fetched T .bind _).bind ?_
  refine (fetched T .challenge _).bind ?_
  refine (fetched T .tweak _).bind ?_
  refine (fetched T .check _).bind ?_
  let ρ := hash T k (body T s k s.difference.val)
  let δ := s.difference.val + gamma T ρ
  refine (gather_returns T _ (tags T s ρ δ) fun j =>
    gather_returns T _ (tags T s ρ δ j) fun b => fetched T .tag _).bind ?_
  exact done T _

def payload (s : S.Sender) (M : P.Pairs) (δ : P.L) (u : Correction P) : S.Code (Payload P) := do
  let masks ← gather (Equiv.refl (Fin P.n)) fun j => gather bitEnum fun b =>
    fetch S .output (s.finalSalt,j,b + u.2 j,lam P.π δ (b + u.2 j) (mix (P.outRow u.1 j) s.base))
  return (s.finalSalt, fun j b => M j b + masks j b)

omit [LocalCodec S.codec] in
theorem payload_returns (T : S.Table) (s : S.Sender) (M : P.Pairs) (δ : P.L) (u : Correction P) :
    Returns T (payload s M δ u) (send T s M δ u) := by
  unfold payload
  let Y := fun (j : Fin P.n) (b : ZMod 2) => output T s.finalSalt j (b + u.2 j)
    (lam P.π δ (b + u.2 j) (mix (P.outRow u.1 j) s.base))
  refine (gather_returns T _ Y fun j => gather_returns T _ (Y j) fun b =>
    fetched T .output _).bind ?_
  exact done T _

end QromOT.BatchOT.Grouped.Shape.Reads
