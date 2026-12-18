module

public import QromOT.Grouped.SimReads

/-! # Receiver-side checks and extraction using the switched keys -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Reads
variable {P : Params} {S : Shape P} [LocalCodec S.codec]
  (T : S.Table) (K : S.G → S.A → P.KeyCoins) (r : S.Receiver)
  (d : BitVec P.wb) (R : S.Response)

def allLabels : S.Code (S.G → S.A → S.I → P.L) := do
  let h ← fetch S .bind R.1
  let c ← fetch S .challenge (d,h)
  let γ ← fetch S .tweak c
  let DU ← fetch S .shared ()
  let y ← gather S.enumG fun i => gather S.enumA fun a =>
    decrypt (branch K r (fun _ => a)) R.1 DU i
  return fun i a j => y i a j + S.bits a j • P.tweak γ

theorem allLabels_returns : Returns T (allLabels K r d R) (effective T d R K) := by
  unfold allLabels
  refine (fetched T .bind _).bind ?_
  refine (fetched T .challenge _).bind ?_
  refine (fetched T .tweak _).bind ?_
  refine (fetched T .shared _).bind ?_
  let v i a := decoded T R.1 i a (P.secret (K i a))
  refine (gather_returns T _ v fun i => gather_returns T _ (v i) fun a =>
    decrypt_returns T (branch K r (fun _ => a)) R.1 i).bind ?_
  exact done T _

/-- Run the honest receiver check for one sampled branch vector. Only if
that check passes, decrypt the remaining tails and scan the candidate differences. -/
def inspect : S.Code (Option ((S.G × S.I → P.L) × P.L)) := do
  match ← check (branch K r r.choice) d R with
  | none => pure none
  | some x =>
    let c ← allLabels K r d R
    return some (x ∘ S.coord,extract c r.choice S.cands)

theorem inspect_returns : Returns T (inspect K r d R)
    ((verify T (branch K r r.choice) d R).map fun _ =>
      let c := effective T d R K
      (selected c r.choice,extract c r.choice S.cands)) := by
  unfold inspect
  refine (check_returns T _ _ _).bind ?_
  cases e : verify T (branch K r r.choice) d R with
  | none => exact done T _
  | some x =>
    have hx : selected (effective T d R K) r.choice = x ∘ S.coord := by
      rw [effective_eq T d R K r r.choice]
      dsimp only [verify] at e
      split at e
      · rw [← Option.some.inj e]; rfl
      · contradiction
    simp only [Option.map_some,hx]
    exact (allLabels_returns T K r d R).bind (done T _)

end QromOT.BatchOT.Grouped.Shape.Reads
