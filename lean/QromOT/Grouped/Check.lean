module

public import QromOT.Grouped.Wire

/-! # Checking the response and recovering the chosen payload -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Reads

variable {P : Params} {S : Shape P} [LocalCodec S.codec]

/-- Decrypt only the selected tail. The second head in a four-way group
is checked for format but need not be decrypted. -/
def decrypt (r : S.Receiver) (L : S.Body) (DU : P.SharedPub) (i : S.G) : S.Code (S.I → P.L) := do
  let a := r.choice i
  let hb := S.tail a
  let v := P.dec DU (P.secret (r.key i)) (L.2.2.2.1 i hb.1) hb.2 (P.offset L.2.1 L.2.2.1 hb.2)
  let J ← readPad (S := S) i a (LocalCodec.output (c := S.codec) v)
  return S.codec.unpack J v (L.2.2.2.2 i a)

theorem decrypt_returns (T : S.Table) (r : S.Receiver) (L : S.Body) (i : S.G) :
    Returns T (decrypt r L (T ⟨.shared,()⟩) i)
      (decoded T L i (r.choice i) (P.secret (r.key i))) := by
  unfold decrypt
  refine (readPad_returns T i _ _).bind ?_
  rw [LocalCodec.unpack_at (c := S.codec)]
  exact done T _

def check (r : S.Receiver) (d : BitVec P.wb) (R : S.Response) : S.Code (Option (P.Row → P.L)) := do
  let L := R.1
  let h ← fetch S .bind L
  let ρ ← fetch S .challenge (d,h)
  let v ← fetch S .tweak ρ
  let A ← fetch S .check ρ
  let DU ← fetch S .shared ()
  let y ← gather S.enumG (decrypt r L DU)
  let x := fun p : P.Row =>
    let ij := S.coord.symm p
    y ij.1 ij.2 + S.bits (r.choice ij.1) ij.2 • P.tweak v
  let z := fun j => mix (P.column A j) x
  let expected ← gather S.enumCheck fun j => fetch S .tag (L.1,ρ,j,P.π (z j),z j)
  return if (∀ i a, P.formatValid (L.2.2.2.1 i a) = true) ∧
      (∀ j, R.2 j (P.π (z j)) = expected j) then some x else none

theorem check_returns (T : S.Table) (r : S.Receiver) (d : BitVec P.wb) (R : S.Response) :
    Returns T (check r d R) (verify T r d R) := by
  unfold check
  refine (fetched T .bind _).bind ?_
  refine (fetched T .challenge _).bind ?_
  refine (fetched T .tweak _).bind ?_
  refine (fetched T .check _).bind ?_
  refine (fetched T .shared ()).bind ?_
  refine (gather_returns T _ _ (decrypt_returns T r R.1)).bind ?_
  let ρ := T ⟨.challenge,d,T ⟨.bind,R.1⟩⟩
  let x := labels T r ρ R.1
  let z := fun j => mix (checks T ρ j) x
  refine (gather_returns T _ (fun j => tag T R.1.1 ρ j (P.π (z j)) (z j))
    fun j => fetched T .tag _).bind ?_
  exact done T _

def finish (r : S.Receiver) (σ : P.Choice) (x : P.Row → P.L) (Y : Payload P) : S.Code P.Output := do
  let masks ← gather (Equiv.refl (Fin P.n)) fun j => fetch S .output (Y.1,j,σ j + (correct r σ x).2 j,
    mix (P.outRow r.matrix j) x)
  return fun j => Y.2 j (σ j) + masks j

omit [LocalCodec S.codec] in
theorem finish_returns (T : S.Table) (r : S.Receiver) (σ : P.Choice) (x : P.Row → P.L)
    (Y : Payload P) : Returns T (finish r σ x Y) (receive T r σ x Y) := by
  unfold finish
  refine (gather_returns T _ (fun j => output T Y.1 j (σ j + (correct r σ x).2 j)
    (mix (P.outRow r.matrix j) x)) fun j => fetched T .output _).bind ?_
  exact done T _

end QromOT.BatchOT.Grouped.Shape.Reads
