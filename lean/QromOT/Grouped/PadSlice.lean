module

public import QromOT.Grouped.TailQuantum
public import QromOT.Grouped.PadGlobal

/-! # Independence of the retained branch from the private pad comparison -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape

open QromOT.BatchOTq.Receiver.Rows
open scoped BigOperators
variable {P : Params} {S : Shape P}

abbrev PadTable (S : Shape P) := S.G × S.A → P.L → S.I → P.L

def readPads (T : S.Table) : S.PadTable := fun j => pad T j.1 j.2

def setPads (T : S.Table) (J : S.PadTable) : S.Table
  | ⟨.pad,i,a,z⟩ => J (i,a) z
  | x => T x

theorem read_set (T : S.Table) (J : S.PadTable) : readPads (setPads T J) = J := rfl

theorem set_read (T : S.Table) (J : S.PadTable) :
    setPads (setPads T J) (readPads T) = T := by
  funext x
  obtain ⟨d,x⟩ := x
  cases d <;> rfl

def exchangePads : Equiv.Perm (S.Table × S.PadTable) :=
  (show Function.Involutive (fun w : S.Table × S.PadTable =>
    (setPads w.1 w.2, readPads w.1)) from fun w => Prod.ext (set_read w.1 w.2) rfl).toPerm

theorem fresh_pads (f : S.Table → ℝ) :
    (𝔼 T, f T) = 𝔼 T, 𝔼 J, f (setPads T J) := by
  have he := Fintype.expect_equiv (exchangePads (S := S)) (fun w => f (setPads w.1 w.2))
    (fun w => f w.1) (fun _ => rfl)
  simp only [QromOT.BatchOTq.expect_prod,
    Finset.expect_const Finset.univ_nonempty] at he
  exact he.symm

theorem keys_set (T : S.Table) (J : S.PadTable) (k : S.First) (i : S.G) :
    keys (setPads T J) k i = keys T k i := rfl

theorem retain_set (H : RowHiding P) (T : S.Table) (J : S.PadTable) (k : S.First) :
    S.retain H (setPads T J) k = S.retain H T k := rfl

theorem retain_write (H : RowHiding P) (T : S.Table) (L : S.Body) (h : BitVec P.wb)
    (k : S.First) : S.retain H (install T L h) k = S.retain H T k := by
  have hi (i : S.G) : keys (install T L h) k i = keys T k i := by
    funext a
    change (k i).1 + install T L h ⟨.outer,i,a,(S.cells i).zPad S.layout
      (install T L h) (k i) a⟩ = _
    rw [install_other _ _ _ (d := .outer) (by decide)]
    have hz : (S.cells i).zPad S.layout (install T L h) (k i) a =
        (S.cells i).zPad S.layout T (k i) a := by
      unfold Cells.zPad
      have hh : install T L h ((S.cells i).addr S.layout (k i) a) =
          T ((S.cells i).addr S.layout (k i) a) :=
        install_other _ _ _ (d := .inner) (by decide) _
      rw [hh]
    rw [hz]
    rfl
  funext i
  unfold retain
  rw [hi]
  congr 1


end QromOT.BatchOT.Grouped.Shape
