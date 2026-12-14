import EchoOT.Compressed.AsymMatrix38

/-! # Reading independent binary columns through the one-symbol trace check

Choose coordinates with field element one in a reserved position. In the
trace-dual basis the row vectors ignore that position. Replacing a zero
multiplier by one therefore preserves every transmitted check bit.
The field and basis exist only in the proof. No field arithmetic or search
for irreducible polynomials occurs in the check algorithm.
-/

noncomputable section
namespace EchoOT.BatchOT.FS.Growing38.Check
open Module
abbrev V (d : ℕ) := Fin d → ZMod 2
def size (r m : ℕ) := r + m + 1
abbrev FieldAt (r m : ℕ) := GaloisField 2 (size r m)
abbrev Seed (r m : ℕ) := Fin m → V (size r m)

variable (r m : ℕ)
abbrev finite : Fintype (FieldAt r m) :=
  Fintype.ofFinite _

attribute [local instance] finite
open scoped Classical

theorem card : Fintype.card (FieldAt r m) = 2 ^ size r m :=
  (Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 _ (by unfold size; omega)))

def points : Fin m ↪ FieldAt r m :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, card]
    exact le_trans (by unfold size; omega) (Nat.lt_two_pow_self (n := size r m)).le))

def ix (i : Fin r) : Fin (size r m) := ⟨i.val,by unfold size; omega⟩
def extra : Fin (size r m) := ⟨r,by unfold size; omega⟩

theorem coordsExist : ∃ e : FieldAt r m ≃ₗ[ZMod 2] V (size r m),
    e 1 = Pi.single (extra r m) 1 := by
  let e : FieldAt r m ≃ₗ[ZMod 2] V (size r m) :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [GaloisField.finrank 2 (by unfold size; omega),finrank_fintype_fun_eq_card,Fintype.card_fin])
  let v : V (size r m) := Pi.single (extra r m) 1
  have hv : v ≠ 0 := by
    intro h
    have := congrFun h (extra r m)
    simp [v] at this
  let a := LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ (e 1) (by simp)
  let b := LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ v hv
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  refine ⟨e.trans g, ?_⟩
  have t := hg (a 1)
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at t
  simpa [a,b,v] using t.symm

def coords := (coordsExist r m).choose
def dual : FieldAt r m ≃ₗ[ZMod 2] Dual (ZMod 2) (FieldAt r m) :=
  (Algebra.traceForm _ _).toDual (traceForm_nondegenerate _ _)

def basis (i : Fin r) : FieldAt r m :=
  (dual r m).symm ((LinearMap.proj (ix r m i)).comp (coords r m).toLinearMap)

theorem pairing (b : FieldAt r m) (i : Fin r) :
    Algebra.trace (ZMod 2) (FieldAt r m) (b * basis r m i) = coords r m b (ix r m i) := by
  rw [mul_comm]
  change dual r m (basis r m i) b = _
  rw [basis,LinearEquiv.apply_symm_apply]
  rfl

def pack : V r →ₗ[ZMod 2] (Fin 1 → FieldAt r m) where
  toFun x _ := ∑ i, x i • basis r m i
  map_add' x y := by ext; simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by ext; simp [Finset.smul_sum, mul_smul]

theorem pack_single (i : Fin r) (j : Fin 1) :
    pack r m (Pi.single i 1) j = basis r m i := by
  simp [pack, Pi.single_apply]

theorem inj : Function.Injective (pack r m) := by
  intro x y h
  funext i
  let b := (coords r m).symm (Pi.single (ix r m i) 1)
  have val (z : V r) : (Algebra.trace (ZMod 2) (FieldAt r m)) (b * pack r m z 0) = z i := by
    have he : Function.Injective (ix r m) := fun _ _ h => Fin.ext (congrArg (Fin.val (n := size r m)) h)
    simp only [pack,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,mul_smul_comm,
      map_sum,map_smul,pairing,b,LinearEquiv.apply_symm_apply]
    simp [Pi.single_apply,he.eq_iff]
  rw [← val x,← val y,h]

def words : Seed r m ≃ (Fin m → FieldAt r m) :=
  Equiv.arrowCongr (Equiv.refl _) (coords r m).symm.toEquiv

theorem coeff (x : Seed r m) (j : Fin m) (i : Fin r) :
    Separation.col (pack r m) (points r m) (words r m x) j i = x j (ix r m i) := by
  classical
  simp only [Separation.col,CheckCode.checkBit,CheckCode.evalPoly,Fin.sum_univ_one,pack_single,
    Fin.val_zero,pow_zero,mul_one,pairing]
  have he : coords r m (words r m x j) = x j := (coords r m).apply_symm_apply _
  unfold CheckCode.nz
  split
  · rename_i h
    rw [h,map_zero] at he
    rw [show coords r m 1 = _ from (coordsExist r m).choose_spec,← he]
    simp [show ix r m i ≠ extra r m by
      intro hh; exact i.isLt.ne (congrArg (Fin.val (n := size r m)) hh)]
  · rw [he]

end EchoOT.BatchOT.FS.Growing38.Check
