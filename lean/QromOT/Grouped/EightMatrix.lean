module

public import QromOT.Grouped.EightProducts
public import QromOT.Grouped.EightSmall

/-! # Counting the exceptional matrices

For each nonzero difference either field projection can witness that
multiplication has at least q^256 outputs. Translate the kernel by an
explicit set of that many representatives. The two columns are independent.
-/
@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Ring
open Ring512 (lo hi)
open Cslib Finset Polynomial
open scoped Classical
set_option maxHeartbeats 600000
set_option exponentiation.threshold 1100

abbrev ColumnPart := Fin 256 → ZMod q

def embed (v : ColumnPart) : R := Negacyclic.ofCoeffs fun i =>
  if h : i.val < 256 then v ⟨i,h⟩ else 0

private theorem projected {s : ZMod q} (hs : s^2 = -1) :
    Function.Injective (fun v => psi hs (embed v)) := by
  intro x y h
  have e : psi hs (embed x - embed y) = 0 := by rw [map_sub,sub_eq_zero]; exact h
  funext j
  have he := (psi_eq_zero_iff hs _).mp e j
  change ((embed x).coeffs (lo j) - (embed y).coeffs (lo j)) +
    s * ((embed x).coeffs (hi j) - (embed y).coeffs (hi j)) = 0 at he
  simpa [embed,lo,hi,j.isLt,sub_eq_zero] using he

private theorem many (d : Triple) (i : Fin 3) {s : ZMod q} (hs : s^2 = -1)
    (ne : psi hs (d i) ≠ 0) :
    Function.Injective (fun a => inner (Pi.single i (embed a)) d) := by
  have : Fact (Irreducible (X ^ 256 - C s : (ZMod q)[X])) := ⟨irreducible_X_pow_sub_C hs⟩
  intro a b eq
  have e : embed a * d i = embed b * d i := by simpa [inner,Pi.single_apply] using eq
  have he := congrArg (psi hs) e
  rw [map_mul,map_mul] at he
  exact projected hs (mul_right_cancel₀ ne he)

abbrev Null (d : Triple) := {p : Triple // inner p d = 0}

theorem column (d : Triple) (ne : d ≠ 0) :
    Fintype.card (Null d) * q^256 ≤ Fintype.card Triple := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have inj : Function.Injective (fun a => inner (Pi.single i (embed a)) d) := by
    by_cases hp : psi c_sq (d i) = 0
    · exact many d i neg_c_sq (fun hm => hi (eq_zero_of_psi _ hp hm))
    exact many d i c_sq hp
  let f := fun a : Null d × ColumnPart => a.1.val + Pi.single i (embed a.2)
  have hf (a : Null d × ColumnPart) : inner (f a) d = inner (Pi.single i (embed a.2)) d := by
    have add (x y : Triple) : inner (x+y) d = inner x d + inner y d := by
      simp [inner,add_mul,sum_add_distrib]
    unfold f
    rw [add,a.1.property,zero_add]
  have h : Function.Injective f := by
    intro a b e
    have e' := congrArg (fun p => inner p d) e
    rw [hf,hf] at e'
    have h₂ := inj e'
    apply Prod.ext _ h₂
    apply Subtype.ext
    unfold f at e
    rw [h₂] at e
    exact add_right_cancel e
  have he := Fintype.card_le_of_injective _ h
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card] at he
  exact he

abbrev Matrix := Triple × Triple

def annihilates (A : Matrix) (d : Triple) : Prop := inner A.1 d = 0 ∧ inner A.2 d = 0

theorem both (d : Triple) (ne : d ≠ 0) :
    #{A | annihilates A d} * q^512 ≤ Fintype.card Matrix := by
  let e : {A // annihilates A d} ≃ (Null d × Null d) :=
    ⟨fun x => (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩),
      fun x => ⟨(x.1.val,x.2.val),x.1.property,x.2.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_prod,Fintype.card_prod,
    show q^512 = q^256 * q^256 from pow_add q 256 256,mul_mul_mul_comm]
  exact Nat.mul_le_mul (column d ne) (column d ne)

end QromOT.BatchOT.Grouped.Eight.Ring
