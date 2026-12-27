module

public import QromOT.Grouped.EightRing
public import QromOT.Grouped.EightHiding

/-! # Two products with a common offset

A difference that survives both projections gives balanced target products.
Different components may witness nonvanishing in the two fields.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Ring
open Cslib

abbrev Key := Triple × FieldVector

def low (v : R) : FieldVector := fun j => v.coeffs (Fin.castLE (by decide) j)

def product (y : Triple) (k : Key) := low (inner k.1 y) + k.2

def pair (x y : Triple) : Key →+ FieldVector × FieldVector :=
  AddMonoidHom.mk' (fun k => (product x k,product y k)) fun a b => by
    have add (v w : R) : low (v+w) = low v + low w := rfl
    simp only [product,inner,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,
      Finset.sum_add_distrib,add]
    exact Prod.ext (add_add_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)

open Finset

private theorem fibers {K V : Type} [Fintype K] [AddGroup K] [Fintype V]
    [AddGroup V] [DecidableEq (V × V)] (u v : K → V) (p : K →+ V × V)
    (eq : ∀ k, p k = (u k,v k)) (surj : Function.Surjective p)
    (n : ℕ) (hn : Fintype.card (V × V) = n) (z : V × V) :
    #{k | (u k,v k) = z} * n = Fintype.card K := by
  have hc := Ring512.card_fiber_mul_card p surj z
  simpa only [eq, hn] using hc

set_option maxRecDepth 900
set_option exponentiation.threshold 700 in
theorem surjective (x y : Triple) (h : ¬ Bad (x-y)) :
    Function.Surjective (pair x y) := by
    rintro ⟨z,z'⟩
    let w : R := Negacyclic.ofCoeffs fun j =>
      if h : (j : ℕ) < 308 then (z - z') ⟨j,h⟩ else 0
    have hw : low w = z - z' := by funext j; simp [w,low,j.isLt]
    obtain ⟨p,hp⟩ := detects _ h w
    change inner p (x-y) = w at hp
    have he : low (inner p x) - low (inner p y) = z-z' := by
      change low (inner p x - inner p y) = _
      rw [show inner p x - inner p y = inner p (x-y) from by
        simp [inner,mul_sub,Finset.sum_sub_distrib],hp,hw]
    refine ⟨(p,z-low (inner p x)), ?_⟩
    change (low (inner p x) + (z - low (inner p x)),
      low (inner p y) + (z - low (inner p x))) = (z,z')
    refine Prod.ext (by dsimp; abel) ?_
    change low (inner p y) + (z - low (inner p x)) = z'
    calc
      _ = z - (low (inner p x) - low (inner p y)) := by abel
      _ = _ := by rw [he]; abel

set_option exponentiation.threshold 700 in
private theorem cardV : Fintype.card (FieldVector × FieldVector) = 21613^616 := by
  have lift (n d : ℕ) (V : Type) [Fintype V] (h : Fintype.card V = n^d) :
      Fintype.card (V × V) = n^(d+d) := by rw [Fintype.card_prod,h,pow_add]
  have single : Fintype.card FieldVector = 21613^308 := by
    simp only [FieldVector,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  have hn : 308 + 308 = (616:ℕ) := by decide
  exact (lift 21613 308 FieldVector single).trans (congrArg (fun e => 21613^e) hn)

set_option exponentiation.threshold 700 in
theorem balanced (x y : Triple) (h : ¬ Bad (x-y)) :
    Balanced (product x) (product y) := by
  have surj := surjective x y h
  exact @fibers Key FieldVector _ _ _ _ _ (product x) (product y) (pair x y)
    (fun _ => rfl) surj (21613^616) cardV

end QromOT.BatchOT.Grouped.Eight.Ring
