import QromOT.Grouped.EightCoinMGF

/-! # Factor the unconditioned head and tape errors -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open Cslib QromOT.BatchOT.Grouped.Eight.Ring QromOT.BatchOTq
open scoped BigOperators Matrix
set_option synthInstance.maxSize 3000

abbrev HBlock := Lattice.Draw × (Axis → Fin 154 × ZMod q)
abbrev TBlock := Lattice.Draw × (Axis → Tape.DrawPair)
abbrev Blocks := (HBlock × HBlock) × (Fin 3 → TBlock)
abbrev MainSample := Lattice.Tape × Tapes × HeadCoins × Residues × Residues

def regroup : MainSample ≃ Blocks where
  toFun := fun ⟨u,r,c,v,w⟩ =>
    (((u.1.1,fun i => (c.1 i,v i)),(u.1.2,fun i => (c.2 i,w i))),
        fun k => (u.2 k,fun i => r (finProdFinEquiv (k,i))))
  invFun := fun ⟨⟨a,b⟩,z⟩ =>
    (((a.1,b.1),fun k => (z k).1),fun j =>
      (z ((finProdFinEquiv : Fin 3 × Fin 512 ≃ Fin 1536).symm j).1).2 ((finProdFinEquiv : Fin 3 × Fin 512 ≃ Fin 1536).symm j).2,
      (fun i => (a.2 i).1,fun i => (b.2 i).1),fun i => (a.2 i).2,fun i => (b.2 i).2)
  left_inv := by
    rintro ⟨u,r,c,v,w⟩
    simp only [Prod.mk.eta,Equiv.apply_symm_apply]
  right_inv := by
    rintro ⟨⟨a,b⟩,z⟩
    simp only [Equiv.symm_apply_apply,Prod.mk.eta]

def core (x : MainSample) := mainErr x.1 x.2.1 x.2.2.1 x.2.2.2

def hTerm (s : Axis → ℝ) (t : ℝ) (x : HBlock) :=
  (conv s *ᵥ (trit ∘ x.1)) ⬝ᵥ (headCoin t ∘ x.2)

def tTerm (s : Axis → ℝ) (t : ℝ) (x : TBlock) :=
  (conv s *ᵥ (trit ∘ x.1)) ⬝ᵥ (tapeCoin t ∘ x.2)

theorem core_sum (s : Axis → ℝ) (t : ℝ) (x : MainSample) :
    rate t/308 * project s (core x) =
      (hTerm s t (regroup x).1.1 + hTerm s t (regroup x).1.2) +
        ∑ i, tTerm s t ((regroup x).2 i) := by
  rcases x with ⟨u,r,c,v,w⟩
  have h (l : Lattice.Draw) (j : Noise) (a : Residues) :
      rate t / 308 * project s (centered (Lattice.poly l) * headErr a j) =
      hTerm s t (l,fun i => (j i,a i)) := by
    refine project_scalar s l _ _ _ fun i => ?_
    simp only [Function.comp_apply,headCoin,headErr,Negacyclic.coeffs_ofCoeffs,Int.cast_mul,
      Int.cast_ofNat]
    ring
  have g (i : Fin 3) :
      -(rate t) * project s (centered (Lattice.poly (u.2 i)) * signedTape r i) =
      tTerm s t (u.2 i,fun k => r (finProdFinEquiv (i,k))) := by
    refine project_scalar s _ _ _ _ fun k => ?_
    simp only [Function.comp_apply,tapeCoin,signedTape,Negacyclic.coeffs_ofCoeffs,
      Int.cast_sub,Int.cast_natCast]
  simp only [core, mainErr, Lattice.error, Lattice.secret, Fin.sum_univ_three,
    project_sub,project_add,project_smul,regroup,Equiv.coe_fn_mk,← h,← g]
  push_cast
  ring

theorem core_factor (s : Axis → ℝ) (t : ℝ) :
    (𝔼 x, exp (rate t/308 * project s (core x))) =
      (𝔼 a, exp (hTerm s t a))^2 * (𝔼 z, exp (tTerm s t z))^3 := by
  refine (Fintype.expect_equiv regroup _
    (fun b => exp (hTerm s t b.1.1 + hTerm s t b.1.2) *
      ∏ i, exp (tTerm s t (b.2 i))) ?_).trans ?_
  · intro x
    rw [core_sum,exp_add,exp_sum]
  · rw [factor (fun b => exp (hTerm s t b.1 + hTerm s t b.2))
      (fun z : Fin 3 → TBlock => ∏ i, exp (tTerm s t (z i))) _ (by intros; rfl)]
    rw [factor (fun a => exp (hTerm s t a)) (fun a => exp (hTerm s t a)) _
      (by intros; rw [exp_add]),expect_product_pi (fun _ z => exp (tTerm s t z))]
    rw [prod_const,card_univ,Fintype.card_fin,sq]

def radiusL (j : ℝ) := j*(j-1)
def intercept (j t : ℝ) :=
  1024 * (j*rate t/308 + log (normalizer (headScale t*j))) +
    1536 * log (normalizer (tapeScale t*j))
def gradient (j t : ℝ) :=
  1024 * slope (6/25) (headScale t) (radiusL j) +
    1536 * slope (6/25) (tapeScale t) (radiusL j)

structure Tilt (j t : ℝ) : Prop where
  pos : 0 < t
  head : Params j (radiusL j) (headScale t)
  tape : Params j (radiusL j) (tapeScale t)

theorem core_bound {s : Axis → ℝ} {j t : ℝ} (hs : normSq s = j) (hn : ∑ i, |s i| = j)
    (hp : Tilt j t) :
    (𝔼 x, exp (rate t/308 * project s (core x))) ≤
      exp (intercept j t + gradient j t * squareSum s) := by
  have geo := convolution_geometry s hs hn
  have hb := bilinear geo hp.head (headCoin t) (head_bound hp.pos)
  have tb := bilinear geo hp.tape (tapeCoin t) (fun x _ => tape_bound t x)
  rw [core_factor]
  unfold hTerm tTerm
  rw [expect_prod,expect_prod (X:=Lattice.Draw) (Y:=Axis → Tape.DrawPair)]
  refine (mul_le_mul (pow_le_pow_left₀ (expect_nonneg fun _ _ =>
      expect_nonneg fun _ _ => (exp_pos _).le) hb 2)
    (pow_le_pow_left₀ (expect_nonneg fun _ _ => expect_nonneg fun _ _ => (exp_pos _).le) tb 3)
    (pow_nonneg (expect_nonneg fun _ _ => expect_nonneg fun _ _ => (exp_pos _).le) _)
    (by positivity)).trans ?_
  rw [← exp_natCast_mul,← exp_natCast_mul,← exp_add]
  apply le_of_eq
  apply congrArg exp
  simp only [show Fintype.card Axis = 512 by simp [Axis],intercept,gradient,radiusL,Nat.cast_ofNat]
  ring

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
