import EchoOT.Compressed.AsymSound38

/-! # Exact worst-case replacement distance and root mean square hiding loss -/

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

noncomputable section
namespace EchoOT.BatchOT.FS.Growing38

open Cslib Cslib.Probability Finset
open scoped BigOperators

variable (R : Row) (k : ℕ)

local notation "P" => params R k

def replacementGap (A : (P).RowPub) (U : (P).SharedPub) (K : ZMod 2 → (P).Key)
    (m : ZMod 2 → (P).L) (D : ZMod 2 → (P).Offset) (h : ZMod 2)
    (f : (P).RowCt → ℝ) : ℝ :=
  |average (P).encLaw (fun e => f ((P).encrypt A U K m D e)) -
    average (P).encLaw (fun e => 𝔼 v : Tail k, f (replace k h ((P).encrypt A U K m D e) v))|

private theorem expectationUnit {X : Type} [Fintype X] [Nonempty X]
    {f : X → ℝ} (lo : ∀ x, 0 ≤ f x) (hi : ∀ x, f x ≤ 1) :
    (𝔼 x : X, f x) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.expect_nonneg (fun x _ => lo x), ?_⟩
  rw [← Fintype.expect_const (ι := X) (1 : ℝ)]
  exact Finset.expect_le_expect (fun x _ => hi x)

private theorem averageUnit {X : Type} [Fintype X] (p : PMF X)
    {f : X → ℝ} (lo : ∀ x, 0 ≤ f x) (hi : ∀ x, f x ≤ 1) :
    average p f ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rw [← average_const p 0]
    exact average_mono p lo
  · rw [← average_const p 1]
    exact average_mono p hi

private theorem gap_le_one (A : (P).RowPub) (U : (P).SharedPub) (K : ZMod 2 → (P).Key)
    (m : ZMod 2 → (P).L) (D : ZMod 2 → (P).Offset) (h : ZMod 2) (f : (P).RowCt → ℝ)
    (lo : ∀ c, 0 ≤ f c) (hi : ∀ c, f c ≤ 1) :
    replacementGap R k A U K m D h f ≤ 1 := by
  let ct := fun e => (P).encrypt A U K m D e
  obtain ⟨lx,ux⟩ := averageUnit (P).encLaw
    (f := fun e => f (ct e)) (fun e => lo (ct e)) (fun e => hi (ct e))
  have ev e := expectationUnit
    (f := fun v : Tail k => f (replace k h (ct e) v))
    (fun v => lo (replace k h (ct e) v)) (fun v => hi (replace k h (ct e) v))
  obtain ⟨ly,uy⟩ := averageUnit (P).encLaw (fun e => (ev e).1) (fun e => (ev e).2)
  change |average (P).encLaw (fun e => f (ct e)) -
    average (P).encLaw (fun e => 𝔼 v : Tail k, f (replace k h (ct e) v))| ≤ 1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def replacementGaps (A : (P).RowPub) (K : ZMod 2 → (P).Key) (h : ZMod 2) : Set ℝ :=
  {x | ∃ (U : (P).SharedPub) (m : ZMod 2 → (P).L) (D : ZMod 2 → (P).Offset)
    (f : (P).RowCt → ℝ), (∀ c, 0 ≤ f c) ∧ (∀ c, f c ≤ 1) ∧
    x = replacementGap R k A U K m D h f}

private theorem gap_upper (A : (P).RowPub) (K : ZMod 2 → (P).Key) (h : ZMod 2) :
    ∀ x ∈ insert 0 (replacementGaps R k A K h), x ≤ 1 := by
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | ⟨U,m,D,f,lo,hi,rfl⟩
  · exact zero_le_one
  · exact gap_le_one R k A U K m D h f lo hi

private theorem gap_bdd (A : (P).RowPub) (K : ZMod 2 → (P).Key) (h : ZMod 2) :
    BddAbove (insert 0 (replacementGaps R k A K h)) :=
  ⟨1, gap_upper R k A K h⟩

def replacementDistance (A : (P).RowPub) (K : ZMod 2 → (P).Key) (h : ZMod 2) : ℝ :=
  sSup (insert 0 (replacementGaps R k A K h))

theorem distance_range (A : (P).RowPub) (K : ZMod 2 → (P).Key) (h : ZMod 2) :
    replacementDistance R k A K h ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_csSup (gap_bdd R k A K h) (Set.mem_insert _ _),
    csSup_le ⟨0,Set.mem_insert _ _⟩ (gap_upper R k A K h)⟩

def replacementMoment (A : (P).RowPub) (h : ZMod 2) (b : (P).Key) : ℝ :=
  𝔼 x : (P).Key, replacementDistance R k A (fun a => if a = h then x else b) h ^ 2

def momentValues : Set ℝ :=
  Set.range fun p : (P).RowPub × ZMod 2 × (P).Key => replacementMoment R k p.1 p.2.1 p.2.2

private theorem moment_bdd : BddAbove (insert 0 (momentValues R k)) := by
  refine ⟨1, ?_⟩
  intro y hy
  rcases Set.mem_insert_iff.mp hy with rfl | ⟨⟨A,h,b⟩,rfl⟩
  · exact zero_le_one
  · unfold replacementMoment
    apply (expectationUnit (fun _ => sq_nonneg _) ?_).2
    intro x
    obtain ⟨lo,hi⟩ := distance_range R k A (fun a => if a = h then x else b) h
    nlinarith only [sq_nonneg (replacementDistance R k A (fun a => if a = h then x else b) h - 1),
      mul_nonneg lo (sub_nonneg.mpr hi), hi]

def squaredMoment : ℝ := sSup (insert 0 (momentValues R k))

theorem squaredMoment_nonneg : 0 ≤ squaredMoment R k :=
  le_csSup (moment_bdd R k) (Set.mem_insert _ _)

def statisticalError : ℝ := Real.sqrt (squaredMoment R k)

/-- These are the supremal testing and moment losses for the actual row
encryption and tail replacement distributions. -/
def statistical : Hiding R k where
  dist := replacementDistance R k
  range := distance_range R k
  test A U K m D h f lo hi :=
    le_csSup (gap_bdd R k A K h) (Set.mem_insert_of_mem _ ⟨U,m,D,f,lo,hi,rfl⟩)
  τ := statisticalError R k
  nonneg := Real.sqrt_nonneg _
  moment A h b := by
    change replacementMoment R k A h b ≤ (statisticalError R k)^2
    rw [statisticalError, Real.sq_sqrt (squaredMoment_nonneg R k)]
    exact le_csSup (moment_bdd R k) (Set.mem_insert_of_mem _ ⟨⟨A,h,b⟩,rfl⟩)

end EchoOT.BatchOT.FS.Growing38
