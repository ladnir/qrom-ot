import QromOT.Grouped.EightSigned

/-! # Edge sets for the short negacyclic autocorrelations -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open Cslib QromOT.BatchOT.Grouped.Eight.Ring QromOT.BatchOTq
open scoped BigOperators Matrix
set_option synthInstance.maxSize 3000
open Fallback

abbrev Lag := {d : Axis // 0 < d.val ∧ d.val < 256}

theorem axis_add (u v : Axis) :
    (u+v).val = if u.val+v.val < 512 then u.val+v.val else u.val+v.val-512 := by
  rw [Fin.val_add]; split <;> omega

theorem axis_neg (d : Lag) : (-d.val).val = 512 - d.val.val := by
  have h := d.property
  rw [Fin.val_neg,ite_eq_right (show d.val ≠ 0 from fun e => by
    have := h.1
    simp [e] at this)]

/-- Short lags increase the largest vertex. For longer lags, two
steps from the smallest vertex would reach an even smaller vertex. -/
theorem not_closed (d : Lag) (U : Finset Axis) (hu : U.Nonempty)
    (h : ∀ i ∈ U, i.val < 308) :
    ∃ i ∈ U, i+d.val ∉ U := by
  by_contra! hc
  have hd := d.property
  let i := U.max' hu
  have hi : i ∈ U := max'_mem _ _
  have hmi := h i hi
  have he : (i+d.val).val ≤ i.val := U.le_max' _ (hc i hi)
  rw [axis_add] at he
  let k := U.min' hu
  have hk : k ∈ U := min'_mem _ _
  have hm := h _ (hc _ (hc _ hk))
  have hm' := h _ (hc _ hk)
  have e : k.val ≤ (k+d.val).val := U.min'_le _ (hc _ hk)
  have e' : k.val ≤ (k+d.val+d.val).val := U.min'_le _ (hc _ (hc _ hk))
  have H (k : Axis) : (k+d.val).val = k.val+d.val.val ∨
      (k+d.val).val = k.val+d.val.val-512 ∧ 512 ≤ k.val+d.val.val := by
    rw [axis_add]; split <;> omega
  have h1 := H k
  have h2 := H (k+d.val)
  split at he <;> omega

variable {J : Finset Pos}

def edges (J : Finset Pos) (d : Lag) :=
  univ.filter fun p : J × J => atPos p.1 + d.val = atPos p.2

theorem mem_edges {d : Lag} {p : J × J} :
    p ∈ edges J d ↔ atPos p.1 + d.val = atPos p.2 := by simp [edges]

theorem fst_unique {d : Lag} {p r : J × J} (hp : p ∈ edges J d) (hr : r ∈ edges J d)
    (h : p.1 = r.1) : p = r := by
  exact Prod.ext h (atPos_inj (by rw [← mem_edges.mp hp,← mem_edges.mp hr,h]))

theorem sink {d : Lag} (E : Finset (J × J)) (he : E.Nonempty) (h : E ⊆ edges J d) :
    ∃ e ∈ E, ∀ p ∈ E, p.1 ≠ e.2 := by
  let U := E.image (fun e => atPos e.2)
  have low : ∀ i ∈ U, i.val < 308 := by
    intro i hi
    obtain ⟨p,_,rfl⟩ := mem_image.mp hi
    exact p.2.val.isLt
  obtain ⟨i,hi,miss⟩ := not_closed d U (he.image _) low
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  refine ⟨e,he,fun p hp ep => miss (mem_image.mpr ⟨p,hp,?_⟩)⟩
  rw [← mem_edges.mp (h hp),ep]

theorem snd_unique {d : Lag} {p r : J × J} (hp : p ∈ edges J d) (hr : r ∈ edges J d)
    (h : p.2 = r.2) : p = r := by
  apply fst_unique hp hr
  exact atPos_inj (add_right_cancel (by rw [mem_edges.mp hp,mem_edges.mp hr,h]))

def summand (d : Lag) (b : J → Bool) (p : J × J) :=
  polarity (b p.1) * (wrap (atPos p.1) d.val * polarity (b p.2))

theorem edge_sum (d : Lag) (b : J → Bool) :
    corr (signs b) d.val = ∑ p ∈ edges J d, summand d b p := by
  rw [corr,signed_sum b (fun i x => x * (wrap i d.val * signs b (i+d.val))) (by simp),
    edges,sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [signs,mul_sum,summand,mul_ite,mul_zero]
  exact sum_congr rfl fun k _ => by simp only [eq_comm (a:=atPos k)]

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
