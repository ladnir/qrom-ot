module

public import QromOT.Grouped.EightHead

/-! # The one-head sender sampler

The retained index and the target index can vary freely. The first public
matrix, head offset and every sibling key and offset are fixed here. The
target product has its own independent rounding tape. The separation of
that tape is only for the conditional collision calculation.
-/
@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Ring
open Cslib Cslib.Probability.PMF MarginalCoupling MaskBridge
open scoped Classical
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 3000

abbrev Tapes := Fin 1536 → Tape.DrawPair

def values (r : Tapes) : Main := fun i => Tape.modQ (Tape.diff (r i))

def triples (r : Tapes) : Triple := fun i =>
  Negacyclic.ofCoeffs fun j => values r (finProdFinEquiv (i,j))

theorem recover {x y : Tapes} (h : triples x = triples y) : values x = values y := by
  funext z
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 512 ≃ Fin 1536).surjective z
  exact congrArg (fun w : R => w.coeffs j) (congrFun h i)

theorem short (x : Tapes) (i : Fin 3) : Small 102 (triples x i) := by
  intro j
  let p := x (finProdFinEquiv (i,j))
  refine ⟨(p.1.val : ℤ) - p.2.val, by rw [abs_le]; omega, ?_⟩
  change Tape.modQ (Tape.diff p) = _
  rw [Tape.residue,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

def tapes := Cslib.Probability.PMF.pi (α := fun _ : Fin 1536 => Tape.DrawPair)
  (fun _ => uniformOfFintype Tape.DrawPair)

theorem tapeLaw : tapes.map values = Tape.law := by
  unfold values tapes
  rw [← pi_map (α := fun _ : Fin 1536 => Tape.DrawPair) (fun _ => uniformOfFintype Tape.DrawPair) (fun _ x => Tape.modQ (Tape.diff x))]
  simp only [Tape.law,Tape.signed,PMF.map_comp,Function.comp_def]

abbrev Keys := Digit → Key
abbrev Rands := Digit → Jitter
abbrev Coins := Tapes × HeadCoins × Rands

def coins : PMF Coins := reveal tapes (fun _ => uniformOfFintype (HeadCoins × Rands))

theorem law : coins.map (fun x => values x.1) = Tape.law := by
  change coins.map (values ∘ Prod.fst) = _
  rw [← PMF.map_comp,coins,reveal_fst,tapeLaw]

def draw (A : Matrix) (offset : R × R) (keys : Keys) (w : Coins) : Head × (Digit → Raw) :=
  (head A offset (triples w.1) w.2.1,
    fun a => roundTail (product (triples w.1) (keys a)) (w.2.2 a))

variable {G D : Type} (order : G → Digit ≃ Option Other) (parity : Seed → Parity)
    (A : Matrix) (offset : R × R) (keys : Keys) (i : G) (j : Other)

def freshen (a : Digit) (w : Coins) (r : Jitter) : Coins :=
  (w.1,w.2.1,Function.update w.2.2 a r)

def replace (a : Digit) (k : Key) : Draw D G (Coins × Jitter) Head :=
  fun _ _ w => draw A offset (Function.update keys a k) (freshen a w.1 w.2)

def normal : Draw D G Coins Head := fun _ _ => draw A offset keys

variable (t : Kept D G)

/-- On the retained branch and the six sibling branches, changing the target
key, offset and rounding tape has no effect. -/
theorem same (k : Key) (x : Coins) (r : Jitter) :
    let a := (order i).symm (some j)
    siblings a (sample order parity (replace A offset keys a k) t i (x,r)).1 =
      siblings a (sample order parity (normal A offset keys) t i x).1 := by
  intro a
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [siblings,sample,replace,draw,freshen,normal]
  · funext b
    simp [sample,replace,normal,siblings,draw,freshen,b.property]
  · have ne : kept order i ≠ a := fun h => by
      have e := (order i).symm.injective h
      cases e
    simp [sample,replace,normal,siblings,draw,freshen,ne]

private theorem resample_aux {I T H R : Type} [Fintype I] [DecidableEq I]
    [Fintype R] [Nonempty R] [Fintype H] [Nonempty H] (tapes : PMF T) (a : I) :
    let coins := reveal tapes (fun _ => uniformOfFintype (H × (I → R)))
    let freshen := fun a (w : T × H × (I → R)) r =>
      (w.1,w.2.1,Function.update w.2.2 a r)
    (reveal coins (fun _ => uniformOfFintype R)).map
      (fun w => freshen a w.1 w.2) = coins := by
  intro coins freshen
  let f : Equiv.Perm ((H × (I → R)) × R) :=
    (show Function.Involutive (fun w : (H × (I → R)) × R =>
      ((w.1.1,Function.update w.1.2 a w.2), w.1.2 a)) by
        intro w
        simp [Function.update_idem]).toPerm
  have he := congrArg (fun p : PMF ((H × (I → R)) × R) => p.map Prod.fst)
    (uniformOfFintype_map_equiv f)
  rw [← uniformOfFintype_prod] at he
  simp only [PMF.map_comp,PMF.map_bind,Function.comp_def] at he
  unfold coins reveal
  simp only [PMF.map_bind,PMF.bind_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]
  apply congrArg (PMF.bind tapes)
  funext u
  have e := congrArg (fun p : PMF (H × (I → R)) => p.map (u,·)) he
  have const (z : T × H × (I → R)) :
      (uniformOfFintype R).map (fun _ => z) = PMF.pure z := by simp [PMF.map,Function.comp_def]
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,const] at e
  exact e

theorem resample (a : Digit) :
    (reveal coins (fun _ => uniformOfFintype Jitter)).map
      (fun w => freshen a w.1 w.2) = coins :=
  resample_aux (H := HeadCoins) (R := Jitter) tapes a

/-- One discarded seed under the ordinary sender draw. Only the key and
offset of this branch are averaged. The other seven branch inputs, including
the retained input, are arbitrary. -/
theorem one_head (good : ¬ Exceptional A) :
    let a := (order i).symm (some j)
    average (uniformOfFintype Key) (fun k =>
      GroupLaw.error (coins.map
        (sample order parity (normal A offset (Function.update keys a k)) t i)) j ^ 2)
      ≤ (2:ℝ)⁻¹ ^ 431 := by
  intro a
  let side := fun x : Coins => siblings a (sample order parity (normal A offset keys) t i x).1
  have eq (k : Key) :
      (reveal coins (fun _ => uniformOfFintype Jitter)).map
          (sample order parity (replace A offset keys a k) t i) =
      coins.map (sample order parity (normal A offset (Function.update keys a k)) t i) := by
    exact (PMF.map_comp _ _ _).symm.trans
      (congrArg (fun p => PMF.map (sample order parity
        (normal A offset (Function.update keys a k)) t i) p) (resample a))
  have h := marginal_square order parity (replace A offset keys a) t i j
    coins (fun x => values x.1) law side (same order parity A offset keys i j t)
    (fun x => product (triples x.1)) (by
      intro k x r
      simp [target,replace,draw,freshen,a]) (by
      intro x y ne hs
      exact on_collision A good offset _ _ (short x.1) (short y.1)
        (fun e => ne (recover e)) x.2.1 y.2.1 (congrArg Prod.fst hs))
  dsimp only at h
  simp only [eq] at h
  exact h

end QromOT.BatchOT.Grouped.Eight.Ring
