import EchoOT.BatchOT.Global.ReceiverWideFrame

/-! # Use one clean scratch with changing public wire lendings -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverWide

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq SessionRouting FourPort NativeSequence NativeEval Matrix
open scoped ComplexOrder Kronecker

variable {P : Params} {W Ref : Type} {a b : ℕ} [Wires W] [Fintype Ref] [DecidableEq Ref]

abbrev Outside {m n : ℕ} (e : Fin m ↪ Fin n) := {j : Fin n // ¬∃ i, e i = j}

abbrev pubPos (e : Fin (a+b) ↪ W) := e.trans (Wires.equiv (W := W)).toEmbedding
abbrev allPos (e : Fin (a+b) ↪ W) := position (placement (P := P) e)
abbrev callerPos (P : Params) (W : Type) [Wires W] := position (Function.Embedding.inl : W ↪ Register P W)

private theorem scratch_pos (e : Fin (a+b) ↪ W) (t : Scratch P) :
    allPos e (Wires.equiv (W := PhysicalRouting.Wires P a b) (.inl t)) =
      Wires.equiv (W := Register P W) (.inr t) := by
  simp [allPos,position,placement]

private theorem public_pos (e : Fin (a+b) ↪ W) (i : Fin (a+b)) :
    allPos (P := P) e (Wires.equiv (W := PhysicalRouting.Wires P a b) (.inr i)) =
      callerPos P W (pubPos e i) := by
  simp [allPos,callerPos,pubPos,position,placement]

private def outsideLend (e : Fin (a+b) ↪ W) : Outside (pubPos e) ↪ Outside (allPos (P := P) e) where
  toFun j := ⟨callerPos P W j.val, by
    rintro ⟨i,hi⟩
    obtain ⟨w,rfl⟩ := (Wires.equiv (W := PhysicalRouting.Wires P a b)).surjective i
    cases w with
    | inl t =>
      rw [scratch_pos] at hi
      change Wires.equiv (W := Register P W) (.inr t) =
        Wires.equiv (W := Register P W) (.inl (Wires.equiv.symm j.val)) at hi
      have hh := (Wires.equiv (W := Register P W)).injective hi
      cases hh
    | inr i =>
      rw [public_pos] at hi
      exact j.property ⟨i,(callerPos P W).injective hi⟩⟩
  inj' := fun _ _ h => Subtype.ext ((callerPos P W).injective (congrArg Subtype.val h))

/-- All scratch is included in a routed query. Its complement is exactly
the caller wires that were not lent by this particular query. -/
def outsideEquiv (e : Fin (a+b) ↪ W) : Outside (pubPos e) ≃ Outside (allPos (P := P) e) :=
  Equiv.ofBijective (outsideLend e) ⟨(outsideLend e).injective, by
    intro j
    obtain ⟨w,hw⟩ := (Wires.equiv (W := Register P W)).surjective j.val
    cases w with
    | inl x =>
      let i := Wires.equiv (W := W) x
      have hi : callerPos P W i = j.val := by simpa [i,callerPos,position] using hw
      refine ⟨⟨i,?_⟩,Subtype.ext hi⟩
      rintro ⟨t,ht⟩
      exact j.property ⟨Wires.equiv (W := PhysicalRouting.Wires P a b) (.inr t), by
        rw [public_pos,ht,hi]⟩
    | inr x =>
      exact (j.property ⟨Wires.equiv (W := PhysicalRouting.Wires P a b) (.inl x), by
        rw [scratch_pos,hw]⟩).elim⟩

private theorem outsideSymm_pos (e : Fin (a+b) ↪ W) (j : Outside (allPos (P := P) e)) :
    callerPos P W ((outsideEquiv (P := P) e).symm j).val = j.val :=
  congrArg Subtype.val ((outsideEquiv (P := P) e).apply_symm_apply j)

def callerEquiv (e : Fin (a+b) ↪ W) (Ref : Type) :
    Word (Wires.card W) × Ref ≃ Word (a+b) × (Extra (allPos (P := P) e) × Ref) :=
  (frameEquiv (pubPos e) Ref).trans (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.arrowCongr (outsideEquiv (P := P) e) (Equiv.refl _)) (Equiv.refl _)))

/-- Regroup the environment's current density without measuring which wires
were lent or discarding any of its unqueried wires. -/
def focus (e : Fin (a+b) ↪ W) (ρ : DeviceState (Wires.card W) Ref Unit) :
    DeviceState (a+b) (Extra (allPos (P := P) e) × Ref) Unit where
  density := ρ.density.submatrix (callerEquiv e Ref).symm (callerEquiv e Ref).symm
  isDensityMatrix := ⟨ρ.isDensityMatrix.posSemidef.submatrix _,
    ((callerEquiv e Ref).symm.sum_comp (fun p => ρ.density p p)).trans ρ.isDensityMatrix.trace_eq_one⟩
  serviceState := ρ.serviceState

private theorem density_frame_rect {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : γ ≃ α) (g : δ ≃ β) (M : Matrix α β ℂ) (D : Matrix β β ℂ) :
    densityConj (M.submatrix f g) (D.submatrix g g) = (densityConj M D).submatrix f f := by
  rw [densityConj_apply,densityConj_apply,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]

private def wholePos (P : Params) (W : Type) [Wires W] :
    Fin (PhysicalRouting.width P (Wires.card W) 0) ≃ Fin (Wires.card (Register P W)) :=
  Wires.equiv.symm.trans ((wholeLayout P W).trans Wires.equiv)

private def wholeIndex (P : Params) (W Ref : Type) [Wires W] :
    Word (Wires.card (Register P W)) × Ref ≃ Word (PhysicalRouting.width P (Wires.card W) 0) × Ref :=
  (Equiv.arrowCongr (wholePos P W).symm (Equiv.refl Bool)).prodCongr (Equiv.refl Ref)

omit [Fintype Ref] [DecidableEq Ref] in
private theorem whole_read (z : Word (Wires.card (Register P W)) × Ref) :
    CleanScratch.readPublic (wholeIndex P W Ref z) = (z.1 ∘ callerPos P W,z.2) := by
  apply Prod.ext
  · funext i
    change z.1 (wholePos P W (Wires.equiv (W := PhysicalRouting.Wires P (Wires.card W) 0) (.inr i))) =
      z.1 (callerPos P W i)
    simp [wholePos,wholeLayout,position]
  · rfl

omit [Fintype Ref] [DecidableEq Ref] in
private theorem local_read (e : Fin (a+b) ↪ W) (z : Word (Wires.card (Register P W)) × Ref) :
    CleanScratch.readPublic (frameEquiv (allPos (P := P) e) Ref z) =
      callerEquiv (P := P) e Ref (z.1 ∘ callerPos P W,z.2) := by
  apply Prod.ext
  · funext i
    change z.1 (allPos (P := P) e (Wires.equiv (W := PhysicalRouting.Wires P a b) (.inr i))) =
      z.1 (callerPos P W (pubPos e i))
    rw [public_pos]
  · apply Prod.ext
    · funext j
      change z.1 j.val = z.1 (callerPos P W ((outsideEquiv (P := P) e).symm j).val)
      rw [outsideSymm_pos]
    · rfl

omit [Fintype Ref] [DecidableEq Ref] in
private theorem scratch_read (e : Fin (a+b) ↪ W) (z : Word (Wires.card (Register P W)) × Ref)
    (h : HashPort) :
    PhysicalRouting.scratchWord h (PhysicalRouting.wireBasis (wholeIndex P W Ref z).1) =
      PhysicalRouting.scratchWord h (PhysicalRouting.wireBasis (frameEquiv (allPos (P := P) e) Ref z).1) := by
  funext i
  change z.1 (wholePos P W (Wires.equiv (W := PhysicalRouting.Wires P (Wires.card W) 0) (.inl ⟨h,i⟩))) =
    z.1 (allPos (P := P) e (Wires.equiv (W := PhysicalRouting.Wires P a b) (.inl ⟨h,i⟩)))
  rw [scratch_pos]
  simp [wholePos,wholeLayout]

omit [Fintype Ref] in
private theorem prepare_matrix (e : Fin (a+b) ↪ W) :
    (CleanScratch.encode P (Wires.card W) 0 Ref).submatrix (wholeIndex P W Ref) id =
      (CleanScratch.encode P a b (Extra (allPos (P := P) e) × Ref)).submatrix
        (frameEquiv (allPos (P := P) e) Ref) (callerEquiv (P := P) e Ref) := by
  apply Matrix.ext
  intro z p
  simp only [CleanScratch.encode,Matrix.submatrix_apply,MixedRouting.embedding, id_eq, whole_read, local_read]
  have hcond : PhysicalAction.clean (PhysicalRouting.wireBasis (wholeIndex P W Ref z).1) ↔
      PhysicalAction.clean (PhysicalRouting.wireBasis (frameEquiv (allPos (P := P) e) Ref z).1) := by
    unfold PhysicalAction.clean
    exact forall_congr' fun h => by rw [scratch_read e z h]
  refine if_congr (callerEquiv (P := P) e Ref).injective.eq_iff.symm ?_ rfl
  classical
  unfold PhysicalAction.scratchAmplitude
  by_cases hc : PhysicalAction.clean (PhysicalRouting.wireBasis (wholeIndex P W Ref z).1)
  · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcond.mpr h))]

set_option maxHeartbeats 1000000 in
/-- The same scratch preparation admits every legal public lending frame.
Thus the environment can change its lent wires between queries. -/
theorem prepare_focus (e : Fin (a+b) ↪ W) (ρ : DeviceState (Wires.card W) Ref Unit) :
    prepare (P := P) ρ = frame (allPos (P := P) e) (NativeBridge.prepareDevice P a b (focus e ρ)) := by
  apply DeviceState.ext
  · let f := frameEquiv (allPos (P := P) e) Ref
    let g := callerEquiv (P := P) e Ref
    let E := CleanScratch.encode P a b (Extra (allPos (P := P) e) × Ref)
    change (densityConj (CleanScratch.encode P (Wires.card W) 0 Ref) ρ.density).submatrix
      (wholeIndex P W Ref) (wholeIndex P W Ref) =
        (densityConj E (ρ.density.submatrix g.symm g.symm)).submatrix f f
    rw [← density_frame_rect (wholeIndex P W Ref) (Equiv.refl _), ← density_frame_rect f g]
    have h : (ρ.density.submatrix g.symm g.symm).submatrix g g = ρ.density := by
      ext x y
      simp [Matrix.submatrix_apply]
    rw [h]
    exact congrArg (fun E' => densityConj E' ρ.density) (prepare_matrix e)
  · rfl

set_option maxHeartbeats 1000000 in
theorem focus_evolve (e : Fin (a+b) ↪ W) (U : Gate (a+b))
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (focus (P := P) e ρ).evolve U = focus (P := P) e (ρ.evolve (place (pubPos e) U)) := by
  apply DeviceState.ext
  · let g := callerEquiv (P := P) e Ref
    change densityConj ((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix _ _ ℂ))
      (ρ.density.submatrix g.symm g.symm) =
      (densityConj ((place (pubPos e) U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ))
        ρ.density).submatrix g.symm g.symm
    rw [← density_frame_rect g.symm g.symm]
    apply congrArg (fun M => densityConj M (ρ.density.submatrix g.symm g.symm))
    apply Matrix.ext
    intro x y
    rw [Matrix.submatrix_apply,Matrix.kronecker_apply,Matrix.kronecker_apply,place_apply]
    have hx : (g.symm x).1 ∘ pubPos e = x.1 := congrArg Prod.fst (g.apply_symm_apply x)
    have hy : (g.symm y).1 ∘ pubPos e = y.1 := congrArg Prod.fst (g.apply_symm_apply y)
    rw [hx,hy]
    have hxout : (g (g.symm x)).2 = x.2 := congrArg Prod.snd (g.apply_symm_apply x)
    have hyout : (g (g.symm y)).2 = y.2 := congrArg Prod.snd (g.apply_symm_apply y)
    rw [Matrix.one_apply,Matrix.one_apply]
    have h : x.2 = y.2 ↔
        (∀ j, (¬∃ i, pubPos e i = j) → (g.symm x).1 j = (g.symm y).1 j) ∧
          (g.symm x).2 = (g.symm y).2 := by
      rw [← hxout,← hyout,Prod.mk.injEq]
      refine and_congr ?_ Iff.rfl
      change ((fun j => (g.symm x).1 ((outsideEquiv (P := P) e).symm j).val) =
        (fun j => (g.symm y).1 ((outsideEquiv (P := P) e).symm j).val)) ↔ _
      rw [funext_iff, (outsideEquiv (P := P) e).symm.forall_congr_left]
      simp only [Equiv.apply_symm_apply,Subtype.forall]
    simp only [h]
    split_ifs <;> simp_all
  · rfl
private def wholeEncode (P : Params) (W Ref : Type) [Wires W] [DecidableEq Ref] :
    Matrix (Word (Wires.card (Register P W)) × Ref) (Word (Wires.card W) × Ref) ℂ :=
  (CleanScratch.encode P (Wires.card W) 0 Ref).submatrix (wholeIndex P W Ref) id

omit [Fintype Ref] in
private theorem wholeEncode_apply (y : Word (Wires.card (Register P W)) × Ref)
    (x : Word (Wires.card W) × Ref) :
    wholeEncode P W Ref y x = if (y.1 ∘ callerPos P W,y.2) = x then
      PhysicalAction.scratchAmplitude (PhysicalRouting.wireBasis (wholeIndex P W Ref y).1) else 0 := by
  simp only [wholeEncode,CleanScratch.encode,Matrix.submatrix_apply,MixedRouting.embedding,id_eq,whole_read]

private theorem wholeEncode_iso : (wholeEncode P W Ref)ᴴ * wholeEncode P W Ref = 1 := by
  unfold wholeEncode
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,CleanScratch.encode_isometry]
  rfl

private theorem prepare_density (ρ : DeviceState (Wires.card W) Ref Unit) :
    (prepare (P := P) ρ).density = densityConj (wholeEncode P W Ref) ρ.density :=
  (density_frame_rect (wholeIndex P W Ref) (Equiv.refl _) _ _).symm

private theorem branch_prepare {k : ℕ} (w : Fin k ↪ Fin (Wires.card W)) (u : Word k)
    (D : Matrix (Word (Wires.card W) × Ref) (Word (Wires.card W) × Ref) ℂ) :
    densityConj (wholeEncode P W Ref) (classicalDensityBranch (fun x => x.1 ∘ w) u D) =
      classicalDensityBranch (fun x => x.1 ∘ (w.trans (callerPos P W))) u
        (densityConj (wholeEncode P W Ref) D) := by
  unfold classicalDensityBranch
  rw [← densityConj_mul, ← densityConj_mul]
  suffices h : wholeEncode P W Ref * outcomeProjection (fun x : Word (Wires.card W) × Ref => x.1 ∘ w) u =
      outcomeProjection (fun x : Word (Wires.card (Register P W)) × Ref =>
        x.1 ∘ (w.trans (callerPos P W))) u * wholeEncode P W Ref by
    exact congrArg (fun A => densityConj A D) h
  rw [outcomeProjection_eq_diagonal,outcomeProjection_eq_diagonal]
  ext y x
  erw [mul_diagonal,diagonal_mul]
  change wholeEncode P W Ref y x * (if x.1 ∘ w = u then 1 else 0) =
    (if y.1 ∘ (w.trans (callerPos P W)) = u then 1 else 0) * wholeEncode P W Ref y x
  by_cases h : (y.1 ∘ callerPos P W,y.2) = x
  · subst x
    exact mul_comm _ _
  · simp [wholeEncode_apply,h]

private theorem trace_prepare
    (D : Matrix (Word (Wires.card W) × Ref) (Word (Wires.card W) × Ref) ℂ) :
    (densityConj (wholeEncode P W Ref) D).trace = D.trace := by
  rw [densityConj_apply,Matrix.trace_mul_comm, ← Matrix.mul_assoc, wholeEncode_iso, Matrix.one_mul]

private theorem normalize_prepare
    (D : Matrix (Word (Wires.card W) × Ref) (Word (Wires.card W) × Ref) ℂ) :
    densityConj (wholeEncode P W Ref) (normalizeDensity D) =
      normalizeDensity (densityConj (wholeEncode P W Ref) D) := by
  rw [normalizeDensity_apply,normalizeDensity_apply,trace_prepare]
  exact (densityConj (wholeEncode P W Ref)).map_smul_of_tower _ _

set_option maxHeartbeats 1000000 in
/-- Arbitrary measurements on caller wires commute with adjoining the routing
scratch, including the full conditional state of the caller and reference. -/
theorem prepare_measure {k : ℕ} (w : Fin k ↪ Fin (Wires.card W))
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (ρ.measure (fun x => x ∘ w)).map (fun (u,r) => (u,prepare (P := P) r)) =
      (prepare (P := P) ρ).measure (fun x => x ∘ (w.trans (callerPos P W))) := by
  let read := fun x : Word (Wires.card W) => x ∘ w
  let read' := fun x : Word (Wires.card (Register P W)) => x ∘ (w.trans (callerPos P W))
  have hl := DeviceState.measure_bind read ρ (fun u r => PMF.pure (u, prepare (P := P) r))
  have hr := DeviceState.measure_bind read' (prepare (P := P) ρ) (fun u r => PMF.pure (u,r))
  refine hl.trans (?_ : _ = _) |>.trans (hr.symm.trans (PMF.bind_pure _))
  let f := fun x : Word (Wires.card W) × Ref => x.1 ∘ w
  let g := fun x : Word (Wires.card (Register P W)) × Ref => x.1 ∘ (w.trans (callerPos P W))
  let p := (POVM.basis.measureDensity ρ.density ρ.isDensityMatrix).map f
  let q := (POVM.basis.measureDensity (prepare (P := P) ρ).density
    (prepare (P := P) ρ).isDensityMatrix).map g
  have hpq : p = q := by
    ext u
    unfold p q
    rw [map_measureDensity_basis_apply,map_measureDensity_basis_apply,prepare_density]
    change _ = ENNReal.ofReal (classicalDensityBranch g u (densityConj (wholeEncode P W Ref) ρ.density)).trace.re
    rw [← branch_prepare,trace_prepare]
  refine (show ∀ {p q : PMF (Word k)} (e : p = q)
      {f : ∀ u ∈ p.support, PMF (Word k × DeviceState (Wires.card (Register P W)) Ref Unit)}
      {g : ∀ u ∈ q.support, PMF (Word k × DeviceState (Wires.card (Register P W)) Ref Unit)},
      (∀ u hu hv, f u hu = g u hv) → p.bindOnSupport f = q.bindOnSupport g from ?_) hpq ?_
  · intro p q e f g h
    subst q
    exact congrArg p.bindOnSupport (funext fun u => funext fun hu => h u hu hu)
  · intro u hu hv
    apply congrArg (fun s => PMF.pure (u,s))
    apply DeviceState.ext
    · rw [prepare_density]
      exact (normalize_prepare _).trans (congrArg normalizeDensity (branch_prepare w u ρ.density))
    · rfl
private def scratchAmp (z : Word (Wires.card (Register P W)) × Ref) : ℂ :=
  PhysicalAction.scratchAmplitude (PhysicalRouting.wireBasis (wholeIndex P W Ref z).1)

private theorem scratchComplement (t : Scratch P) :
    ¬∃ i, callerPos P W i = Wires.equiv (W := Register P W) (.inr t) := by
  rintro ⟨i,hi⟩
  change Wires.equiv (W := Register P W) (.inl (Wires.equiv.symm i)) = _ at hi
  have h := (Wires.equiv (W := Register P W)).injective hi
  cases h

omit [Fintype Ref] [DecidableEq Ref] in
private theorem amp_frame (u v : Word (Wires.card W))
    (r : Extra (callerPos P W) × Ref) :
    scratchAmp ((frameEquiv (callerPos P W) Ref).symm (u,r)) =
      scratchAmp ((frameEquiv (callerPos P W) Ref).symm (v,r)) := by
  let g := frameEquiv (callerPos P W) Ref
  have h (t : Scratch P) : (g.symm (u,r)).1 (Wires.equiv (W := Register P W) (.inr t)) =
      (g.symm (v,r)).1 (Wires.equiv (W := Register P W) (.inr t)) := by
    let j : Outside (callerPos P W) := ⟨_,scratchComplement t⟩
    have hu := congrArg (fun x => x.2.1 j) (g.apply_symm_apply (u,r))
    have hv := congrArg (fun x => x.2.1 j) (g.apply_symm_apply (v,r))
    exact hu.trans hv.symm
  have hclean : PhysicalAction.clean (PhysicalRouting.wireBasis (wholeIndex P W Ref (g.symm (u,r))).1) ↔
      PhysicalAction.clean (PhysicalRouting.wireBasis (wholeIndex P W Ref (g.symm (v,r))).1) := by
    unfold PhysicalAction.clean
    apply forall_congr'
    intro p
    have he : PhysicalRouting.scratchWord p (PhysicalRouting.wireBasis (wholeIndex P W Ref (g.symm (u,r))).1) =
        PhysicalRouting.scratchWord p (PhysicalRouting.wireBasis (wholeIndex P W Ref (g.symm (v,r))).1) := by
      funext i
      change (g.symm (u,r)).1 (wholePos P W (Wires.equiv (W := PhysicalRouting.Wires P (Wires.card W) 0) (.inl ⟨p,i⟩))) =
        (g.symm (v,r)).1 (wholePos P W (Wires.equiv (W := PhysicalRouting.Wires P (Wires.card W) 0) (.inl ⟨p,i⟩)))
      simpa [wholePos,wholeLayout] using h ⟨p,i⟩
    rw [he]
  classical
  unfold scratchAmp PhysicalAction.scratchAmplitude
  by_cases hc : PhysicalAction.clean (PhysicalRouting.wireBasis (wholeIndex P W Ref (g.symm (u,r))).1)
  · rw [ite_eq_left hc,ite_eq_left (hclean.mp hc)]
  · rw [ite_eq_right hc,ite_eq_right (fun hp => hc (hclean.mpr hp))]

private def scratchEncode (P : Params) (W Ref : Type) [Wires W] [DecidableEq Ref] :
    Matrix (Extra (callerPos P W) × Ref) Ref ℂ :=
  fun y x => if y.2 = x then scratchAmp ((frameEquiv (callerPos P W) Ref).symm (0,y)) else 0

set_option maxHeartbeats 1000000 in
omit [Fintype Ref] in
private theorem wholeEncode_tensor : (wholeEncode P W Ref).submatrix
    (frameEquiv (callerPos P W) Ref).symm id =
    (1 : Matrix (Word (Wires.card W)) (Word (Wires.card W)) ℂ) ⊗ₖ scratchEncode P W Ref := by
  apply Matrix.ext
  rintro ⟨u,r⟩ ⟨v,s⟩
  let g := frameEquiv (callerPos P W) Ref
  have hu : (g.symm (u,r)).1 ∘ callerPos P W = u :=
    congrArg Prod.fst (g.apply_symm_apply (u,r))
  have hr : (g.symm (u,r)).2 = r.2 :=
    congrArg (fun z => z.2.2) (g.apply_symm_apply (u,r))
  rw [Matrix.submatrix_apply,id_eq,wholeEncode_apply,hu,hr,Matrix.kronecker_apply,Matrix.one_apply]
  change (if (u,r.2) = (v,s) then scratchAmp (g.symm (u,r)) else 0) =
    (if u = v then 1 else 0) * scratchEncode P W Ref r s
  rw [amp_frame u 0 r]
  unfold scratchEncode
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

set_option maxHeartbeats 1000000 in
private theorem gate_prepare {k : ℕ} (w : Fin k ↪ Fin (Wires.card W)) (U : Gate k)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (prepare (P := P) ρ).evolve (place (w.trans (callerPos P W)) U) =
      prepare (P := P) (ρ.evolve (place w U)) := by
  apply DeviceState.ext
  · rw [DeviceState.evolve_density,prepare_density,prepare_density,DeviceState.evolve_density,
      ← densityConj_mul,← densityConj_mul,place_nested]
    apply congrArg (fun M => densityConj M ρ.density)
    let g := frameEquiv (callerPos P W) Ref
    apply (show Function.Injective (fun M : Matrix _ _ ℂ => M.submatrix g.symm id) from ?_)
    · rw [frame_gate]
      change (((((place w U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix (Extra (callerPos P W) × Ref) (Extra (callerPos P W) × Ref) ℂ))).submatrix g g *
        wholeEncode P W Ref).submatrix g.symm id) = _
      dsimp only
      rw [← Matrix.submatrix_mul_equiv _ _ g.symm g.symm id,
        ← Matrix.submatrix_mul_equiv _ _ g.symm (Equiv.refl (Word (Wires.card W) × Ref)) id]
      have hc : (((place w U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix (Extra (callerPos P W) × Ref) (Extra (callerPos P W) × Ref) ℂ)).submatrix g g).submatrix g.symm g.symm =
          ((place w U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix _ _ ℂ)) := by
        ext x y
        simp [Matrix.submatrix_apply]
      simp only [Equiv.coe_refl,Matrix.submatrix_id_id]
      rw [hc,wholeEncode_tensor,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
      simp only [Matrix.mul_one,Matrix.one_mul]
    · intro M N H
      ext x y
      simpa [Matrix.submatrix_apply] using congrArg (fun K : Matrix _ _ ℂ => K (g x) y) H
  · rfl

/-- All native caller-device commands commute with adjoining the scratch. -/
theorem closedHandler_prepare (op : QOp W) (ρ : DeviceState (Wires.card W) Ref Unit) :
    (closedHandler W (.inl op) ρ).map (fun (r,σ) => (r,prepare (P := P) σ)) =
      closedHandler (Register P W) (.inl (op.map Function.Embedding.inl)) (prepare (P := P) ρ) := by
  obtain ⟨k,w,a⟩ := op
  have hw : (w.trans (Function.Embedding.inl : W ↪ Register P W)).trans Wires.equiv.toEmbedding =
      (w.trans Wires.equiv.toEmbedding).trans (callerPos P W) := by
    ext i
    simp [callerPos,position]
  cases a with
  | unitary U =>
    erw [closedHandler_unitary,closedHandler_unitary,PMF.pure_map,hw]
    exact congrArg (fun r => PMF.pure ((),r)) (gate_prepare _ U ρ).symm
  | measure =>
    erw [closedHandler_measure,closedHandler_measure,hw]
    exact prepare_measure _ ρ
variable {Sid : Type} [DecidableEq Sid]

/-- Wide public evaluation on the caller's currently lent wires agrees
with the physical routed program. The spectator and prepared scratch are
retained in the output state. -/
theorem prepared_bank (L : Layout P Sid a b) (sid : Sid) (base now : Programmable.State P Sid)
    (native : FS.State P) (target : FixedTables.ofState native = now.tables sid)
    (foreign : ∀ s, s ≠ sid → now.tables s = base.tables s)
    (e : Fin (a+b) ↪ W) (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (Register P W))
      (ProbOracleComp.simulate (wireMap (placement e))
        (resolved (PhysicalRouting.routing L sid (Programmable.answer L base)) native order))
      (prepare (P := P) ρ) =
    PMF.pure (List.replicate 4 none,
      prepare (P := P) (ρ.evolve (place (pubPos e) (xorGate (Programmable.answer L now))))) := by
  rw [prepare_focus e ρ,framed_bank L sid base now native target foreign]
  rw [prepare_focus e (ρ.evolve _),focus_evolve]
/-- The actual real local FS network interprets a compiled wide query on
the same caller density and preserves its complete network state. -/
theorem prepared_protocol (L : Layout P Sid a b) (sid : Sid) (base now : Programmable.State P Sid)
    (C : Finset (Fin 2)) (init : ProbComp (FS.State P))
    (native : FS.State P) (target : FixedTables.ofState native = now.tables sid)
    (foreign : ∀ s, s ≠ sid → now.tables s = base.tables s)
    (e : Fin (a+b) ↪ W) (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (Register P W))
      (ProbOracleComp.simulate (wireMap (placement e))
        ((realMachine C init).runFrom (run (PhysicalRouting.routing L sid (Programmable.answer L base)) order) native))
      (prepare (P := P) ρ) =
    PMF.pure ((List.replicate 4 none,native),
      prepare (P := P) (ρ.evolve (place (pubPos e) (xorGate (Programmable.answer L now))))) := by
  rw [prepare_focus e ρ,framed_protocol,scheduledGate_eq_xorGate,answer_factor L sid base now native target foreign]
  rw [prepare_focus e (ρ.evolve _),focus_evolve]
end EchoOT.BatchOT.Global.ReceiverWide
