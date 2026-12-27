import QromOT.Global.Oracle.FourPortQuery
import QromOT.Global.Oracle.NativeSequence
import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryHybrid

/-! # Physical wiring of the atomic four-port query -/
noncomputable section
namespace QromOT.BatchOT.Global.PhysicalRouting
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq SessionRouting FourPort NativeSequence

variable {P : Params} {a b : ℕ} {Sid : Type} [DecidableEq Sid]

/-- Each hash port has disjoint address and answer scratch, and the public query is separate. -/
abbrev Wires (P : Params) (a b : ℕ) :=
  (Σ h : HashPort, Fin (h.inputBits P + h.outputBits P)) ⊕ Fin (a+b)

instance : Quantum.Wires (Wires P a b) := ⟨_, Fintype.equivFin _⟩

abbrev Basis (P : Params) (a b : ℕ) := Wires P a b → Bool

def publicEmbedding : Fin (a+b) ↪ Wires P a b := Function.Embedding.inr

def scratchEmbedding (h : HashPort) : Fin (h.inputBits P + h.outputBits P) ↪ Wires P a b :=
  ⟨fun i => .inl ⟨h,i⟩, by intro i j e; cases e; rfl⟩

def publicWord (z : Basis P a b) : Word (a+b) := z ∘ publicEmbedding

def scratchWord (h : HashPort) (z : Basis P a b) : Word (h.inputBits P + h.outputBits P) :=
  z ∘ scratchEmbedding h

def replacePublic (v : Word (a+b)) (z : Basis P a b) : Basis P a b :=
  Sum.elim (z ∘ Sum.inl) v

def replaceScratch (h : HashPort) (u : Word (h.inputBits P + h.outputBits P))
    (z : Basis P a b) : Basis P a b
  | .inl ⟨k,i⟩ => if e : k = h then u (e ▸ i) else z (.inl ⟨k,i⟩)
  | .inr i => z (.inr i)

@[simp] theorem publicWord_replacePublic (v : Word (a+b)) (z : Basis P a b) :
    publicWord (replacePublic v z) = v := rfl

@[simp] theorem scratchWord_replacePublic (h : HashPort) (v : Word (a+b)) (z : Basis P a b) :
    scratchWord h (replacePublic v z) = scratchWord h z := rfl

@[simp] theorem publicWord_replaceScratch (h : HashPort) (u : Word (h.inputBits P + h.outputBits P))
    (z : Basis P a b) : publicWord (replaceScratch h u z) = publicWord z := rfl

@[simp] theorem scratchWord_replaceScratch (h : HashPort) (u : Word (h.inputBits P + h.outputBits P))
    (z : Basis P a b) : scratchWord h (replaceScratch h u z) = u := by
  funext i
  change replaceScratch h u z (.inl ⟨h,i⟩) = u i
  simp [replaceScratch]

theorem scratchWord_replaceScratch_other {h k : HashPort} (e : k ≠ h)
    (u : Word (h.inputBits P + h.outputBits P)) (z : Basis P a b) :
    scratchWord k (replaceScratch h u z) = scratchWord k z := by
  funext i
  change replaceScratch h u z (.inl ⟨k,i⟩) = z (.inl ⟨k,i⟩)
  simp [replaceScratch, e]

theorem basis_ext {x y : Basis P a b} (pub : publicWord x = publicWord y)
    (scratch : ∀ h, scratchWord h x = scratchWord h y) : x = y := by
  funext w
  rcases w with ⟨h,i⟩ | i
  · exact congrFun (scratch h) i
  · exact congrFun pub i

omit [DecidableEq Sid] in
def joinAnswer (L : Layout P Sid a b) (h : HashPort)
    (u : Word (h.outputBits P)) (v : Word (L.extra h)) : Word b :=
  Fin.append u v ∘ (L.wires h).symm

omit [DecidableEq Sid] in
def publicSlice (L : Layout P Sid a b) (h : HashPort) (z : Basis P a b) :=
  xorOutput (publicWord z) ∘ L.wires h

omit [DecidableEq Sid] in
@[simp] theorem joinAnswer_xor (L : Layout P Sid a b) (h : HashPort) (z : Basis P a b) :
    joinAnswer L h (xorInput (publicSlice L h z)) (xorOutput (publicSlice L h z)) =
      xorOutput (publicWord z) := by
  rw [joinAnswer, append_xorInput_xorOutput]
  funext i
  simp [publicSlice]

omit [DecidableEq Sid] in
@[simp] theorem joinAnswer_comp (L : Layout P Sid a b) (h : HashPort)
    (u : Word (h.outputBits P)) (v : Word (L.extra h)) :
    joinAnswer L h u v ∘ L.wires h = Fin.append u v := by
  funext i
  simp [joinAnswer]

def switchPair (L : Layout P Sid a b) (s : Sid) (h : HashPort) (z : Basis P a b) :=
  wiring (fun x => decide (L.decode x = some (s,h))) (L.address h)
    (scratchWord h z, Fin.append (xorInput (publicWord z)) (xorInput (publicSlice L h z)))

def switchBasis (L : Layout P Sid a b) (s : Sid) (h : HashPort) (z : Basis P a b) : Basis P a b :=
  let pair := switchPair L s h z
  replaceScratch h pair.1 (replacePublic (Fin.append (xorInput pair.2)
    (joinAnswer L h (xorOutput pair.2) (xorOutput (publicSlice L h z)))) z)

@[simp] theorem scratchWord_switchBasis (L : Layout P Sid a b) (s : Sid) (h : HashPort)
    (z : Basis P a b) : scratchWord h (switchBasis L s h z) = (switchPair L s h z).1 := by
  simp [switchBasis]

@[simp] theorem publicWord_switchBasis (L : Layout P Sid a b) (s : Sid) (h : HashPort)
    (z : Basis P a b) : publicWord (switchBasis L s h z) = Fin.append (xorInput (switchPair L s h z).2)
      (joinAnswer L h (xorOutput (switchPair L s h z).2) (xorOutput (publicSlice L h z))) := by
  simp [switchBasis]

private theorem switchPair_switchBasis (L : Layout P Sid a b) (s : Sid) (h : HashPort)
    (z : Basis P a b) : switchPair L s h (switchBasis L s h z) =
      (scratchWord h z, Fin.append (xorInput (publicWord z)) (xorInput (publicSlice L h z))) := by
  have hslice : publicSlice L h (switchBasis L s h z) =
      Fin.append (xorOutput (switchPair L s h z).2) (xorOutput (publicSlice L h z)) := by
    simp [publicSlice]
  have e : switchPair L s h (switchBasis L s h z) =
      wiring (fun x => decide (L.decode x = some (s,h))) (L.address h) (switchPair L s h z) := by
    conv_lhs => unfold switchPair
    simp only [scratchWord_switchBasis, publicWord_switchBasis, xorInput_append, hslice,
      append_xorInput_xorOutput, Prod.eta]
  rw [e]
  unfold switchPair
  by_cases huse : L.decode (xorInput (publicWord z)) = some (s,h) <;>
    simp [wiring, huse]

theorem switchBasis_involutive (L : Layout P Sid a b) (s : Sid) (h : HashPort) :
    Function.Involutive (switchBasis L s h) := by
  intro z
  apply basis_ext
  · have hslice : xorOutput (publicSlice L h (switchBasis L s h z)) = xorOutput (publicSlice L h z) := by
      simp [publicSlice]
    simp only [publicWord_switchBasis, switchPair_switchBasis, xorInput_append, xorOutput_append,
      hslice, joinAnswer_xor, append_xorInput_xorOutput]
  · intro k
    by_cases e : k = h
    · subst k
      simp [switchPair_switchBasis]
    · simp [switchBasis, scratchWord_replaceScratch_other e]

def nativeBasis (st : FS.State P) (h : HashPort) (z : Basis P a b) : Basis P a b :=
  replaceScratch h (xorMap (h.answer P st) (scratchWord h z)) z

def foreignAnswer (L : Layout P Sid a b) (s : Sid) (foreign : Word a → Word b) (x : Word a) : Word b :=
  if (L.decode x).any (fun p => decide (p.1 ≠ s)) then foreign x else 0

def foreignBasis (L : Layout P Sid a b) (s : Sid) (foreign : Word a → Word b) (z : Basis P a b) :=
  replacePublic (xorMap (foreignAnswer L s foreign) (publicWord z)) z

abbrev width (P : Params) (a b : ℕ) := Quantum.Wires.card (Wires P a b)

def wireBasis (z : Word (width P a b)) : Basis P a b := z ∘ Quantum.Wires.equiv

def numberBasis (z : Basis P a b) : Word (width P a b) := z ∘ Quantum.Wires.equiv.symm

@[simp] theorem wireBasis_numberBasis (z : Basis P a b) : wireBasis (numberBasis z) = z := by
  funext i
  simp [wireBasis, numberBasis]

@[simp] theorem numberBasis_wireBasis (z : Word (width P a b)) : numberBasis (wireBasis z) = z := by
  funext i
  simp [wireBasis, numberBasis]

private def numberedSwitch (L : Layout P Sid a b) (s : Sid) (h : HashPort) :
    Word (width P a b) → Word (width P a b) := numberBasis ∘ switchBasis L s h ∘ wireBasis

private theorem numberedSwitch_involutive (L : Layout P Sid a b) (s : Sid) (h : HashPort) :
    Function.Involutive (numberedSwitch L s h) := by
  intro z
  simp only [numberedSwitch, Function.comp_apply, wireBasis_numberBasis,
    switchBasis_involutive L s h _, numberBasis_wireBasis]

def switchGate (L : Layout P Sid a b) (s : Sid) (h : HashPort) : Unitary (Wires P a b) :=
  ⟨width P a b, Quantum.Wires.equiv.symm.toEmbedding,
    Gate.ofInvolutive (numberedSwitch L s h) (numberedSwitch_involutive L s h)⟩

def lend : (h : HashPort) → FS.lend P (h.command P) ↪ Wires P a b
  | .main => scratchEmbedding .main
  | .bind => scratchEmbedding .bind
  | .first => scratchEmbedding .first
  | .challenge => scratchEmbedding .challenge

/-- The same table-independent permutation is run before and after the native call. -/
def routing (L : Layout P Sid a b) (s : Sid) (foreign : Word a → Word b) : Routing P (Wires P a b) :=
  ⟨lend, switchGate L s, switchGate L s, ⟨a+b, publicEmbedding, xorGate (foreignAnswer L s foreign)⟩⟩

open OracleHistory Matrix

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

private theorem placed_involutive_coord {V : Type} [Quantum.Wires V] {k : ℕ}
    (w : Fin k ↪ V) (f : (Fin k → Bool) → Fin k → Bool) (hf : Function.Involutive f)
    (φ : EuclideanSpace ℂ (ClosedDev V Ref)) (x y : Fin (Quantum.Wires.card V) → Bool)
    (r : Ref)
    (on : y ∘ (w.trans Quantum.Wires.equiv.toEmbedding) =
      f (x ∘ (w.trans Quantum.Wires.equiv.toEmbedding)))
    (off : ∀ j, (¬∃ i, (w.trans Quantum.Wires.equiv.toEmbedding) i = j) → y j = x j) :
    ((placedGate Ref w (Gate.ofInvolutive f hf)).toEuclideanLin φ).ofLp (x, r) =
      φ.ofLp (y, r) := by
  let e := w.trans Quantum.Wires.equiv.toEmbedding
  have row (z : ClosedDev V Ref) :
      placedGate Ref w (Gate.ofInvolutive f hf) (x, r) z = if z = (y, r) then 1 else 0 := by
    obtain ⟨z, r'⟩ := z
    rw [placedGate, kronecker_apply, place_apply, Gate.ofInvolutive, Gate.ofPerm_apply,
      Function.Involutive.coe_toPerm, Matrix.one_apply]
    by_cases h : (z, r') = (y, r)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [ite_eq_left (fun j hj => (off j hj).symm), on, hf]
      simp
    · rw [ite_eq_right h]
      split_ifs with hout hin hr
      · exfalso
        apply h
        refine Prod.ext (funext fun j => ?_) hr.symm
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj
          exact congrFun (on.trans ((congrArg f hin).trans (hf _))).symm i
        · exact (hout j hj).symm.trans (off j hj).symm
      all_goals simp
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct]
  simp only [row, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem placed_involutive_apply (op : Unitary (Wires P a b))
    (f : Word op.arity → Word op.arity) (hf : Function.Involutive f)
    (hop : op.gate = Gate.ofInvolutive f hf)
    (φ : EuclideanSpace ℂ (ClosedDev (Wires P a b) Ref)) (x y : Basis P a b) (r : Ref)
    (on : y ∘ op.wires = f (x ∘ op.wires))
    (off : ∀ j, (¬∃ i, op.wires i = j) → y j = x j) :
    ((placedGate Ref op.wires op.gate).toEuclideanLin φ).ofLp (numberBasis x,r) =
      φ.ofLp (numberBasis y,r) := by
  rw [hop]
  apply placed_involutive_coord op.wires f hf φ (numberBasis x) (numberBasis y) r
  · have hcomp (u : Basis P a b) :
        numberBasis u ∘ (op.wires.trans Quantum.Wires.equiv.toEmbedding) = u ∘ op.wires := by
      funext i
      change u (Quantum.Wires.equiv.symm (Quantum.Wires.equiv (op.wires i))) = u (op.wires i)
      simp
    rw [hcomp, hcomp, on]
  · intro j hj
    apply off
    rintro ⟨i, hi⟩
    apply hj
    refine ⟨i, ?_⟩
    change Quantum.Wires.equiv (op.wires i) = j
    rw [hi, Equiv.apply_symm_apply]

theorem switchGate_apply (L : Layout P Sid a b) (s : Sid) (h : HashPort)
    (φ : EuclideanSpace ℂ (ClosedDev (Wires P a b) Ref)) (x : Basis P a b) (r : Ref) :
    ((placedGate Ref (switchGate L s h).wires (switchGate L s h).gate).toEuclideanLin φ).ofLp
      (numberBasis x,r) = φ.ofLp (numberBasis (switchBasis L s h x),r) := by
  refine placed_involutive_apply (switchGate L s h) _ (numberedSwitch_involutive L s h) rfl φ x _ r ?_ ?_
  · change numberBasis (switchBasis L s h x) = numberedSwitch L s h (numberBasis x)
    simp [numberedSwitch, Function.comp_def]
  · intro j hj
    exact (hj ⟨Quantum.Wires.equiv j, Quantum.Wires.equiv.symm_apply_apply j⟩).elim

theorem nativeOp_wires_eq (L : Layout P Sid a b) (s : Sid) (foreign : Word a → Word b)
    (st : FS.State P) (h : HashPort) :
    (nativeOp (routing L s foreign) st h).wires = scratchEmbedding h := by
  cases h <;> rfl

theorem nativeOp_apply (L : Layout P Sid a b) (s : Sid) (foreign : Word a → Word b)
    (st : FS.State P) (h : HashPort)
    (φ : EuclideanSpace ℂ (ClosedDev (Wires P a b) Ref)) (x : Basis P a b) (r : Ref) :
    ((placedGate Ref (nativeOp (routing L s foreign) st h).wires
        (nativeOp (routing L s foreign) st h).gate).toEuclideanLin φ).ofLp (numberBasis x,r) =
      φ.ofLp (numberBasis (nativeBasis st h x),r) := by
  refine placed_involutive_apply (nativeOp (routing L s foreign) st h) _
    (xorMap_involutive (h.answer P st)) rfl φ x _ r ?_ ?_
  · rw [nativeOp_wires_eq]
    change scratchWord h (nativeBasis st h x) = xorMap (h.answer P st) (scratchWord h x)
    simp [nativeBasis]
  · rw [nativeOp_wires_eq]
    rintro (⟨k,i⟩ | i) hj
    · have hk : k ≠ h := by
        rintro rfl
        exact hj ⟨i,rfl⟩
      exact congrFun (scratchWord_replaceScratch_other hk _ x) i
    · rfl

theorem foreignGate_apply (L : Layout P Sid a b) (s : Sid) (foreign : Word a → Word b)
    (φ : EuclideanSpace ℂ (ClosedDev (Wires P a b) Ref)) (x : Basis P a b) (r : Ref) :
    ((placedGate Ref (routing L s foreign).foreign.wires
        (routing L s foreign).foreign.gate).toEuclideanLin φ).ofLp (numberBasis x,r) =
      φ.ofLp (numberBasis (foreignBasis L s foreign x),r) := by
  refine placed_involutive_apply (routing L s foreign).foreign _
    (xorMap_involutive (foreignAnswer L s foreign)) rfl φ x _ r ?_ ?_
  · change publicWord (foreignBasis L s foreign x) = xorMap (foreignAnswer L s foreign) (publicWord x)
    rfl
  · rintro (i | i) hj
    · rfl
    · exact (hj ⟨i,rfl⟩).elim

theorem switchGate_mulVec (L : Layout P Sid a b) (s : Sid) (h : HashPort)
    (ψ : ClosedDev (Wires P a b) Ref → ℂ) (x : Basis P a b) (r : Ref) :
    (placedGate Ref (switchGate L s h).wires (switchGate L s h).gate *ᵥ ψ) (numberBasis x,r) =
      ψ (numberBasis (switchBasis L s h x),r) := by
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp] using
    switchGate_apply L s h (WithLp.toLp 2 ψ) x r

theorem nativeOp_mulVec (L : Layout P Sid a b) (s : Sid) (foreign : Word a → Word b)
    (st : FS.State P) (h : HashPort) (ψ : ClosedDev (Wires P a b) Ref → ℂ) (x : Basis P a b) (r : Ref) :
    (placedGate Ref (nativeOp (routing L s foreign) st h).wires
        (nativeOp (routing L s foreign) st h).gate *ᵥ ψ) (numberBasis x,r) =
      ψ (numberBasis (nativeBasis st h x),r) := by
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp] using
    nativeOp_apply L s foreign st h (WithLp.toLp 2 ψ) x r

theorem foreignGate_mulVec (L : Layout P Sid a b) (s : Sid) (foreign : Word a → Word b)
    (ψ : ClosedDev (Wires P a b) Ref → ℂ) (x : Basis P a b) (r : Ref) :
    (placedGate Ref (routing L s foreign).foreign.wires (routing L s foreign).foreign.gate *ᵥ ψ)
        (numberBasis x,r) = ψ (numberBasis (foreignBasis L s foreign x),r) := by
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp] using
    foreignGate_apply L s foreign (WithLp.toLp 2 ψ) x r

/-- The actual three placed operations have the expected conjugated XOR action
on any joint input, including when routing scratch is already populated. -/
theorem nativeTriple_mulVec (L : Layout P Sid a b) (s : Sid) (foreign : Word a → Word b)
    (st : FS.State P) (h : HashPort) (ψ : ClosedDev (Wires P a b) Ref → ℂ)
    (x : Basis P a b) (r : Ref) :
    let R := routing L s foreign
    let u := R.enter h
    let q := nativeOp R st h
    let v := R.leave h
    (placedGate Ref v.wires v.gate *ᵥ (placedGate Ref q.wires q.gate *ᵥ
        (placedGate Ref u.wires u.gate *ᵥ ψ))) (numberBasis x,r) =
      ψ (numberBasis (switchBasis L s h (nativeBasis st h (switchBasis L s h x))),r) := by
  dsimp only
  change (placedGate Ref (switchGate L s h).wires (switchGate L s h).gate *ᵥ
    (placedGate Ref (nativeOp (routing L s foreign) st h).wires
      (nativeOp (routing L s foreign) st h).gate *ᵥ
      (placedGate Ref (switchGate L s h).wires (switchGate L s h).gate *ᵥ ψ)))
        (numberBasis x,r) = _
  rw [switchGate_mulVec, nativeOp_mulVec, switchGate_mulVec]

end QromOT.BatchOT.Global.PhysicalRouting
