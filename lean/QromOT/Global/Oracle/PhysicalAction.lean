import QromOT.Global.Oracle.ScheduledGate
import QromOT.Global.Oracle.PhysicalRouting
import QromOT.Global.Oracle.NativeEval

/-! # Amplitude action of the physical four-port schedule -/

noncomputable section
namespace QromOT.BatchOT.Global.PhysicalAction

open Cslib Cslib.Quantum QromOT.BatchOTq SessionRouting FourPort Matrix
open scoped Kronecker

variable {P : Params} {Sid : Type} {a b : ℕ} [DecidableEq Sid]
variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

def extendAnswer (L : Layout P Sid a b) (h : HashPort) (u : Word (h.outputBits P)) :
    Word b :=
  Fin.append u 0 ∘ (L.wires h).symm

def targetAnswer (L : Layout P Sid a b) (st : FS.State P) (s : Sid) (h : HashPort)
    (x : Word a) : Word b :=
  if L.decode x = some (s, h) then extendAnswer L h (h.answer P st (L.address h x)) else 0

open PhysicalRouting (foreignAnswer)

@[simp] private theorem xorMap_zero_at (f : Word a → Word b) (v : Word (a+b))
    (h : f (xorInput v) = 0) : xorMap f v = v := by
  simp [xorMap, h]

/-- The public actions of the routing triples and the foreign instruction
have the same action as one public gate. -/
theorem logical_actions (L : Layout P Sid a b) (st : FS.State P) (s : Sid)
    (foreign : Word a → Word b) (ψ : Word (a+b) × Ref → ℂ) :
    query (foreignAnswer L s foreign)
      (query (targetAnswer L st s .challenge)
        (query (targetAnswer L st s .first)
          (query (targetAnswer L st s .bind)
            (query (targetAnswer L st s .main) ψ)))) =
      query (direct L st s foreign) ψ := by
  funext ⟨v,r⟩
  simp only [query_apply]
  cases hd : L.decode (xorInput v) with
  | none =>
    simp [xorMap, hd, direct, targetAnswer, foreignAnswer]
  | some p =>
    rcases p with ⟨s',t⟩
    by_cases hs : s' = s
    · subst s'
      cases t <;>
        simp [xorMap, hd, direct, targetAnswer, foreignAnswer, extendAnswer] <;> rfl
    · simp [xorMap, hd, hs, direct, targetAnswer, foreignAnswer]

/-- Backwards basis map of the three physical unitary instructions. -/
def tripleBasis {p n : ℕ} (c : Word a → Bool) (d : Word a → Word p)
    (f : Word p → Word n) (w : Workspace p a n) : Workspace p a n :=
  let firstSwitch := wiring c d w
  wiring c d (xorMap f firstSwitch.1, firstSwitch.2)

theorem triple_scratchAddress {p n : ℕ} (c : Word a → Bool) (d : Word a → Word p)
    (f : Word p → Word n) (w : Workspace p a n) :
    xorInput (tripleBasis c d f w).1 = xorInput w.1 := by
  cases h : c (xorInput w.2) <;> simp [tripleBasis, wiring, xorMap, h]

theorem triple_publicWord {p n : ℕ} (c : Word a → Bool) (d : Word a → Word p)
    (f : Word p → Word n) (w : Workspace p a n) (hzero : xorInput w.1 = 0) :
    (tripleBasis c d f w).2 = xorMap (fun x => if c x then f (d x) else 0) w.2 := by
  cases h : c (xorInput w.2) <;> simp [tripleBasis, wiring, xorMap, h, hzero]
open PhysicalRouting (Basis width wireBasis numberBasis publicWord scratchWord publicSlice
  joinAnswer switchPair switchBasis nativeBasis foreignBasis)
open NativeEval
open Cslib.Crypto.Protocols.UC.Quantum.OracleHistory

def clean (z : Basis P a b) : Prop := ∀ h, xorInput (scratchWord h z) = 0

def scratchAmplitude (z : Basis P a b) : ℂ := by
  classical
  exact if clean z then
    ↑((Real.sqrt (2 ^ (∑ h : HashPort, h.outputBits P)))⁻¹ : ℝ)
    else 0

/-- Attach zero address registers and uniform plus answers to an arbitrary
amplitude vector on the public register and its reference. -/
def prepare (ψ : Word (a+b) × Ref → ℂ) (z : Word (width P a b) × Ref) : ℂ :=
  scratchAmplitude (wireBasis z.1) * ψ (publicWord (wireBasis z.1), z.2)

private def portView (L : Layout P Sid a b) (h : HashPort) (z : Basis P a b) :
    Workspace (h.inputBits P) a (h.outputBits P) :=
  (scratchWord h z, Fin.append (xorInput (publicWord z)) (xorInput (publicSlice L h z)))

private theorem publicSlice_switch (L : Layout P Sid a b) (s : Sid) (h : HashPort)
    (z : Basis P a b) :
    publicSlice L h (switchBasis L s h z) =
      Fin.append (xorOutput (switchPair L s h z).2) (xorOutput (publicSlice L h z)) := by
  simp [publicSlice]

private theorem portView_switch (L : Layout P Sid a b) (s : Sid) (h : HashPort)
    (z : Basis P a b) :
    portView L h (switchBasis L s h z) = switchPair L s h z := by
  simp [portView, publicSlice_switch]

omit [DecidableEq Sid] in
private theorem portView_native (L : Layout P Sid a b) (st : FS.State P)
    (h : HashPort) (z : Basis P a b) :
    portView L h (nativeBasis st h z) =
      (xorMap (h.answer P st) (portView L h z).1, (portView L h z).2) := by
  simp [portView, nativeBasis, publicSlice]

def triple (L : Layout P Sid a b) (st : FS.State P) (s : Sid) (h : HashPort)
    (z : Basis P a b) : Basis P a b :=
  switchBasis L s h (nativeBasis st h (switchBasis L s h z))

private theorem portView_triple (L : Layout P Sid a b) (st : FS.State P) (s : Sid)
    (h : HashPort) (z : Basis P a b) :
    portView L h (triple L st s h z) =
      tripleBasis (fun x => decide (L.decode x = some (s,h))) (L.address h)
        (h.answer P st) (portView L h z) := by
  unfold triple
  rw [portView_switch]
  change wiring _ _ (portView L h (nativeBasis st h (switchBasis L s h z))) = _
  rw [portView_native, portView_switch]
  rfl

private theorem scratchAddress_triple (L : Layout P Sid a b) (st : FS.State P) (s : Sid)
    (h k : HashPort) (z : Basis P a b) :
    xorInput (scratchWord k (triple L st s h z)) = xorInput (scratchWord k z) := by
  by_cases e : k = h
  · subst k
    change xorInput (portView L h (triple L st s h z)).1 = xorInput (portView L h z).1
    rw [portView_triple, triple_scratchAddress]
  · simp [triple, switchBasis, nativeBasis, PhysicalRouting.scratchWord_replaceScratch_other e]

private theorem publicSpare_triple (L : Layout P Sid a b) (st : FS.State P) (s : Sid)
    (h : HashPort) (z : Basis P a b) :
    xorOutput (publicSlice L h (triple L st s h z)) = xorOutput (publicSlice L h z) := by
  simp [triple, nativeBasis, publicSlice]

omit [DecidableEq Sid] in
private theorem publicWord_views (L : Layout P Sid a b) (h : HashPort) (z : Basis P a b) :
    Fin.append (xorInput (portView L h z).2)
      (joinAnswer L h (xorOutput (portView L h z).2) (xorOutput (publicSlice L h z))) =
      publicWord z := by
  simp [portView]

private theorem publicWord_triple (L : Layout P Sid a b) (st : FS.State P) (s : Sid)
    (h : HashPort) (z : Basis P a b) (hz : clean z) :
    publicWord (triple L st s h z) = xorMap (targetAnswer L st s h) (publicWord z) := by
  have hview := congrArg Prod.snd (portView_triple L st s h z)
  change (portView L h (triple L st s h z)).2 = _ at hview
  rw [triple_publicWord _ _ _ _ (hz h)] at hview
  rw [← publicWord_views L h (triple L st s h z), hview, publicSpare_triple]
  by_cases hactive : L.decode (xorInput (publicWord z)) = some (s,h)
  · simp only [portView, xorMap, xorInput_append, hactive, decide_true, ite_true, xorOutput_append,
      targetAnswer, extendAnswer]
    apply congrArg (Fin.append (xorInput (publicWord z)))
    funext i
    obtain ⟨j,rfl⟩ := (L.wires h).surjective i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
      simp [joinAnswer, publicSlice, xorInput, xorOutput, Pi.add_apply]
  · simp [portView, xorMap, hactive, targetAnswer]

private theorem prepare_triple (L : Layout P Sid a b) (st : FS.State P) (s : Sid)
    (h : HashPort) (ψ : Word (a+b) × Ref → ℂ) (z : Word (width P a b)) (r : Ref) :
    prepare (P := P) ψ (numberBasis (triple L st s h (wireBasis z)),r) =
      prepare (P := P) (query (targetAnswer L st s h) ψ) (z,r) := by
  have e : clean (triple L st s h (wireBasis z)) ↔ clean (wireBasis z) := by
    simp only [clean, scratchAddress_triple]
  by_cases hz : clean (wireBasis z)
  · simp only [prepare, PhysicalRouting.wireBasis_numberBasis, scratchAmplitude,
      hz, e.mpr hz, ite_true, publicWord_triple _ _ _ _ _ hz, query_apply]
  · simp only [prepare, PhysicalRouting.wireBasis_numberBasis, scratchAmplitude,
      hz, mt e.mp hz, ite_false, zero_mul]

private theorem prepare_foreign (L : Layout P Sid a b) (s : Sid) (foreign : Word a → Word b)
    (ψ : Word (a+b) × Ref → ℂ) (z : Word (width P a b)) (r : Ref) :
    prepare (P := P) ψ (numberBasis (foreignBasis L s foreign (wireBasis z)),r) =
      prepare (P := P) (query (foreignAnswer L s foreign) ψ) (z,r) := by
  have e : clean (foreignBasis L s foreign (wireBasis z)) ↔ clean (wireBasis z) := by
    simp only [clean, foreignBasis, PhysicalRouting.scratchWord_replacePublic]
  have hamp : scratchAmplitude (foreignBasis L s foreign (wireBasis z)) =
      scratchAmplitude (wireBasis z) := by
    by_cases hz : clean (wireBasis z)
    · simp only [scratchAmplitude, hz, e.mpr hz, ite_true]
    · simp only [scratchAmplitude, hz, mt e.mp hz, ite_false]
  simp only [prepare, PhysicalRouting.wireBasis_numberBasis]
  rw [hamp]
  simp only [foreignBasis, PhysicalRouting.publicWord_replacePublic, query_apply]
private theorem triple_mulVec (L : Layout P Sid a b) (st : FS.State P) (s : Sid)
    (foreign : Word a → Word b) (h : HashPort) (ψ : Word (a+b) × Ref → ℂ) :
    let R := PhysicalRouting.routing L s foreign
    placedGate Ref (R.leave h).wires (R.leave h).gate *ᵥ
      (placedGate Ref (NativeSequence.nativeOp R st h).wires (NativeSequence.nativeOp R st h).gate *ᵥ
        (placedGate Ref (R.enter h).wires (R.enter h).gate *ᵥ prepare (P := P) ψ)) =
      prepare (P := P) (query (targetAnswer L st s h) ψ) := by
  dsimp only
  funext ⟨z,r⟩
  have ez := PhysicalRouting.numberBasis_wireBasis (P := P) (a := a) (b := b) z
  conv_lhs => rw [← ez]
  rw [PhysicalRouting.nativeTriple_mulVec]
  exact prepare_triple L st s h ψ z r

private theorem foreign_mulVec (L : Layout P Sid a b) (s : Sid)
    (foreign : Word a → Word b) (ψ : Word (a+b) × Ref → ℂ) :
    let u := (PhysicalRouting.routing L s foreign).foreign
    placedGate Ref u.wires u.gate *ᵥ prepare (P := P) ψ =
      prepare (P := P) (query (foreignAnswer L s foreign) ψ) := by
  dsimp only
  funext ⟨z,r⟩
  have ez := PhysicalRouting.numberBasis_wireBasis (P := P) (a := a) (b := b) z
  conv_lhs => rw [← ez]
  rw [PhysicalRouting.foreignGate_mulVec]
  exact prepare_foreign L s foreign ψ z r

/-- The actual product of all thirteen instructions restores the physical
scratch registers and applies the scheduled public gate, even when the
public query is entangled with the reference. -/
theorem physical_action (L : Layout P Sid a b) (st : FS.State P) (s : Sid)
    (foreign : Word a → Word b) (ψ : Word (a+b) × Ref → ℂ) :
    jointMatrix Ref (gates (PhysicalRouting.routing L s foreign) st NativeSequence.order) *ᵥ
      prepare (P := P) ψ = prepare (P := P) (query (direct L st s foreign) ψ) := by
  simp only [NativeSequence.order, gates, jointMatrix_cons, ← Matrix.mulVec_mulVec,
    jointMatrix_nil, Matrix.one_mulVec]
  rw [triple_mulVec, triple_mulVec, triple_mulVec, triple_mulVec, foreign_mulVec, logical_actions]
theorem physical_scheduledGate (L : Layout P Sid a b) (st : FS.State P) (s : Sid)
    (foreign : Word a → Word b) (ψ : Word (a+b) × Ref → ℂ) :
    jointMatrix Ref (gates (PhysicalRouting.routing L s foreign) st NativeSequence.order) *ᵥ
      prepare (P := P) ψ =
      prepare (P := P) (((scheduledGate L st s foreign : Matrix _ _ ℂ) ⊗ₖ
        (1 : Matrix Ref Ref ℂ)) *ᵥ ψ) := by
  rw [scheduledGate_eq_xorGate]
  exact physical_action L st s foreign ψ
end QromOT.BatchOT.Global.PhysicalAction
