import EchoOT.BatchOT.Global.ReceiverWide

/-! # Place a four-port computation inside a larger caller register -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverWide

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq SessionRouting FourPort NativeSequence NativeEval Matrix
open scoped Kronecker ComplexOrder

variable {m n k : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]

abbrev Extra (e : Fin m ↪ Fin n) := {j : Fin n // ¬∃ i, e i = j} → Bool

def frameEquiv (e : Fin m ↪ Fin n) (Ref : Type) :
    Word n × Ref ≃ Word m × (Extra e × Ref) :=
  ((splitEquiv e).prodCongr (Equiv.refl Ref)).trans (Equiv.prodAssoc _ _ _)

/-- Move the spectator wires from the reference into the physical register. -/
def frame (e : Fin m ↪ Fin n) (ρ : DeviceState m (Extra e × Ref) Unit) : DeviceState n Ref Unit where
  density := ρ.density.submatrix (frameEquiv e Ref) (frameEquiv e Ref)
  isDensityMatrix := ⟨ρ.isDensityMatrix.posSemidef.submatrix _,
    ((frameEquiv e Ref).sum_comp (fun p => ρ.density p p)).trans ρ.isDensityMatrix.trace_eq_one⟩
  serviceState := ρ.serviceState

theorem place_nested (w : Fin k ↪ Fin m) (e : Fin m ↪ Fin n) (U : Gate k) :
    place (w.trans e) U = place e (place w U) := by
  apply Subtype.ext
  apply Matrix.ext
  intro y x
  have h :
      (∀ j, (¬∃ i, (w.trans e) i = j) → y j = x j) ↔
        (∀ j, (¬∃ i, e i = j) → y j = x j) ∧
        (∀ j, (¬∃ i, w i = j) → (y ∘ e) j = (x ∘ e) j) := by
    constructor
    · intro p
      refine ⟨fun j hj => p j (fun ⟨i,hi⟩ => hj ⟨w i,hi⟩), ?_⟩
      intro j hj
      exact p (e j) (fun ⟨i,hi⟩ => hj ⟨i,e.injective hi⟩)
    · rintro ⟨p,q⟩ j hj
      by_cases h' : ∃ i, e i = j
      · obtain ⟨i,rfl⟩ := h'
        exact q i (fun ⟨t,ht⟩ => hj ⟨t,congrArg e ht⟩)
      · exact p j h'
  rw [place_apply,place_apply,place_apply]
  simp only [h]
  by_cases hp : ∀ j, (¬∃ i, e i = j) → y j = x j
  · rw [ite_eq_left hp]
    by_cases hq : ∀ j, (¬∃ i, w i = j) → (y ∘ e) j = (x ∘ e) j
    · rw [ite_eq_left (And.intro hp hq), ite_eq_left hq]
      rfl
    · rw [ite_eq_right (fun h => hq h.2), ite_eq_right hq]
  · rw [ite_eq_right (fun h => hp h.1), ite_eq_right hp]

omit [Fintype Ref] in
theorem frame_gate (e : Fin m ↪ Fin n) (U : Gate m) :
    ((place e U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)) =
      (((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix (Extra e × Ref) (Extra e × Ref) ℂ))).submatrix
        (frameEquiv e Ref) (frameEquiv e Ref) := by
  apply Matrix.ext
  rintro ⟨x,r⟩ ⟨y,s⟩
  rw [Matrix.kronecker_apply, Matrix.submatrix_apply]
  change (_ : ℂ) = (U : Matrix _ _ ℂ) (x ∘ e) (y ∘ e) *
    (1 : Matrix (Extra e × Ref) (Extra e × Ref) ℂ) ((splitEquiv e x).2,r) ((splitEquiv e y).2,s)
  rw [place_apply, Matrix.one_apply, Matrix.one_apply]
  have h : (splitEquiv e x).2 = (splitEquiv e y).2 ↔ ∀ j, (¬∃ i, e i = j) → x j = y j := by
    rw [splitEquiv_apply_snd, splitEquiv_apply_snd]
    simp only [funext_iff,Subtype.forall]
  simp only [Prod.mk.injEq,h]
  split_ifs <;> simp_all

private theorem density_frame {α β : Type} [Fintype α] [Fintype β] (f : β ≃ α) (U ρ : Matrix α α ℂ) :
    densityConj (U.submatrix f f) (ρ.submatrix f f) = (densityConj U ρ).submatrix f f := by
  rw [densityConj_apply,densityConj_apply, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem frame_evolve (e : Fin m ↪ Fin n) (U : Gate m) (ρ : DeviceState m (Extra e × Ref) Unit) :
    (frame e ρ).evolve (place e U) = frame e (ρ.evolve U) := by
  apply DeviceState.ext
  · change densityConj ((place e U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ))
      (ρ.density.submatrix (frameEquiv e Ref) (frameEquiv e Ref)) =
        (densityConj ((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix (Extra e × Ref) (Extra e × Ref) ℂ)) ρ.density).submatrix
          (frameEquiv e Ref) (frameEquiv e Ref)
    rw [frame_gate]
    exact density_frame _ _ _
  · rfl

variable {P : Params} {Sid W V : Type} {a b : ℕ} [DecidableEq Sid] [Wires W] [Wires V]

def position (p : W ↪ V) : Fin (Wires.card W) ↪ Fin (Wires.card V) :=
  (Wires.equiv (W := W)).symm.toEmbedding.trans (p.trans (Wires.equiv (W := V)).toEmbedding)

def mapUnitary (p : W ↪ V) (u : NativeSequence.Unitary W) : NativeSequence.Unitary V :=
  ⟨u.arity,u.wires.trans p,u.gate⟩

private theorem placed_map (p : W ↪ V) (u : NativeSequence.Unitary W) :
    placed (mapUnitary p u) = place (position p) (placed u) := by
  unfold placed mapUnitary
  rw [← place_nested]
  have h : (u.wires.trans p).trans (Wires.equiv (W := V)).toEmbedding =
      (u.wires.trans (Wires.equiv (W := W)).toEmbedding).trans (position p) := by
    apply Function.Embedding.ext
    intro i
    simp [position]
  rw [h]

theorem product_map (p : W ↪ V) (us : List (NativeSequence.Unitary W)) :
    product (us.map (mapUnitary p)) = place (position p) (product us) := by
  induction us with
  | nil => simp [product]
  | cons u us ih => simp [product,ih,placed_map]

omit [Wires W] [Wires V] in
theorem map_execute {α : Type} (p : W ↪ V) (x : α) (us : List (NativeSequence.Unitary W)) :
    ProbOracleComp.simulate (wireMap p) (execute x us) = execute x (us.map (mapUnitary p)) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [execute,List.map_cons,ProbOracleComp.simulate_bind,ih]
    rfl

/-- The resolved four-port implementation works on any placement in a
larger register. All unused wires are part of the reference in the proof. -/
theorem framed_resolved (L : Layout P Sid a b) (sid : Sid) (foreign : Word a → Word b)
    (st : FS.State P) (p : PhysicalRouting.Wires P a b ↪ V)
    (ρ : DeviceState (a+b) (Extra (position p) × Ref) Unit) :
    ProbOracleComp.runWith (closedHandler V)
      (ProbOracleComp.simulate (wireMap p) (resolved (PhysicalRouting.routing L sid foreign) st order))
      (frame (position p) (NativeBridge.prepareDevice P a b ρ)) =
    PMF.pure (List.replicate 4 none,
      frame (position p) (NativeBridge.prepareDevice P a b (ρ.evolve (scheduledGate L st sid foreign)))) := by
  rw [resolved_eq_execute, map_execute, run_execute, product_map,frame_evolve,NativeBridge.evolve_prepared]
  rfl

/-- The same placed law for the actual real native network instructions,
including the protocol's complete old state. -/
theorem framed_protocol (L : Layout P Sid a b) (sid : Sid) (foreign : Word a → Word b)
    (C : Finset (Fin 2)) (init : ProbComp (FS.State P)) (st : FS.State P)
    (p : PhysicalRouting.Wires P a b ↪ V)
    (ρ : DeviceState (a+b) (Extra (position p) × Ref) Unit) :
    ProbOracleComp.runWith (closedHandler V)
      (ProbOracleComp.simulate (wireMap p)
        ((realMachine C init).runFrom (run (PhysicalRouting.routing L sid foreign) order) st))
      (frame (position p) (NativeBridge.prepareDevice P a b ρ)) =
    PMF.pure ((List.replicate 4 none,st),
      frame (position p) (NativeBridge.prepareDevice P a b (ρ.evolve (scheduledGate L st sid foreign)))) := by
  rw [run_protocol, bind_pure_comp, ProbOracleComp.simulate_map, ProbOracleComp.runWith_map,
    framed_resolved, PMF.pure_map]
  rfl

/-- The framed quantum equality also holds when the target's effective tables
have changed. The original foreign table family continues to supply all
addresses for other sessions. -/
theorem framed_bank (L : Layout P Sid a b) (sid : Sid) (base now : Programmable.State P Sid)
    (native : FS.State P) (target : FixedTables.ofState native = now.tables sid)
    (foreign : ∀ s, s ≠ sid → now.tables s = base.tables s)
    (p : PhysicalRouting.Wires P a b ↪ V)
    (ρ : DeviceState (a+b) (Extra (position p) × Ref) Unit) :
    ProbOracleComp.runWith (closedHandler V)
      (ProbOracleComp.simulate (wireMap p) (resolved (PhysicalRouting.routing L sid (Programmable.answer L base)) native order))
      (frame (position p) (NativeBridge.prepareDevice P a b ρ)) =
    PMF.pure (List.replicate 4 none,
      frame (position p) (NativeBridge.prepareDevice P a b (ρ.evolve (xorGate (Programmable.answer L now))))) := by
  rw [framed_resolved, scheduledGate_eq_xorGate, answer_factor L sid base now native target foreign]

end EchoOT.BatchOT.Global.ReceiverWide
