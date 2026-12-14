import EchoOT.BatchOT.Global.ReceiverScheduledProgramming
import EchoOT.BatchOT.Global.ReceiverPhysicalTrigger
import EchoOT.BatchOT.Global.ReceiverActivation
import EchoOT.BatchOT.Global.ReceiverHonestProgram
import CslibFrontier.Crypto.Protocols.UC.Quantum.ClosedRun

/-! # The independent physical receiver programming experiment -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverIndependentProgramming

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq SessionRouting Matrix
open scoped Kronecker

section Device
variable {m n k : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]

private def idx (n : ℕ) (x : Word m × Ref) : Word (m+n) × Ref := (zeroIndex n x.1,x.2)
private def emb (n : ℕ) : Matrix (Word (m+n) × Ref) (Word m × Ref) ℂ := embedMatrix (idx n)

omit [Fintype Ref] [DecidableEq Ref] in
private theorem idx_injective (n : ℕ) : Function.Injective (idx (m := m) (Ref := Ref) n) :=
  (zeroIndex_injective n).prodMap Function.injective_id

private theorem emb_iso (n : ℕ) : (emb (m := m) (Ref := Ref) n)ᴴ * emb (m := m) (Ref := Ref) n = 1 :=
  embedMatrix_isometry (idx_injective n)

private def raise (n : ℕ) (w : Fin k ↪ Fin m) : Fin k ↪ Fin (m+n) := w.trans (Fin.castAddEmb n)

private theorem read_raise (w : Fin k ↪ Fin m) (y : Word (m+n)) :
    y ∘ raise n w = xorInput y ∘ w := rfl

private theorem place_raise_col (w : Fin k ↪ Fin m) (U : Gate k) (x : Word m) (y : Word (m+n)) :
    (place (raise n w) U : Matrix (Word (m+n)) (Word (m+n)) ℂ) y (zeroIndex n x) =
      if xorOutput y = 0 then (place w U : Matrix (Word m) (Word m) ℂ) (xorInput y) x else 0 := by
  have hx : xorInput (zeroIndex n x) = x := xorInput_append _ _
  have h : (∀ j, (¬∃ i, raise n w i = j) → y j = zeroIndex n x j) ↔
      (∀ j, (¬∃ i, w i = j) → xorInput y j = x j) ∧ xorOutput y = 0 := by
    constructor
    · intro h
      refine ⟨fun j hj => ?_, funext fun j => ?_⟩
      · have hj' : ¬∃ i, raise n w i = Fin.castAdd n j := by
          rintro ⟨i, hi⟩
          exact hj ⟨i,(Fin.castAddEmb n).injective hi⟩
        exact (h _ hj').trans (Fin.append_left _ _ _)
      · have hj : ¬∃ i, raise n w i = Fin.natAdd m j := by
          rintro ⟨i, hi⟩
          have hv := congrArg Fin.val hi
          change (w i).val = m+j.val at hv
          omega
        exact (h _ hj).trans (Fin.append_right _ _ _)
    · rintro ⟨h,hy⟩ j
      refine Fin.addCases (fun i hi => ?_) (fun i _ => ?_) j
      · exact (h i (fun ⟨j,hj⟩ => hi ⟨j,congrArg (Fin.castAdd n) hj⟩)).trans
          (Fin.append_left _ _ _).symm
      · exact (congrFun hy i).trans (Fin.append_right _ _ _).symm
  rw [place_apply, place_apply, read_raise, read_raise, hx]
  simp only [h]
  by_cases hy : xorOutput y = 0 <;> simp [hy]

omit [Fintype Ref] in
private theorem emb_row (n : ℕ) (y : Word (m+n) × Ref) (x : Word m × Ref) :
    emb n y x = if xorOutput y.1 = 0 then if x = (xorInput y.1,y.2) then 1 else 0 else 0 := by
  unfold emb embedMatrix
  by_cases h : xorOutput y.1 = 0
  · have e : idx n (xorInput y.1,y.2) = y := by
      apply Prod.ext
      · exact (congrArg (Fin.append (xorInput y.1)) h.symm).trans (append_xorInput_xorOutput _)
      · rfl
    have he : y = idx n x ↔ x = (xorInput y.1,y.2) := by
      exact ⟨fun hx => (idx_injective n (e.trans hx)).symm,
        fun hx => e.symm.trans (congrArg (idx n) hx.symm)⟩
    simp only [h,ite_true,he]
  · have hn : y ≠ idx n x := by
      intro eq
      apply h
      rw [eq]
      exact xorOutput_append x.1 (0 : Word n)
    simp [h,hn]

private theorem gate_intertwine (w : Fin k ↪ Fin m) (U : Gate k) :
    ((place (raise n w) U : Matrix (Word (m+n)) (Word (m+n)) ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)) * emb n =
      emb n * ((place w U : Matrix (Word m) (Word m) ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)) := by
  ext ⟨y,s⟩ ⟨x,r⟩
  conv_lhs => erw [Matrix.mul_apply]
  conv_rhs => erw [Matrix.mul_apply]
  conv_lhs =>
    simp only [emb, embedMatrix, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Matrix.kronecker_apply]
  simp only [emb_row, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, idx, Matrix.kronecker_apply]
  rw [place_raise_col]
  split_ifs
  · rfl
  · simp

private theorem zeroExtend_gate (w : Fin k ↪ Fin m) (U : Gate k) (ρ : DeviceState m Ref Unit) :
    (zeroExtend ρ n).evolve (place (raise n w) U) = zeroExtend (ρ.evolve (place w U)) n := by
  apply DeviceState.ext
  · rw [DeviceState.evolve_density]
    change densityConj _ (densityConj (emb n) ρ.density) = densityConj (emb n) _
    rw [DeviceState.evolve_density, ← densityConj_mul]
    exact (congrArg (fun A => densityConj A ρ.density) (gate_intertwine (n := n) (Ref := Ref) w U)).trans
      (densityConj_mul _ _ _)
  · rfl

omit [Fintype Ref] [DecidableEq Ref] in
private theorem read_idx (w : Fin k ↪ Fin m) (x : Word m × Ref) :
    (idx n x).1 ∘ raise n w = x.1 ∘ w := by
  rw [read_raise]
  rw [show xorInput (idx n x).1 = x.1 from xorInput_append x.1 (0 : Word n)]

private theorem branch_extend (w : Fin k ↪ Fin m) (u : Word k)
    (D : Matrix (Word m × Ref) (Word m × Ref) ℂ) :
    densityConj (emb n) (classicalDensityBranch (fun x => x.1 ∘ w) u D) =
      classicalDensityBranch (fun x => x.1 ∘ raise n w) u (densityConj (emb n) D) := by
  unfold classicalDensityBranch
  rw [← densityConj_mul, ← densityConj_mul]
  suffices h : emb n * outcomeProjection (fun x : Word m × Ref => x.1 ∘ w) u =
      outcomeProjection (fun x : Word (m+n) × Ref => x.1 ∘ raise n w) u * emb n by exact congrArg (fun A => densityConj A D) h
  rw [outcomeProjection_eq_diagonal, outcomeProjection_eq_diagonal]
  ext y x
  erw [mul_diagonal,diagonal_mul]
  change emb n y x * (if x.1 ∘ w = u then 1 else 0) =
    (if y.1 ∘ raise n w = u then 1 else 0) * emb n y x
  by_cases h : y = idx n x
  · rw [h, read_idx, mul_comm]
  · simp [emb,embedMatrix,h]

private theorem trace_extend (D : Matrix (Word m × Ref) (Word m × Ref) ℂ) :
    (densityConj (emb n) D).trace = D.trace := by
  rw [densityConj_apply,Matrix.trace_mul_comm, ← Matrix.mul_assoc, emb_iso, Matrix.one_mul]

private theorem normalize_extend (D : Matrix (Word m × Ref) (Word m × Ref) ℂ) :
    densityConj (emb n) (normalizeDensity D) = normalizeDensity (densityConj (emb n) D) := by
  rw [normalizeDensity_apply,normalizeDensity_apply,trace_extend]
  exact (densityConj (emb n)).map_smul_of_tower _ _

set_option maxHeartbeats 1000000 in
private theorem zeroExtend_measure (w : Fin k ↪ Fin m) (ρ : DeviceState m Ref Unit) :
    (ρ.measure (fun x => x ∘ w)).map (fun (u,r) => (u,zeroExtend r n)) =
      (zeroExtend ρ n).measure (fun x => x ∘ raise n w) := by
  let read := fun x : Word m => x ∘ w
  let read' := fun x : Word (m+n) => x ∘ raise n w
  have hl := DeviceState.measure_bind read ρ (fun u r => PMF.pure (u, zeroExtend r n))
  have hr := DeviceState.measure_bind read' (zeroExtend ρ n) (fun u r => PMF.pure (u,r))
  refine hl.trans (?_ : _ = _) |>.trans (hr.symm.trans (PMF.bind_pure _))
  let f := fun x : Word m × Ref => x.1 ∘ w
  let g := fun x : Word (m+n) × Ref => x.1 ∘ raise n w
  let p := (POVM.basis.measureDensity ρ.density ρ.isDensityMatrix).map f
  let q := (POVM.basis.measureDensity (zeroExtend ρ n).density (zeroExtend ρ n).isDensityMatrix).map g
  have hpq : p = q := by
    ext u
    unfold p q
    rw [map_measureDensity_basis_apply,map_measureDensity_basis_apply]
    change _ = ENNReal.ofReal (classicalDensityBranch g u (densityConj (emb n) ρ.density)).trace.re
    rw [← branch_extend, trace_extend]
  refine (show ∀ {p q : PMF (Word k)} (e : p = q) {f : ∀ u ∈ p.support, PMF (Word k × DeviceState (m+n) Ref Unit)}
      {g : ∀ u ∈ q.support, PMF (Word k × DeviceState (m+n) Ref Unit)},
      (∀ u hu hv, f u hu = g u hv) → p.bindOnSupport f = q.bindOnSupport g from ?_) hpq ?_
  · intro p q e f g h
    subst q
    exact congrArg p.bindOnSupport (funext fun u => funext fun hu => h u hu hu)
  · intro u hu hv
    apply congrArg (fun s => PMF.pure (u,s))
    apply DeviceState.ext
    · exact (normalize_extend _).trans (congrArg normalizeDensity (branch_extend w u ρ.density))
    · rfl

/-- Caller device operations preserve zero scratch, including for mixed states
and measurements on arbitrary lent caller wires. -/
theorem closedHandler_scratch {W O : Type} [Wires W] [Wires O] (op : QOp W)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (closedHandler W (.inl op) ρ).map (fun (r,σ) => (r,zeroExtend σ (Wires.card O))) =
      closedHandler (W ⊕ O) (.inl (op.map Function.Embedding.inl)) (zeroExtend ρ (Wires.card O)) := by
  obtain ⟨k,w,a⟩ := op
  have hw : (w.trans (Function.Embedding.inl : W ↪ W ⊕ O)).trans Wires.equiv.toEmbedding =
      raise (Wires.card O) (w.trans Wires.equiv.toEmbedding) := by ext i; rfl
  cases a with
  | unitary U =>
    erw [closedHandler_unitary,closedHandler_unitary,PMF.pure_map,hw]
    exact congrArg (fun r => PMF.pure ((),r)) (zeroExtend_gate _ U ρ).symm
  | measure =>
    erw [closedHandler_measure,closedHandler_measure,hw]
    exact zeroExtend_measure _ ρ

theorem zeroExtend_none (ρ : DeviceState m Ref Unit) : zeroExtend ρ 0 = ρ := by
  have hz : ∀ x : Word m, zeroIndex 0 x = x := by
    intro x
    funext i
    have h := Fin.append_left x (0 : Word 0) i
    have hi : Fin.castAdd 0 i = i := by ext; rfl
    rwa [hi] at h
  have hm : emb (m := m) (Ref := Ref) 0 = 1 := by
    ext x y
    have hy : idx 0 y = y := Prod.ext (hz y.1) rfl
    simp [emb,embedMatrix,hy,Matrix.one_apply]
  apply DeviceState.ext
  · change densityConj (emb 0) ρ.density = ρ.density
    rw [hm,densityConj_one]
  · rfl

end Device
section Closed
open Programmable GlobalLayout ReceiverPhysicalTrigger
open ReceiverHybridReply (Reg Local PublicExportL PublicExportSpec)

variable {P : Params} {Sid K V Tape W Ref α : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed]
  [Wires W] [Fintype Ref] [DecidableEq Ref]

abbrev FullPublicL (P : Params) (Sid K : Type) [Session Sid] :=
  PublicExportL P K (addressBits P Sid) (answerBits P)

abbrev CondDevice (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] :=
  DeviceState (Wires.card (W ⊕ Reg)) Ref Unit

abbrev PhysDevice (P : Params) (Sid W Ref : Type) [Session Sid] [Wires W]
    [Fintype Ref] [DecidableEq Ref] :=
  DeviceState (Wires.card (W ⊕ StockReg P Sid)) Ref Unit

abbrev Data (P : Params) (Sid Tape : Type) := (Tape × BatchState P) × State P Sid

abbrev publicProgram (sid : Sid) (init : ProbComp Tape)
    (Y : Tape → K → ProbOracleComp (ActionSpec P) V) (κ : ℕ) :=
  ReceiverActivation.publicView (stockProgram sid init Y κ)

abbrev pureProgram (sid : Sid) (table : Sid → FixedTables.Tables P)
    (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V) :=
  ReceiverHybridReply.publicScheduler (layout P Sid) (pure table) sid request reply id

/-- Retain the independent private tape and append the zero physical read
workspace. The receiver's OT cursor and the shared bank are identified. -/
def extendState (t : Tape) (x : Local P Sid × CondDevice W Ref) :
    Data P Sid Tape × PhysDevice P Sid W Ref :=
  (((t,x.1.1.2),x.1.2),zeroExtend x.2 (Size P Sid))

private theorem closedDevice_empty (op : QOp W) (ρ : CondDevice W Ref) :
    closedHandler (W ⊕ Reg) (.inl (op.map Function.Embedding.inl)) ρ =
      closedHandler W (.inl op) ρ := by
  have eq := closedHandler_scratch (O := Reg) op ρ
  change (closedHandler W (.inl op) ρ).map (fun (r,σ) => (r,zeroExtend σ 0)) =
    closedHandler (W ⊕ Reg) (.inl (op.map Function.Embedding.inl)) (zeroExtend ρ 0) at eq
  rw [zeroExtend_none] at eq
  have hm : (fun p : QDevice W op × CondDevice W Ref => (p.1,zeroExtend p.2 0)) = id := by
    funext x
    rcases x with ⟨r,σ⟩
    rw [zeroExtend_none]
    rfl
  change (closedHandler W (.inl op) ρ).map (fun p => (p.1,zeroExtend p.2 0)) = _ at eq
  erw [hm, PMF.map_id] at eq
  exact eq.symm

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] in
private theorem closedDevice_extend (op : QOp W) (ρ : CondDevice W Ref) :
    (closedHandler (W ⊕ Reg) (.inl (op.map Function.Embedding.inl)) ρ).map
        (fun (r,σ) => (r,zeroExtend σ (Size P Sid))) =
      closedHandler (W ⊕ StockReg P Sid) (.inl (op.map Function.Embedding.inl))
        (zeroExtend ρ (Size P Sid)) := by
  rw [closedDevice_empty]
  exact closedHandler_scratch (O := StockReg P Sid) op ρ

private theorem closedCall_gate {O I : Type} [Wires O] {LI : I → Type} {R : I → Type}
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LI R)
    (i : I) (e : LI i ↪ W) {k : ℕ} (f : Fin k ↪ LI i) (U : Gate k)
    (s : M.State) (r : R i) (ρ : DeviceState (Wires.card (W ⊕ O)) Ref Unit)
    (h : ((M.handle i).run s) = (do WriteExecution.evalOn (f.trans Function.Embedding.inr) U; pure (r,s))) :
    QMachine.closedCall M W Ref (.inr ⟨i,e⟩) (s,ρ) =
      (closedHandler (W ⊕ O) (.inl (QOp.map Function.Embedding.inl ⟨k,f.trans e,.unitary U⟩)) ρ).map
        (fun t => (r,s,t.2)) := by
  erw [QMachine.closedCall_inr, h]
  rw [ProbOracleComp.simulate_bind]
  change PMF.map _ (ProbOracleComp.runWith (closedHandler (W ⊕ O))
    (WriteExecution.evalOn ((f.trans e).trans Function.Embedding.inl) U >>= fun _ => pure (r,s)) ρ) = _
  erw [ProbOracleComp.runWith_bind,WriteExecution.run_evalOn,PMF.pure_bind,
    ProbOracleComp.runWith_pure,PMF.pure_map,closedHandler_unitary,PMF.pure_map]

private theorem closedCall_pure {O I : Type} [Wires O] {LI : I → Type} {R : I → Type}
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LI R)
    (i : I) (e : LI i ↪ W) (s t : M.State) (r : R i)
    (ρ : DeviceState (Wires.card (W ⊕ O)) Ref Unit)
    (h : ((M.handle i).run s) = pure (r,t)) :
    QMachine.closedCall M W Ref (.inr ⟨i,e⟩) (s,ρ) = PMF.pure (r,t,ρ) := by
  erw [QMachine.closedCall_inr, h, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map]

/-- Lift a matched activation law with a persistent invariant to all adaptive
calls, retaining shared classical state and arbitrary quantum state. -/
theorem adaptive_run_fixed (sid : Sid) (init : ProbComp Tape)
    (Y : Tape → K → ProbOracleComp (ActionSpec P) V)
    (table : Sid → FixedTables.Tables P) (request : K → ReceiverWrite.RequestWrite P)
    (reply : K → Bool → V) (κ : ℕ) (t : Tape)
    (Z : ProbOracleComp (QPorts W (FullPublicL P Sid K) (PublicExportSpec P K V)) α)
    (ρ : CondDevice W Ref) (invariant : Local P Sid → Prop) (s : Local P Sid)
    (hs : invariant s)
    (preserve : ∀ q (s : Local P Sid × CondDevice W Ref), invariant s.1 →
      ∀ r s', (r,s') ∈ (QMachine.closedCall (pureProgram sid table request reply) W Ref q s).support →
        invariant s'.1)
    (step : ∀ q (s : Local P Sid × CondDevice W Ref), invariant s.1 →
      (QMachine.closedCall (pureProgram sid table request reply) W Ref q s).map
        (fun (r,t') => (r,extendState t t')) =
      QMachine.closedCall (publicProgram sid init Y κ) W Ref q (extendState t s)) :
    (ProbOracleComp.runWith (QMachine.closedCall (pureProgram sid table request reply) W Ref) Z (s,ρ)).map Prod.fst =
      (ProbOracleComp.runWith (QMachine.closedCall (publicProgram sid init Y κ) W Ref) Z
        (extendState t (s,ρ))).map Prod.fst :=
  ProbOracleComp.runWith_map_fst_of_invariant _ _ (extendState t) (invariant ∘ Prod.fst)
    preserve step Z (s,ρ) hs

abbrev KeyReply (P : Params) := ReceiverFSContext.Reply P

def honestActions (prog : Bool) (dflt : P.Table) (coins : Tape → SendCoins P)
    (digest : Tape → BitVec P.wb) (t : Tape) (K : P.Flight1) :
    ProbOracleComp (ActionSpec P) (KeyReply P) :=
  ReceiverHonestProgram.program prog (coins t) (digest t) dflt K

omit [Session Sid] [Nonempty P.Table] [Nonempty P.Seed] in
private theorem registered_install (sid : Sid) (g : State P Sid)
    (req : ReceiverWrite.RequestWrite P) :
    ((installFresh g sid (.receiver req.1 req.2)).2.registered sid).isSome := by
  cases h : g.registered sid with
  | none =>
    simp only [installFresh, register, h, Option.isNone_none, ite_true,
      program, Function.update_self, Batch.role, true_and]
    split <;> simp [Function.update_self]
  | some r =>
    rw [installFresh_duplicate _ _ _ (by simp [h])]
    simp [h]

private theorem phys_party (sid : Sid) (init : ProbComp Tape)
    (Y : Tape → K → ProbOracleComp (ActionSpec P) V) (κ : ℕ)
    (i : Fin 2) (x : BatchInput P) (s : Data P Sid Tape) :
    (((publicProgram sid init Y κ).handle (.inl (.inl (i,x)))).run s) =
      if i ∈ WriteExecution.receiverCorrupt then pure (none,s)
      else let r := inputStep i x s.1.2
           pure (r.1,((s.1.1,r.2),s.2)) := by
  rcases s with ⟨⟨t,ot⟩,g⟩
  rcases fin_two_cases i with rfl|rfl <;> rfl

omit [Nonempty P.Table] [Nonempty P.Seed] in
private theorem cond_party (sid : Sid) (table : Sid → FixedTables.Tables P)
    (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V)
    (i : Fin 2) (x : BatchInput P) (s : Local P Sid) :
    (((pureProgram sid table request reply).handle (.inl (.inl (i,x)))).run s) =
      if i ∈ WriteExecution.receiverCorrupt then pure (none,s)
      else let r := inputStep i x s.1.2
           pure (r.1,(((),r.2),s.2)) := rfl

private theorem phys_public (sid : Sid) (init : ProbComp Tape)
    (Y : Tape → K → ProbOracleComp (ActionSpec P) V) (κ : ℕ) (s : Data P Sid Tape) :
    (((publicProgram sid init Y κ).handle (.inr .eval)).run s) = (do
      WriteExecution.evalOn Function.Embedding.inr (xorGate (answer (layout P Sid) s.2))
      pure ((),s)) := by
  rcases s with ⟨⟨t,ot⟩,g⟩
  rfl

omit [Nonempty P.Table] [Nonempty P.Seed] in
private theorem cond_public (sid : Sid) (table : Sid → FixedTables.Tables P)
    (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V) (s : Local P Sid) :
    (((pureProgram sid table request reply).handle (.inr .eval)).run s) = (do
      WriteExecution.evalOn Function.Embedding.inr (xorGate (answer (layout P Sid) s.2))
      pure ((),s)) := rfl

omit [Nonempty P.Table] [Nonempty P.Seed] in
private theorem cond_key (sid : Sid) (table : Sid → FixedTables.Tables P)
    (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V) (s : Local P Sid) (k : K) :
    (((pureProgram sid table request reply).handle (.inl (.inr k))).run s) =
      let r := ReceiverHybridBridge.fire sid request reply k s.2
      pure (r.1,(s.1,r.2)) := rfl

set_option maxHeartbeats 2500000 in
omit [Nonempty P.Table] [Nonempty P.Seed] in
private theorem preserve_tables_or_spent (sid : Sid) (table : Sid → FixedTables.Tables P)
    (request : K → ReceiverWrite.RequestWrite P) (reply : K → Bool → V)
    (q : QOp W ⊕ (Σ i, FullPublicL P Sid K i ↪ W)) (s : Local P Sid × CondDevice W Ref)
    (hs : s.1.2.tables = table ∨ (s.1.2.registered sid).isSome)
    (r : (QPorts W (FullPublicL P Sid K) (PublicExportSpec P K V)) q)
    (t : Local P Sid × CondDevice W Ref)
    (ht : (r,t) ∈ (QMachine.closedCall (pureProgram sid table request reply) W Ref q s).support) :
    t.1.2.tables = table ∨ (t.1.2.registered sid).isSome := by
  let M := pureProgram sid table request reply
  rcases s with ⟨⟨⟨⟨⟩,ot⟩,g⟩,ρ⟩
  rcases q with op | ⟨q,e⟩
  · erw [QMachine.closedCall_inl M op] at ht
    erw [PMF.support_map] at ht
    obtain ⟨a,ha,he⟩ := ht
    cases he
    exact hs
  rcases q with (⟨i,x⟩ | k) | q
  · have h := cond_party sid table request reply i x (((),ot),g)
    by_cases hi : i ∈ WriteExecution.receiverCorrupt
    · simp only [hi,ite_true] at h
      have hc := closedCall_pure M (.inl (.inl (i,x))) e (((),ot),g) (((),ot),g) none ρ h
      erw [hc, PMF.mem_support_pure_iff] at ht
      cases ht
      exact hs
    · simp only [hi,ite_false] at h
      let u := inputStep i x ot
      have hc := closedCall_pure M (.inl (.inl (i,x))) e (((),ot),g) (((),u.2),g) u.1 ρ h
      erw [hc, PMF.mem_support_pure_iff] at ht
      cases ht
      exact hs
  · let u := ReceiverHybridBridge.fire sid request reply k g
    have hc := closedCall_pure M (.inl (.inr k)) e (((),ot),g) (((),ot),u.2) u.1 ρ
      (cond_key sid table request reply (((),ot),g) k)
    erw [hc, PMF.mem_support_pure_iff] at ht
    cases ht
    exact Or.inr (registered_install sid g (request k))
  · cases q
    have hc := closedCall_gate M (.inr .eval) e (Function.Embedding.refl _)
      (xorGate (answer (layout P Sid) g)) (((),ot),g) () ρ
      (cond_public sid table request reply (((),ot),g))
    erw [hc,PMF.support_map] at ht
    obtain ⟨a,ha,he⟩ := ht
    cases he
    exact hs

set_option maxHeartbeats 2500000 in
private theorem step_extend (sid : Sid) (init : ProbComp Tape)
    (Y : Tape → K → ProbOracleComp (ActionSpec P) V)
    (table : Sid → FixedTables.Tables P) (request : K → ReceiverWrite.RequestWrite P)
    (reply : K → Bool → V) (κ : ℕ) (t : Tape)
    (trigger : ∀ (k : K) (e : Empty ↪ W) (ot : BatchState P) (g : State P Sid) (ρ : CondDevice W Ref),
        g.tables = table ∨ (g.registered sid).isSome →
      QMachine.closedCall (publicProgram sid init Y κ) W Ref (.inr ⟨.inl (.inr k),e⟩)
        (((t,ot),g),zeroExtend ρ (Size P Sid)) =
        let r := ReceiverHybridBridge.fire sid request reply k g
        PMF.pure (r.1,((t,ot),r.2),zeroExtend ρ (Size P Sid)))
    (q : QOp W ⊕ (Σ i, FullPublicL P Sid K i ↪ W))
    (s : Local P Sid × CondDevice W Ref)
    (hs : s.1.2.tables = table ∨ (s.1.2.registered sid).isSome) :
    (QMachine.closedCall (pureProgram sid table request reply) W Ref q s).map
      (fun (r,u) => (r,extendState t u)) =
      QMachine.closedCall (publicProgram sid init Y κ) W Ref q (extendState t s) := by
  let M₀ := pureProgram sid table request reply
  let M₁ := publicProgram sid init Y κ
  rcases s with ⟨⟨⟨⟨⟩,ot⟩,g⟩,ρ⟩
  let s₀ : Local P Sid := (((),ot),g)
  let s₁ : Data P Sid Tape := ((t,ot),g)
  let σ := zeroExtend ρ (Size P Sid)
  rcases q with op | ⟨q,e⟩
  · erw [QMachine.closedCall_inl M₀ op (s₀,ρ), QMachine.closedCall_inl M₁ op (s₁,σ), PMF.map_comp]
    have h := closedDevice_extend (P := P) (Sid := Sid) op ρ
    have mid := congrArg (PMF.map (fun p : QDevice W op × PhysDevice P Sid W Ref =>
      (p.1,s₁,p.2))) h
    rw [PMF.map_comp] at mid
    exact mid
  rcases q with (⟨i,x⟩ | k) | q
  · have h₀ := cond_party sid table request reply i x s₀
    have h₁ := phys_party sid init Y κ i x s₁
    by_cases h : i ∈ WriteExecution.receiverCorrupt
    · simp only [h,ite_true] at h₀ h₁
      have hc₀ := closedCall_pure M₀ (.inl (.inl (i,x))) e s₀ s₀ none ρ h₀
      have hc₁ := closedCall_pure M₁ (.inl (.inl (i,x))) e s₁ s₁ none σ h₁
      erw [hc₀,hc₁,PMF.pure_map]
      rfl
    · simp only [h,ite_false] at h₀ h₁
      let u := inputStep i x ot
      have hc₀ := closedCall_pure M₀ (.inl (.inl (i,x))) e s₀ (((),u.2),g) u.1 ρ h₀
      have hc₁ := closedCall_pure M₁ (.inl (.inl (i,x))) e s₁ ((t,u.2),g) u.1 σ h₁
      erw [hc₀,hc₁,PMF.pure_map]
      rfl
  · let u := ReceiverHybridBridge.fire sid request reply k g
    have hc := closedCall_pure M₀ (.inl (.inr k)) e s₀ (((),ot),u.2) u.1 ρ
      (cond_key sid table request reply s₀ k)
    erw [hc,PMF.pure_map]
    exact (trigger k e ot g ρ hs).symm
  · cases q
    let U := xorGate (answer (layout P Sid) g)
    have hc₀ := closedCall_gate M₀ (.inr .eval) e (Function.Embedding.refl _) U s₀ () ρ
      (cond_public sid table request reply s₀)
    have hc₁ := closedCall_gate M₁ (.inr .eval) e (Function.Embedding.refl _) U s₁ () σ
      (phys_public sid init Y κ s₁)
    erw [hc₀,hc₁,PMF.map_comp]
    let op : QOp W := ⟨_,(Function.Embedding.refl _).trans e,.unitary U⟩
    have h := closedDevice_extend (P := P) (Sid := Sid) op ρ
    have mid := congrArg (PMF.map (fun p : QDevice W op × PhysDevice P Sid W Ref =>
      ((),s₁,p.2))) h
    rw [PMF.map_comp] at mid
    exact mid

set_option maxHeartbeats 1800000 in
/-- Assuming the concrete physical trigger's closed-call equation, all
adaptive observations agree with the conditioned public scheduler. The
only invariant needed after the trigger is its registration or the old bank. -/
theorem conditioned_run_of_trigger (prog : Bool) (sid : Sid) (init : ProbComp Tape)
    (coins : Tape → SendCoins P) (digest : Tape → BitVec P.wb) (table : Sid → FixedTables.Tables P)
    (t : Tape) (dflt : P.Table) (κ : ℕ)
    (Z : ProbOracleComp (QPorts W (FullPublicL P Sid P.Flight1) (PublicExportSpec P P.Flight1 (KeyReply P))) α)
    (ρ : DeviceState (Wires.card W) Ref Unit)
    (trigger : ∀ (k : P.Flight1) (e : Empty ↪ W) (ot : BatchState P) (g : State P Sid) (σ : CondDevice W Ref),
      QMachine.closedCall (publicProgram sid init (honestActions prog dflt coins digest) κ)
        W Ref (.inr ⟨.inl (.inr k),e⟩) (((t,ot),g),zeroExtend σ (Size P Sid)) =
      (ProbOracleComp.runWith (algebraic sid) (honestActions prog dflt coins digest t k) g).map
        (fun (r,g') => (r,((t,ot),g'),zeroExtend σ (Size P Sid)))) :
    let D : ReceiverProgramming.Draw P Sid := ⟨table,coins t,(table sid).bind,digest t⟩
    (ProbOracleComp.runWith (QMachine.closedCall (publicProgram sid init
      (honestActions prog dflt coins digest) κ) W Ref) Z
        (((t,{}),{tables := table}),zeroExtend ρ (Size P Sid))).map Prod.fst =
      (pureProgram sid table (ReceiverProgramming.source prog sid D (coins t).η)
        (ReceiverProgramming.release prog sid D (coins t).η)).run Z ρ := by
  let D : ReceiverProgramming.Draw P Sid := ⟨table,coins t,(table sid).bind,digest t⟩
  let request := ReceiverProgramming.source prog sid D (coins t).η
  let reply := ReceiverProgramming.release prog sid D (coins t).η
  have ht (k : P.Flight1) (e : Empty ↪ W) (ot : BatchState P) (g : State P Sid) (σ : CondDevice W Ref)
      (hg : g.tables = table ∨ (g.registered sid).isSome) :
      QMachine.closedCall (publicProgram sid init (honestActions prog dflt coins digest) κ) W Ref
        (.inr ⟨.inl (.inr k),e⟩) (((t,ot),g),zeroExtend σ (Size P Sid)) =
        let r := ReceiverHybridBridge.fire sid request reply k g
        PMF.pure (r.1,((t,ot),r.2),zeroExtend σ (Size P Sid)) := by
    rw [trigger]
    unfold honestActions
    have eη : {coins t with η := (coins t).η} = coins t := by cases coins t; rfl
    have hv := ReceiverHonestProgram.program_eval_fixed prog sid g D (coins t).η dflt k hg
    change ProbOracleComp.runWith (algebraic sid)
      (ReceiverHonestProgram.program prog {coins t with η := (coins t).η} (digest t) dflt k) g = _ at hv
    rw [eη] at hv
    erw [hv, PMF.pure_map]
    rfl
  change _ = (pureProgram sid table request reply).run Z ρ
  rw [QMachine.run_eq_closedCall]
  change _ = (PMF.pure ((((),{}),{tables := table}) : Local P Sid)).bind _
  erw [PMF.pure_bind]
  change _ = (ProbOracleComp.runWith _ Z (_,zeroExtend ρ 0)).map Prod.fst
  rw [zeroExtend_none]
  exact (adaptive_run_fixed sid init (honestActions prog dflt coins digest) table request reply κ t Z ρ
    (fun s => s.2.tables = table ∨ (s.2.registered sid).isSome) (((),{}),{tables := table})
    (Or.inl rfl) (preserve_tables_or_spent sid table request reply)
    (step_extend sid init (honestActions prog dflt coins digest) table request reply κ t ht)).symm

/-- For a fixed private tape and sampled public bank, the physical stock
execution with live reads has the exact output law of the conditioned
scheduler. The environment may interleave arbitrary operations. -/
theorem conditioned_run (prog : Bool) (sid : Sid) (init : ProbComp Tape)
    (coins : Tape → SendCoins P) (digest : Tape → BitVec P.wb) (table : Sid → FixedTables.Tables P)
    (t : Tape) (dflt : P.Table) (κ : ℕ)
    (Z : ProbOracleComp (QPorts W (FullPublicL P Sid P.Flight1) (PublicExportSpec P P.Flight1 (KeyReply P))) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    let D : ReceiverProgramming.Draw P Sid := ⟨table,coins t,(table sid).bind,digest t⟩
    (ProbOracleComp.runWith (QMachine.closedCall (publicProgram sid init
      (honestActions prog dflt coins digest) κ) W Ref) Z
        (((t,{}),{tables := table}),zeroExtend ρ (Size P Sid))).map Prod.fst =
      (pureProgram sid table (ReceiverProgramming.source prog sid D (coins t).η)
        (ReceiverProgramming.release prog sid D (coins t).η)).run Z ρ := by
  apply conditioned_run_of_trigger
  intro k e ot g σ
  exact closedCall_programReader sid init (honestActions prog dflt coins digest) κ t k e ot g σ

end Closed
end EchoOT.BatchOT.Global.ReceiverIndependentProgramming
