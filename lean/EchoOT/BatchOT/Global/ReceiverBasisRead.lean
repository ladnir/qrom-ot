import EchoOT.BatchOT.Global.GlobalLayout
import EchoOT.BatchOT.Global.WriteExecution
import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleLayout

/-! # Executable reads through the shared public XOR interface -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverBasisRead

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Programmable SessionRouting GlobalLayout OracleLayout

variable {a b : ℕ} {W : Type}

/-- Load an address into private zero scratch, lend the scratch to the public
query, then measure and clear scratch using the measured word. -/
def readWord {ι : Type} {Spec : ι → Type} (e : Fin (a+b) ↪ W) (addr : Word a)
    (device : (op : QOp W) → ProbOracleComp Spec (QDevice W op)) (eval : ProbOracleComp Spec Unit) :
    ProbOracleComp Spec (Word b) := do
  device ⟨a+b,e,.unitary (xorConstGate (Fin.append addr 0))⟩
  eval
  let measured ← device ⟨a+b,e,.measure⟩
  device ⟨a+b,e,.unitary (xorConstGate measured)⟩
  return xorOutput measured

/-- The only external call is to the ordinary public setup port on `e`. -/
def readPublic {Other : Type} {OtherL : Other → Type} {OtherSpec : Other → Type}
    (e : Fin (a+b) ↪ W) (addr : Word a) :
    ProbOracleComp (QPorts W (Sum.elim OtherL (PublicLend a b)) (OtherSpec ⊕ₒ PublicSpec)) (Word b) :=
  readWord e addr
    (fun op => ProbOracleComp.query (spec := QPorts W (Sum.elim OtherL (PublicLend a b))
      (OtherSpec ⊕ₒ PublicSpec)) (.inl op))
    (ProbOracleComp.query (spec := QPorts W (Sum.elim OtherL (PublicLend a b))
      (OtherSpec ⊕ₒ PublicSpec)) (.inr ⟨.inr .eval,e⟩))

variable {P : Params} {Sid : Type} [Session Sid]

/-- Recover the native response wires of a canonical public answer. -/
def nativeWord (h : HashPort) (out : Word (answerBits P)) : Word (h.outputBits P) :=
  xorInput (out ∘ (layout P Sid).wires h)

@[simp] theorem nativeWord_pad (h : HashPort) (out : Word (h.outputBits P)) :
    nativeWord (Sid := Sid) h (pad (Sid := Sid) h out) = out := by
  have e : pad (Sid := Sid) h out ∘ (layout P Sid).wires h =
      Fin.append out (0 : Word ((layout P Sid).extra h)) := by
    funext i
    simp [pad]
  rw [nativeWord,e,xorInput_append]

theorem nativeWord_answer (st : State P Sid) (sid : Sid) (h : HashPort) (x : Word (h.inputBits P)) :
    nativeWord (Sid := Sid) h (answer (layout P Sid) st (encode sid h x)) = portAnswer (st.tables sid) h x := by
  rw [answer_encode, nativeWord_pad]

section Spectator

open Matrix
open scoped Kronecker

variable {m n : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]

private def appendIndex (u : Word n) (x : Word m × Ref) : Word (m+n) × Ref :=
  (Fin.append x.1 u,x.2)

/-- The spectator's arbitrary joint state with a known scratch word appended. -/
def appendBasis (ρ : DeviceState m Ref Unit) (u : Word n) : DeviceState (m+n) Ref Unit :=
  ⟨densityConj (embedMatrix (appendIndex u)) ρ.density,
    ρ.isDensityMatrix.densityConj (embedMatrix_isometry (by
      rintro ⟨x,r⟩ ⟨y,s⟩ h
      have h1 := congrArg (xorInput ∘ Prod.fst) h
      have h2 := congrArg Prod.snd h
      simp [appendIndex] at h1 h2
      exact Prod.ext h1 h2)), ()⟩

@[simp] theorem appendBasis_zero (ρ : DeviceState m Ref Unit) :
    appendBasis ρ (0 : Word n) = zeroExtend ρ n := rfl

private theorem castAdd_off (i : Fin m) : ¬∃ j : Fin n, Fin.natAdd m j = Fin.castAdd n i := by
  rintro ⟨j,e⟩
  have he := congrArg Fin.val e
  simp at he
  omega

private theorem place_append_col (U : Gate n) (u v : Word n)
    (hU : ∀ w, (U : Matrix _ _ ℂ) w u = if w = v then 1 else 0) (x : Word m) (y : Word (m+n)) :
    (place (Fin.natAddEmb m) U : Matrix _ _ ℂ) y (Fin.append x u) =
      if y = Fin.append x v then 1 else 0 := by
  have he : Fin.append x u ∘ Fin.natAddEmb m = u := by
    funext i
    exact Fin.append_right x u i
  rw [place_apply,he,hU]
  split_ifs with hoff hon hy hy
  · rfl
  · exfalso
    apply hy
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [hoff _ (castAdd_off i), Fin.append_left, Fin.append_left]
    · exact (congrFun hon _).trans (Fin.append_right x v _).symm
  · subst y
    exfalso
    exact hon (funext fun i => Fin.append_right x v i)
  · rfl
  · subst y
    exfalso
    apply hoff
    intro j off
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j off
    · intro _
      rw [Fin.append_left,Fin.append_left]
    · intro no
      exact (no ⟨i,rfl⟩).elim
  · rfl

/-- Applying a gate with a definite output on the dedicated scratch leaves
the whole spectator density matrix, including its reference, untouched. -/
theorem appendBasis_evolve (ρ : DeviceState m Ref Unit) (U : Gate n) (u v : Word n)
    (hU : ∀ w, (U : Matrix _ _ ℂ) w u = if w = v then 1 else 0) :
    (appendBasis ρ u).evolve (place (Fin.natAddEmb m) U) = appendBasis ρ v := by
  apply DeviceState.ext
  · rw [DeviceState.evolve_density]
    change densityConj (((place (Fin.natAddEmb m) U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)))
      (densityConj (embedMatrix (appendIndex u)) ρ.density) =
      densityConj (embedMatrix (appendIndex v)) ρ.density
    rw [← densityConj_mul]
    have hm : ((place (Fin.natAddEmb m) U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Ref Ref ℂ)) *
        embedMatrix (appendIndex (m := m) u) = embedMatrix (appendIndex (m := m) v) := by
      apply Matrix.ext
      rintro ⟨y,s⟩ ⟨x,r⟩
      erw [Matrix.mul_apply]
      simp only [embedMatrix, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [appendIndex, Matrix.kronecker_apply, place_append_col U u v hU, Matrix.one_apply]
      by_cases hs : s = r <;> simp [appendIndex,hs]
    erw [hm]
  · rfl

omit [Fintype Ref] [DecidableEq Ref] in
private theorem appendIndex_read (u : Word n) (x : Word m × Ref) :
    (appendIndex u x).1 ∘ Fin.natAddEmb m = u :=
  funext fun i => Fin.append_right x.1 u i

omit [Fintype Ref] in
private theorem appendIndex_embed_zero (u : Word n) (x : Word (m+n) × Ref)
    (h : x.1 ∘ Fin.natAddEmb m ≠ u) (j : Word m × Ref) : embedMatrix (appendIndex u) x j = 0 := by
  apply ite_eq_right
  intro e
  exact h (e ▸ appendIndex_read u j)

/-- Measuring the scratch deterministically returns its word and preserves
every density-matrix entry of the spectator and reference. -/
theorem appendBasis_measure (ρ : DeviceState m Ref Unit) (u : Word n) :
    (appendBasis ρ u).measure (fun x => x ∘ Fin.natAddEmb m) = PMF.pure (u,appendBasis ρ u) := by
  apply DeviceState.measure_eq_pure_of_branch
  apply Matrix.ext
  intro x y
  rw [classicalDensityBranch_apply]
  change (if x.1 ∘ Fin.natAddEmb m = u ∧ y.1 ∘ Fin.natAddEmb m = u then _ else 0) = _
  by_cases hx : x.1 ∘ Fin.natAddEmb m = u <;> by_cases hy : y.1 ∘ Fin.natAddEmb m = u
  · simp [hx,hy]
  all_goals
    simp only [hx,hy, false_and, and_false, ite_false]
    symm
    change densityConj (embedMatrix (appendIndex u)) ρ.density x y = 0
    rw [densityConj_apply, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    first
    | simp only [Matrix.conjTranspose_apply, appendIndex_embed_zero u y hy, star_zero, mul_zero]
    | rw [Matrix.mul_apply]
      simp only [appendIndex_embed_zero u x hx, zero_mul, Finset.sum_const_zero]

open Cslib.Quantum.CompressedOracle

theorem appendBasis_load (ρ : DeviceState m Ref Unit) (u : Word n) :
    (zeroExtend ρ n).evolve (place (Fin.natAddEmb m) (xorConstGate u)) = appendBasis ρ u := by
  rw [← appendBasis_zero]
  apply appendBasis_evolve
  intro w
  change xorMat u w (fun _ => false) = _
  rw [xorMat_apply_zero]
  exact if_congr eq_comm rfl rfl

theorem appendBasis_clear (ρ : DeviceState m Ref Unit) (u : Word n) :
    (appendBasis ρ u).evolve (place (Fin.natAddEmb m) (xorConstGate u)) = zeroExtend ρ n := by
  rw [← appendBasis_zero]
  apply appendBasis_evolve
  intro w
  change xorMat u w u = _
  rw [xorMat_apply]
  refine if_congr ?_ rfl rfl
  simp only [funext_iff, Pi.zero_apply]
  exact forall_congr' fun i => by cases w i <;> cases u i <;> decide

theorem appendBasis_xor (ρ : DeviceState m Ref Unit) (f : Word a → Word b) (u : Word (a+b)) :
    (appendBasis ρ u).evolve (place (Fin.natAddEmb m) (xorGate f)) = appendBasis ρ (xorMap f u) :=
  appendBasis_evolve ρ _ _ _ (fun w => xorGate_apply f w u)

open WriteExecution (evalOn)

private def closedDevice (op : QOp W) : ProbOracleComp (ClosedPorts W) (QDevice W op) :=
  ProbOracleComp.query (spec := ClosedPorts W) (.inl op)

/-- The concrete local circuit after resolution of the public import. -/
def closedRead (e : Fin (a+b) ↪ W) (addr : Word a) (f : Word a → Word b) :=
  readWord e addr closedDevice (evalOn e (xorGate f))

/-- The prepare/read/measure/reset circuit returns the answer with certainty.
It restores scratch to zero and preserves the input state of the entire
spectator, even when that state is mixed or entangled with its reference. -/
theorem run_closedRead (ρ : DeviceState m Ref Unit) (addr : Word a) (f : Word a → Word b) :
    ProbOracleComp.runWith (closedHandler (Fin (m+(a+b))))
      (closedRead (Fin.natAddEmb m) addr f) (zeroExtend ρ (a+b)) =
      PMF.pure (f addr,zeroExtend ρ (a+b)) := by
  simp only [closedRead, readWord, closedDevice, evalOn, ProbOracleComp.runWith_bind]
  erw [ProbOracleComp.runWith_query, closedHandler_unitary, PMF.pure_bind]
  erw [appendBasis_load]
  erw [ProbOracleComp.runWith_query, closedHandler_unitary, PMF.pure_bind]
  erw [appendBasis_xor]
  erw [ProbOracleComp.runWith_query, closedHandler_measure, appendBasis_measure, PMF.pure_bind]
  erw [ProbOracleComp.runWith_query, closedHandler_unitary, PMF.pure_bind]
  erw [appendBasis_clear, ProbOracleComp.runWith_pure]
  simp [xorMap]

variable [DecidableEq Sid]

/-- The actual resource's evaluation activation placed onto the caller's
scratch, with the classical setup state passed through the activation. -/
def resourceEval (L : FourPort.Layout P Sid a b) (sample : ProbComp (Sid → FixedTables.Tables P))
    (st : State P Sid) (e : Fin (a+b) ↪ W) :=
  ProbOracleComp.simulate (wireMap ((Equiv.emptySum Empty (Fin (a+b))).toEmbedding.trans e))
    (((resource L sample).handle (.inl .eval)).run st)

omit [Session Sid] in
theorem resourceEval_gate (L : FourPort.Layout P Sid a b) (sample : ProbComp (Sid → FixedTables.Tables P))
    (st : State P Sid) (e : Fin (a+b) ↪ W) :
    resourceEval L sample st e = (do
      evalOn e (xorGate (answer L st))
      pure ((),st)) := by
  rw [resourceEval, eval_handle]
  rfl

omit [Session Sid] in
/-- The same scratch reset and deterministic answer hold when executing the
actual public setup activation in place of an abstract XOR operation. -/
theorem run_resourceRead (L : FourPort.Layout P Sid a b) (sample : ProbComp (Sid → FixedTables.Tables P))
    (st : State P Sid) (ρ : DeviceState m Ref Unit) (addr : Word a) :
    ProbOracleComp.runWith (closedHandler (Fin (m+(a+b))))
      (readWord (Fin.natAddEmb m) addr closedDevice (Prod.fst <$> resourceEval L sample st (Fin.natAddEmb m)))
      (zeroExtend ρ (a+b)) = PMF.pure (answer L st addr,zeroExtend ρ (a+b)) := by
  rw [resourceEval_gate]
  simp only [map_bind, map_pure]
  have h : (do
      let _ ← evalOn (Fin.natAddEmb m) (xorGate (answer L st))
      pure ()) = evalOn (Fin.natAddEmb m) (xorGate (answer L st)) := by
    exact (bind_pure_comp _ _).trans (by simp)
  rw [h]
  exact run_closedRead ρ addr (answer L st)

/-- The canonical typed read recovers the selected table encoding from the
shared setup and returns the scratch to zero. -/
theorem run_resourceRead_native
    (sample : ProbComp (Sid → FixedTables.Tables P)) (st : State P Sid) (ρ : DeviceState m Ref Unit)
    (sid : Sid) (h : HashPort) (addr : Word (h.inputBits P)) :
    ProbOracleComp.runWith (closedHandler (Fin (m+(addressBits P Sid+answerBits P))))
      (nativeWord (Sid := Sid) h <$> readWord (Fin.natAddEmb m) (encode sid h addr) closedDevice
        (Prod.fst <$> resourceEval (layout P Sid) sample st (Fin.natAddEmb m)))
      (zeroExtend ρ (addressBits P Sid+answerBits P)) =
        PMF.pure (portAnswer (st.tables sid) h addr,zeroExtend ρ (addressBits P Sid+answerBits P)) := by
  rw [ProbOracleComp.runWith_map, run_resourceRead, PMF.pure_map, Prod.map_apply, nativeWord_answer]
  rfl

section ResolvePublic

variable {Other : Type} {OtherL : Other → Type} {OtherSpec : Other → Type}

/-- Resolve a caller's public import at the current resource state. The other
interface is supplied independently and is unused by the read circuit. -/
def resolvePublic (L : FourPort.Layout P Sid a b) (sample : ProbComp (Sid → FixedTables.Tables P))
    (st : State P Sid) (other : (q : Other) → (OtherL q ↪ W) → ProbOracleComp (ClosedPorts W) (OtherSpec q)) :
    (q : QOp W ⊕ (Σ g, Sum.elim OtherL (PublicLend a b) g ↪ W)) →
      ProbOracleComp (ClosedPorts W) (QPorts W (Sum.elim OtherL (PublicLend a b)) (OtherSpec ⊕ₒ PublicSpec) q)
  | .inl op => closedDevice op
  | .inr ⟨.inl q,e⟩ => other q e
  | .inr ⟨.inr .eval,e⟩ => Prod.fst <$> resourceEval L sample st e

omit [Session Sid] in
theorem simulate_readPublic (L : FourPort.Layout P Sid a b) (sample : ProbComp (Sid → FixedTables.Tables P))
    (st : State P Sid) (other : (q : Other) → (OtherL q ↪ W) → ProbOracleComp (ClosedPorts W) (OtherSpec q))
    (e : Fin (a+b) ↪ W) (addr : Word a) :
    ProbOracleComp.simulate (resolvePublic L sample st other) (readPublic e addr) =
      readWord e addr closedDevice (Prod.fst <$> resourceEval L sample st e) := by
  simp only [readPublic,readWord,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure,resolvePublic]

theorem run_readPublic_native (sample : ProbComp (Sid → FixedTables.Tables P))
    (st : State P Sid) (ρ : DeviceState m Ref Unit) (sid : Sid) (h : HashPort) (addr : Word (h.inputBits P))
    (other : (q : Other) → (OtherL q ↪ Fin (m+(addressBits P Sid+answerBits P))) →
      ProbOracleComp (ClosedPorts (Fin (m+(addressBits P Sid+answerBits P)))) (OtherSpec q)) :
    ProbOracleComp.runWith (closedHandler (Fin (m+(addressBits P Sid+answerBits P))))
      (ProbOracleComp.simulate (resolvePublic (layout P Sid) sample st other)
        (nativeWord (Sid := Sid) h <$> readPublic (Fin.natAddEmb m) (encode sid h addr)))
      (zeroExtend ρ (addressBits P Sid+answerBits P)) =
        PMF.pure (portAnswer (st.tables sid) h addr,zeroExtend ρ (addressBits P Sid+answerBits P)) := by
  rw [ProbOracleComp.simulate_map, simulate_readPublic, run_resourceRead_native]

end ResolvePublic

end Spectator

section TypedEncoding

theorem portAnswer_main_decode (T : FixedTables.Tables P) (x : P.Addr) :
    Function.partialInv (Compact.mainEnc P x) (portAnswer T .main (code P.Addr x)) = some (T.main x) := by
  simp only [portAnswer,mainFun,decode_code]
  exact Function.partialInv_left (Compact.mainEnc P x).injective (T.main x)

theorem portAnswer_bind_decode (T : FixedTables.Tables P) (x : P.Packet) :
    (bitVecEquiv P.wb).symm (portAnswer T .bind (code P.Packet x)) = T.bind x := by
  simp [portAnswer,bindFun]

theorem portAnswer_first_decode (T : FixedTables.Tables P) (x : P.Flight1) :
    (bitVecEquiv P.wb).symm (portAnswer T .first (code P.Flight1 x)) = T.first x := by
  simp [portAnswer,FS.onBits]

theorem portAnswer_challenge_decode (T : FixedTables.Tables P) (x : FS.Digests P) :
    decode P.Seed (portAnswer T .challenge (code (FS.Digests P) x)) = some (T.challenge x) := by
  simp [portAnswer,FS.onBits]

end TypedEncoding

end EchoOT.BatchOT.Global.ReceiverBasisRead
