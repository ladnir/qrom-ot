import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Circuit
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Lowering
import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleLayout
import CslibFrontier.Computability.Circuit.Quantum.Classical

/-! # Loading a basis word using elementary gates -/

noncomputable section
namespace QromOT.BatchOT.Global.BasisGates

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open OracleLayout GateCode

variable {W ι : Type} {n : ℕ} {L I : ι → Type}

def one (w : W) : Fin 1 ↪ W :=
  ⟨fun _ => w, fun i j _ => Subsingleton.elim i j⟩

def emit (e : Fin n ↪ W) : List (Fin n) → ProbOracleComp (QPorts W L I) Unit
  | [] => pure ()
  | i :: l => ProbOracleComp.query (spec := QPorts W L I)
      (.inl ⟨1, one (e i), .unitary Gate.not⟩) >>= fun _ => emit e l

/-- XOR the given word into the selected register. -/
def load (e : Fin n ↪ W) (v : Fin n → Bool) : ProbOracleComp (QPorts W L I) Unit :=
  emit e ((List.finRange n).filter v)

theorem elementary_not : Elementary Gate.not := by
  exact ⟨1, ⟨false, ⟨false, 0, []⟩⟩, ⟨1, Gate.not, Function.Embedding.refl _⟩,
    by simp [PhaseGateCode.toPlacedGate?, GateCode.toPlacedGate?]
       exact Function.Embedding.ext fun i => Subsingleton.elim _ _, rfl⟩

theorem load_elementary (e : Fin n ↪ W) (v : Fin n → Bool) :
    OracleComp.QueriesSatisfy IsElementaryReq (load (L := L) (I := I) e v) := by
  unfold load
  generalize (List.finRange n).filter v = l
  induction l with
  | nil => exact .pure _
  | cons i l ih =>
    rw [emit]
    exact .bind (by apply OracleComp.QueriesSatisfy.liftBind_iff.mpr
                    exact ⟨elementary_not, fun _ => .pure _⟩) (fun _ => ih)

theorem load_count (e : Fin n ↪ W) (v : Fin n → Bool) :
    OracleComp.IsQueryBounded (load (L := L) (I := I) e v) n := by
  have h (l : List (Fin n)) :
      OracleComp.IsQueryBounded (emit (L := L) (I := I) e l) l.length := by
    induction l with
    | nil => exact .pure _ _
    | cons i l ih =>
      rw [emit, List.length_cons, Nat.add_comm]
      exact .bind (by apply OracleComp.IsCostBounded.liftBind_iff.mpr; exact ⟨le_rfl, fun _ => .pure _ _⟩) (fun _ => ih)
  exact (h _).mono (by simpa using List.length_filter_le v (List.finRange n))

open Cslib.Quantum.CompressedOracle

theorem matrix_load {n r : ℕ} (p : Fin r ↪ Fin n) (h : Fin r → Bool) :
    (Circuit.ofCodes n (flipCodes (((List.finRange r).filter h).map fun i => (p i).val))).matrix =
      place p (xorConstGate h) := by
  classical
  let s := ((List.finRange r).filter h).map fun i => (p i).val
  have hnd : s.Nodup := (List.nodup_finRange r).filter h |>.map
    (Fin.val_injective.comp p.injective)
  have hvalid : ∀ j ∈ s, j < n := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    exact (p i).isLt
  have hs (j : Fin n) : j.val ∈ s ↔ ∃ i, p i = j ∧ h i = true := by
    simp only [s, List.mem_map, List.mem_filter, List.mem_finRange, true_and, Fin.ext_iff]
    exact exists_congr fun i => and_comm
  apply Subtype.ext
  ext y x
  rw [← Circuit.eval_ket_apply]
  change (Circuit.run (Circuit.ofCodes n (flipCodes s)) x).ofLp y = _
  rw [Circuit.run_ofCodes (isClassical_flipCodes hvalid), ket_apply]
  rw [place_apply]
  change _ = if (∀ j, (¬∃ i, p i = j) → y j = x j) then
    xorMat h (y ∘ p) (x ∘ p) else 0
  rw [xorMat_apply]
  have hbit (j : Fin n) : classicalRun (flipCodes s) x j = (x j ^^ decide (j.val ∈ s)) := by
    simpa only [readBit_of_lt _ j.isLt] using readBit_classicalRun_flipCodes hnd hvalid x j.val
  have hout (j : Fin n) (hj : ¬∃ i, p i = j) : classicalRun (flipCodes s) x j = x j := by
    rw [hbit, decide_eq_false (fun h => let ⟨i, hi, _⟩ := (hs j).mp h; hj ⟨i, hi⟩)]
    exact Bool.xor_false _
  have hin (i : Fin r) : classicalRun (flipCodes s) x (p i) = (x (p i) ^^ h i) := by
    rw [hbit]
    congr 1
    simp [hs, p.injective.eq_iff]
  have hiff : y = classicalRun (flipCodes s) x ↔
      (∀ j, (¬∃ i, p i = j) → y j = x j) ∧ (fun i => y (p i) ^^ h i) = x ∘ p := by
    constructor
    · rintro rfl
      refine ⟨hout, funext fun i => ?_⟩
      change (classicalRun (flipCodes s) x (p i) ^^ h i) = x (p i)
      rw [hin]
      cases x (p i) <;> cases h i <;> rfl
    · rintro ⟨ho, hi⟩
      funext j
      by_cases hj : ∃ i, p i = j
      · obtain ⟨i, rfl⟩ := hj
        rw [hin]
        have hi' := congrFun hi i
        change (y (p i) ^^ h i) = x (p i) at hi'
        cases hy : y (p i) <;> cases hh : h i <;> cases hx : x (p i) <;>
          simp [hy, hh, hx] at hi' ⊢
      · rw [hout j hj, ho j hj]
  split_ifs <;> simp_all

variable [Wires W] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

private theorem run_emit (e : Fin n ↪ W) (l : List (Fin n))
    (s : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler W) (emit e l) s =
      pure ((), s.evolve (Circuit.ofCodes (Wires.card W)
        (flipCodes (l.map fun i => (Wires.equiv (W := W) (e i)).val))).matrix) := by
  induction l generalizing s with
  | nil => simp [emit, flipCodes, Circuit.ofCodes, ProbOracleComp.runWith_pure]
  | cons i l ih =>
    rw [emit, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, closedHandler_unitary,
      PMF.pure_bind, ih]
    let j := Wires.equiv (W := W) (e i)
    have hj : GateCode.toPlacedGate? (Wires.card W) ⟨false, j.val, []⟩ =
        some ⟨1, Gate.not, (one (e i)).trans (Wires.equiv (W := W)).toEmbedding⟩ := by
      simp only [GateCode.toPlacedGate?, dite_eq_left j.isLt]
      congr 2
      exact Function.Embedding.ext fun i => by fin_cases i; rfl
    unfold j at hj
    simp only [flipCodes, List.map_cons, Circuit.ofCodes, List.filterMap_cons, hj,
      Circuit.matrix_cons, PlacedGate.matrix, DeviceState.evolve_mul]

/-- The elementary sequence realizes the wide unitary on an arbitrary input
including the full external reference. -/
theorem run_load (e : Fin n ↪ W) (v : Fin n → Bool)
    (s : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler W) (load e v) s =
      closedHandler W (.inl ⟨n, e, .unitary (xorConstGate v)⟩) s := by
  rw [load, run_emit, closedHandler_unitary, ← matrix_load]
  rfl

end QromOT.BatchOT.Global.BasisGates
