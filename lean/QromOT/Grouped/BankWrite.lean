module

public import QromOT.Grouped.FirstBank
public import QromOT.Grouped.PadGlobal

/-! # The authenticated programming request for a simulated first message -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open scoped Classical

namespace Slice
variable {X I Y : Type} {V : X → Type} [DecidableEq X]
  (A : Slice V I Y) {m : ℕ} (e : I ≃ Fin m) (v : I → Y)

def assignments (xs : List I) : Writes V :=
  xs.map fun i => ⟨A.cell i, (A.code i).symm (v i)⟩

/-- The writes of all cells, in the order of the enumeration `e`. -/
def writes := A.assignments v (List.ofFn e.symm)

omit [DecidableEq X] in
theorem length : (A.writes e v).length = m := by
  simp [writes,assignments]

theorem absent (x : X) (h : ∀ i, A.cell i ≠ x) (xs : List I) :
    (A.assignments v xs).dlookup x = none := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [assignments,List.map_cons,List.dlookup_cons_ne _ _ (Ne.symm (h i))]
    exact ih

theorem present (i : I) (xs : List I) (h : i ∈ xs) :
    (A.assignments v xs).dlookup (A.cell i) = some ((A.code i).symm (v i)) := by
  induction xs with
  | nil => simp at h
  | cons j xs ih =>
    by_cases e : i = j
    · subst j; simp [assignments]
    · have ne : A.cell i ≠ A.cell j := fun w => e (A.cell.injective w)
      rw [assignments,List.map_cons,List.dlookup_cons_ne _ _ ne]
      exact ih ((List.mem_cons.mp h).resolve_left e)

theorem lookup (T : Table V) (x : X) :
    ((A.writes e v).dlookup x).getD (T x) = A.write T v x := by
  by_cases h : ∃ i, A.cell i = x
  · obtain ⟨i,rfl⟩ := h
    rw [writes,present _ _ _ _ (List.mem_ofFn.mpr ⟨e i, e.symm_apply_apply i⟩),at_cell]
    rfl
  rw [writes,absent _ _ _ (not_exists.mp h),miss _ _ _ (not_exists.mp h)]
  rfl

end Slice

namespace Shape.Encoding
variable {P : Params} {S : Shape P} {Sid : Type} [DecidableEq Sid]
  (sid : Sid) (st : State Sid S.Value) (k : S.First) (z : S.Masks) (K : S.Keys)

/-- The bank cells `(group, branch)` in a fixed order. -/
def enumIndex : S.Index ≃ Fin (Fintype.card S.G * Fintype.card S.A) := enumProd S.enumG S.enumA

def writes : Writes S.Value :=
  (outerBank z).writes enumIndex (prescribe k z K).2 ++
    (innerBank k).writes enumIndex (prescribe k z K).1

theorem writes_length : (writes k z K).length = 2 * Fintype.card S.G * Fintype.card S.A := by
  simp only [writes,List.length_append,Slice.length,two_mul,add_mul]

def writeFirst : State Sid S.Value :=
  (st.program (.component (⟨sid,none⟩ : Position Sid 2)) (writes k z K)).2

theorem local_first :
    localTable sid (writeFirst sid st k z K) = program k z (localTable sid st) K := by
  funext x
  unfold program put
  rw [← Slice.lookup, ← Slice.lookup]
  unfold localTable writeFirst writes
  rw [State.lookup_program,ite_eq_left rfl,List.dlookup_append]
  cases ((outerBank z).writes enumIndex (prescribe k z K).2).dlookup x <;> rfl

end Shape.Encoding
end QromOT.BatchOT.Grouped
