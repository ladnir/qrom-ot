import QromOT.Grouped.RealRun
import QromOT.Grouped.Globals

/-! # X4d: the programmed cache as a list

The global oracle state `State Sid S.Value` of the plain real run is a fixed base table and a
classical write state (one partial table per session). The direct machine keeps the writes as a
list, newest first, read by first match (`List.dlookup`): programming from the functionality
position of session `i` prepends the batch, tagged with `i`. This file shows that the list
represents the write state (`CacheList.writes`) and that programming commutes with the
representation (`CacheList.program_writes`).

* `CacheList S Sid`: the list of programmed cells.
* `CacheList.lift i w`: a write batch of session `i` as cells.
* `CacheList.program c w cache`: the classical programming step on the list.
* `CacheList.lookup base cache p`: the first match in the cache, else the base table.
* `CacheList.state base cache`: the represented global state `⟨base, cache.writes⟩`.
-/

noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Direct

open Cslib Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.GlobalPort (Caller)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding

variable {P : Params} {S : Shape P} {Sid : Type} [DecidableEq Sid]

/-- **The programmed cache**: every accepted write, newest first. -/
abbrev CacheList (S : Shape P) (Sid : Type) := List (Σ p : Sid × S.Address, S.Value p.2)

namespace CacheList

/-- A write batch of session `i`, as tagged cells in batch order. -/
def lift (i : Sid) (w : Writes S.Value) : CacheList S Sid :=
  w.map fun e => ⟨(i, e.1), e.2⟩

theorem dlookup_lift_self (i : Sid) (w : Writes S.Value) (x : S.Address) :
    (lift i w).dlookup (i, x) = w.dlookup x := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rcases e with ⟨y, v⟩
    by_cases h : x = y
    · subst h
      exact (List.dlookup_cons_eq _ _ _).trans (List.dlookup_cons_eq _ _ _).symm
    · have h' : (i, x) ≠ (i, y) := fun e => h (Prod.mk.inj e).2
      exact (List.dlookup_cons_ne _ ⟨(i, y), v⟩ h').trans
        (ih.trans (List.dlookup_cons_ne _ ⟨y, v⟩ h).symm)

theorem dlookup_lift_ne {i j : Sid} (h : j ≠ i) (w : Writes S.Value) (x : S.Address) :
    (lift i w).dlookup (j, x) = none := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    have h' : (j, x) ≠ (i, e.1) := fun e => h (Prod.mk.inj e).1
    exact (List.dlookup_cons_ne _ ⟨(i, e.1), e.2⟩ h').trans ih

/-- The write state represented by a cache: the first match of each cell. -/
def writes (cache : CacheList S Sid) : ProgrammableRO.State Sid S.Value :=
  ⟨fun j x => cache.dlookup (j, x)⟩

@[simp] theorem writes_nil : writes ([] : CacheList S Sid) = ProgrammableRO.empty := rfl

/-- **Programming on the list**: a batch from the functionality position of session `i` is
accepted and prepended; every other caller is refused. -/
def program (c : Caller (Position Sid 2)) (w : Writes S.Value) (cache : CacheList S Sid) :
    Bool × CacheList S Sid :=
  match c with
  | .component ⟨i, none⟩ => (true, lift i w ++ cache)
  | _ => (false, cache)

omit [DecidableEq Sid] in
@[simp] theorem program_component (i : Sid) (w : Writes S.Value) (cache : CacheList S Sid) :
    program (.component ⟨i, none⟩) w cache = (true, lift i w ++ cache) := rfl

omit [DecidableEq Sid] in
/-- **Growth**: a write adds at most the length of its batch. -/
theorem length_program (c : Caller (Position Sid 2)) (w : Writes S.Value)
    (cache : CacheList S Sid) : (program c w cache).2.length ≤ cache.length + w.length := by
  rcases c with _ | _ | ⟨i, _ | _⟩
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_right _ _
  · change (lift i w ++ cache).length ≤ _
    rw [List.length_append, lift, List.length_map, Nat.add_comm]
  · exact Nat.le_add_right _ _

theorem writes_commit (i : Sid) (w : Writes S.Value) (cache : CacheList S Sid) :
    writes (lift i w ++ cache) = ProgrammableRO.commit i w (writes cache) := by
  change (⟨_⟩ : ProgrammableRO.State Sid S.Value) = ⟨_⟩
  congr 1
  funext j x
  by_cases h : j = i
  · subst h
    rw [Function.update_self, ProgrammableRO.patch_apply, List.dlookup_append,
      dlookup_lift_self]
    rfl
  · rw [Function.update_of_ne h, List.dlookup_append, dlookup_lift_ne h]
    rfl

/-- **Programming commutes with the representation.** -/
theorem program_writes (c : Caller (Position Sid 2)) (w : Writes S.Value)
    (cache : CacheList S Sid) :
    ProgrammableRO.program c w (writes cache) =
      ((program c w cache).1, writes (program c w cache).2) := by
  rcases c with _ | _ | ⟨i, _ | _⟩ <;> try rfl
  exact congrArg (Prod.mk true) (writes_commit i w cache).symm

/-- The value of a cell: the newest cached write, else the base table. -/
def lookup (base : Base S Sid) (cache : CacheList S Sid) (p : Sid × S.Address) : S.Value p.2 :=
  (cache.dlookup p).getD (base p)

/-- The global oracle state represented by a base table and a cache. -/
def state (base : Base S Sid) (cache : CacheList S Sid) :
    Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO.State Sid S.Value :=
  ⟨base, writes cache⟩

theorem state_lookup (base : Base S Sid) (cache : CacheList S Sid) (p : Sid × S.Address) :
    (state base cache).lookup p = lookup base cache p := rfl

theorem state_nil (sid : Sid) (B : Base S Sid) (T : S.Table) :
    state (patchBase sid B T) [] = fresh sid B T := rfl

end CacheList

end QromOT.BatchOT.Grouped.Lattice.Certified.Direct
