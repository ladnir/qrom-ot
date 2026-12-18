import QromOT.Grouped.LatticeKey
import QromOT.Grouped.KeyChain

/-! # Charging one ordinary LWE test per column change -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice
open Cslib Cslib.Crypto QromOT.BatchOTq
open FS.Growing FS.Growing.Regev
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open Shape Shape.Switch
open scoped NNReal
variable (k : ℕ)

/-- This context is nonuniform advice for the reduction, never input
to the simulator. It contains a position and n row slots.
The entire oracle and the challenge coins are absent. -/
def context (f : Test (shape k)) : Context k := (column_bound k f).choose

def charge (f : Test (shape k)) : ℝ :=
  (n k : ℝ) * (↑(sampling k) + ↑(gaussianAdv k (wordTest k f (context k f))))

theorem column_le (f : Test (shape k)) : advantage (key k) f ≤ charge k f :=
  (column_bound k f).choose_spec

/-- Explicit list, in the order used in the public-key hybrid. -/
def tests (f : View (shape k)) (B : Finset (shape k).A) :
    List (shape k).A → List (Test (shape k))
  | [] => []
  | a :: l => test (key k) f (B ∪ l.toFinset) a :: tests f B l

theorem tests_length (f : View (shape k)) (B : Finset (shape k).A) (l : List (shape k).A) :
    (tests k f B l).length = l.length := by
  induction l <;> simp_all [tests]

theorem chain_le (f : View (shape k)) (B : Finset (shape k).A) (l : List (shape k).A) :
    chain (key k) f B l ≤ ((tests k f B l).map (charge k)).sum := by
  induction l with
  | nil => simp [chain,tests]
  | cons a l ih =>
    rw [chain,tests,List.map_cons,List.sum_cons]
    exact add_le_add (column_le k _) ih

theorem three (f : View (shape k)) (a : (shape k).A) :
    (tests k f {a} (Finset.univ.erase a).toList).length = 3 := by
  rw [tests_length,Finset.length_toList,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]
  change Fintype.card (Fin 2 → ZMod 2) - 1 = 3
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  decide

end QromOT.BatchOT.Grouped.Lattice
