module

public import QromOT.Grouped.Protocol
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction

/-! # Finite programs of individual oracle reads -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape

open Cslib

abbrev Code {P : Params} (S : Shape P) := ProbOracleComp S.Value

namespace Reads

variable {P : Params} {S : Shape P} {α β : Type}

/-- The deterministic lookup semantics, retaining the table as state. -/
def lookup (x : S.Address) (T : S.Table) : PMF (S.Value x × S.Table) := PMF.pure (T x,T)

def Returns (T : S.Table) (p : S.Code α) (a : α) : Prop :=
  ProbOracleComp.runWith lookup p T = PMF.pure (a,T)

def get (x : S.Address) : S.Code (S.Value x) := ProbOracleComp.query x

theorem read (T : S.Table) (x : S.Address) : Returns T (get x) (T x) := by
  simp [Returns, get, lookup]

theorem done (T : S.Table) (v : α) : Returns T (pure v) v := by simp [Returns]

theorem Returns.bind {T : S.Table} {p : S.Code α} {k : α → S.Code β} {a : α} {b : β}
    (h : Returns T p a) (h' : Returns T (k a) b) : Returns T (p >>= k) b := by
  unfold Returns at *
  rw [ProbOracleComp.runWith_bind,h,PMF.pure_bind]
  exact h'

def vector : (n : ℕ) → (Fin n → S.Code α) → S.Code (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n+1, f => do
      let x ← f 0
      let xs ← vector n (fun i => f i.succ)
      return Fin.cons x xs

theorem vector_returns (T : S.Table) (n : ℕ) (f : Fin n → S.Code α) (v : Fin n → α)
    (h : ∀ i, Returns T (f i) (v i)) : Returns T (vector n f) v := by
  induction n with
  | zero =>
    rw [vector]
    exact (show (Fin.elim0 : Fin 0 → α) = v by ext i; exact Fin.elim0 i) ▸ done T Fin.elim0
  | succ n ih =>
    rw [vector]
    refine (h 0).bind ?_
    refine (ih (fun i => f i.succ) (fun i => v i.succ) (fun i => h _)).bind ?_
    change Returns T (pure (Fin.cons (v 0) (Fin.tail v))) v
    rw [Fin.cons_self_tail]
    exact done T v

/-- Read `f i` for every `i`, in the order of the enumeration `e`. -/
def gather {ι : Type} {m : ℕ} (e : ι ≃ Fin m) (f : ι → S.Code α) : S.Code (ι → α) := do
  let xs ← vector m (fun i => f (e.symm i))
  return xs ∘ e

/-- `gather` is the index-order `vector` of the reindexed reads. -/
theorem gather_eq_vector {ι : Type} {m : ℕ} (e : ι ≃ Fin m) (f : ι → S.Code α) :
    gather e f = (· ∘ e) <$> vector m (f ∘ e.symm) := by
  rw [map_eq_bind_pure_comp]
  rfl

/-- The index order of `Fin m` (the same map as the compiler's `finEnum m`). -/
def enumFin (m : ℕ) : Fin m ≃ Fin (Fintype.card (Fin m)) := finCongr (Fintype.card_fin m).symm

/-- The order of a bit in `ZMod 2 = Fin 2` (the compiler's `finEnum 2`). -/
def bitEnum : ZMod 2 ≃ Fin (Fintype.card (ZMod 2)) := finCongr (ZMod.card 2).symm

theorem gather_returns {ι : Type} {m : ℕ} {e : ι ≃ Fin m} (T : S.Table) (f : ι → S.Code α)
    (v : ι → α) (h : ∀ i, Returns T (f i) (v i)) : Returns T (gather e f) v := by
  unfold gather
  refine (vector_returns T _ _ (fun i => v (e.symm i)) (fun i => h _)).bind ?_
  simp [Returns, Function.comp_def]

end Reads
end QromOT.BatchOT.Grouped.Shape
