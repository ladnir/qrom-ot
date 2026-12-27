module

public import QromOT.Grouped.EightOracle

/-! # Counting each typed evaluation along the actual adaptive path -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight
open Cslib Protocol QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 900000

namespace Suite
variable {S : Suite}

variable {α β : Type} {t : S.Book} {p : S.Code α} {a : α} {b : β} {m n : ℕ}

def lookup (T : S.Book) (x : S.Address) (q : ℕ) : PMF (S.Value x × ℕ) :=
  PMF.pure (T x,q+1)

def Runs (T : S.Book) (c : S.Code α) (v : α) (k : ℕ) : Prop :=
  ∀ q, ProbOracleComp.runWith (lookup T) c q = PMF.pure (v,q+k)

def fetch (S : Suite) (d : Purpose) (x : S.Input d) : S.Code (S.Answer d) :=
  ProbOracleComp.query (spec := S.Value) ⟨d,x⟩

theorem fetched (T : S.Book) (d : Purpose) (x : S.Input d) :
    Runs T (fetch S d x) (T ⟨d,x⟩) 1 := by simp [Runs,fetch,lookup]

theorem done (T : S.Book) (v : α) : Runs T (pure v) v 0 := by simp [Runs]

theorem Runs.bind {k : α → S.Code β} (h : Runs t p a m) (g : Runs t (k a) b n) :
    Runs t (p >>= k) b (m+n) := by
  intro q
  rw [ProbOracleComp.runWith_bind,h q,PMF.pure_bind,g,Nat.add_assoc]

theorem Runs.thenPure {f : α → β} (h : Runs t p a m) :
    Runs t (p >>= fun x => pure (f x)) (f a) m := h.bind (k := fun x => pure (f x)) (done t _)

def series : (l : ℕ) → (Fin l → S.Code α) → S.Code (Fin l → α)
  | 0, _ => pure Fin.elim0
  | l+1, f => do
      let x ← f 0
      let xs ← series l (fun i => f i.succ)
      return Fin.cons x xs

theorem series_runs (T : S.Book) (l : ℕ) (f : Fin l → S.Code α) (v : Fin l → α)
    (h : ∀ i, Runs T (f i) (v i) n) : Runs T (series l f) v (l*n) := by
  induction l with
  | zero =>
    rw [series,zero_mul]
    exact (show (Fin.elim0 : Fin 0 → α) = v by ext i; exact Fin.elim0 i) ▸ done T Fin.elim0
  | succ l ih =>
    rw [series,Nat.succ_mul,Nat.add_comm (l*n) n]
    refine (h 0).bind ?_
    refine (ih (fun i => f i.succ) (fun i => v i.succ) (fun i => h _)).bind (n := 0) ?_
    change Runs T (pure (Fin.cons (v 0) (Fin.tail v))) v 0
    rw [Fin.cons_self_tail]
    exact done T v

def gather {ι : Type} [Fintype ι] (f : ι → S.Code α) : S.Code (ι → α) := do
  let e := Fintype.equivFin ι
  let xs ← series _ (fun i => f (e.symm i))
  return xs ∘ e

theorem gathered {ι : Type} [Fintype ι] (T : S.Book) (f : ι → S.Code α) (v : ι → α)
    (h : ∀ i, Runs T (f i) (v i) n) : Runs T (gather f) v (Fintype.card ι*n) := by
  unfold gather
  refine (series_runs T _ _ (fun i => v ((Fintype.equivFin ι).symm i))
    (fun i => h _)).bind (n := 0) ?_
  simp [Runs, Function.comp_def]

end Suite
end QromOT.BatchOT.Grouped.Eight
