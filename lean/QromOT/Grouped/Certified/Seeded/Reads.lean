import QromOT.Grouped.Certified.Seeded.Family
import QromOT.Grouped.Flat
import QromOT.Grouped.Slice

/-! # Honest read programs are table-local

An honest activation is an `S.Code` program of individual table reads (`Reads.*`). Its result at
a table `T` is a function of `T` that a closed program can compute with one classical table read
(`TableLocal.read`) per oracle read. `ReadsTo post n p` records that `p` draws no coins, reads at
most `n` cells on every path, and that every possible result satisfies `post`; `code_local` turns
such a program into table reads of a closed program, also when the table is first overwritten at
fixed cells (a *pointwise* map `W`, such as `Slice.write` or `program`).
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Quantum.TableRegister Cslib.Crypto.Protocols.UC.Quantum.FreshPair
open QromOT.BatchOT.Grouped.Shape
open scoped Classical

variable {P : Params} {S : Shape P} {α β : Type}

/-- `ReadsTo post n p`: `p` draws no coins, reads at most `n` cells on every path, and each of
its possible results satisfies `post`. -/
inductive ReadsTo (post : β → Prop) : ℕ → S.Code β → Prop
  | pure {n : ℕ} (b : β) (h : post b) : ReadsTo post n (pure b)
  | mono {n m : ℕ} {p : S.Code β} (le : n ≤ m) (h : ReadsTo post n p) : ReadsTo post m p
  | read {n : ℕ} (x : S.Address) (next : S.Value x → S.Code β)
      (h : ∀ v, ReadsTo post n (next v)) :
      ReadsTo post (n + 1) (PFunctor.FreeM.liftBind (Sum.inr x) next)

/-- The result of a read program at a table (the first coin on a draw, which does not occur in a
`ReadsTo` program). -/
def val (T : S.Table) : S.Code β → β
  | .pure b => b
  | .liftBind (.inl _) next => val T (next 0)
  | .liftBind (.inr x) next => val T (next (T x))

namespace ReadsTo

theorem weaken {post post' : β → Prop} {n : ℕ} {p : S.Code β} (h : ReadsTo post n p)
    (hp : ∀ b, post b → post' b) : ReadsTo post' n p := by
  induction h with
  | pure b h => exact .pure b (hp b h)
  | mono le _ ih => exact .mono le ih
  | read x next _ ih => exact .read x next ih

theorem bind {post : β → Prop} {n m : ℕ} {p : S.Code α} {k : α → S.Code β}
    (hp : ReadsTo (fun _ => True) n p) (hk : ∀ a, ReadsTo post m (k a)) :
    ReadsTo post (n + m) (p >>= k) := by
  induction hp with
  | pure a _ => exact .mono (Nat.le_add_left _ _) (hk a)
  | mono le _ ih => exact .mono (Nat.add_le_add_right le m) ih
  | read x next _ ih =>
    rw [Nat.add_right_comm]
    exact .read x (fun v => next v >>= k) ih

/-- Some result is possible, so the postcondition is satisfiable. -/
theorem exists_post [∀ x, Nonempty (S.Value x)] {post : β → Prop} {n : ℕ} {p : S.Code β}
    (h : ReadsTo post n p) : ∃ b, post b := by
  induction h with
  | pure b h => exact ⟨b, h⟩
  | mono _ _ ih => exact ih
  | read x next _ ih => exact ih Classical.ofNonempty

theorem returns {post : β → Prop} {n : ℕ} {p : S.Code β} (h : ReadsTo post n p) (T : S.Table) :
    Reads.Returns T p (val T p) := by
  induction h with
  | pure b _ => exact Reads.done T b
  | mono _ _ ih => exact ih
  | read x next _ ih => exact (Reads.read T x).bind (ih (T x))

theorem val_eq {post : β → Prop} {n : ℕ} {p : S.Code β} (h : ReadsTo post n p) {T : S.Table}
    {b : β} (hb : Reads.Returns T p b) : val T p = b := by
  have e := (h.returns T).symm.trans hb
  have hs := congrArg PMF.support e
  simp only [PMF.support_pure, Set.singleton_eq_singleton_iff, Prod.mk.injEq, and_true] at hs
  exact hs

/-- The result satisfies the postcondition. -/
theorem post_val {post : β → Prop} {n : ℕ} {p : S.Code β} (h : ReadsTo post n p) (T : S.Table) :
    post (val T p) := by
  induction h with
  | pure b h => exact h
  | mono _ _ ih => exact ih
  | read x next _ ih => exact ih (T x)

end ReadsTo

/-! ### Read counts of the primitives -/

namespace ReadsTo

theorem fetch (d : Purpose) (i : S.Input d) :
    ReadsTo (fun _ => True) 1 (Reads.fetch S d i) :=
  .read ⟨d, i⟩ _ fun v => .pure v trivial

theorem vector {n m : ℕ} {f : Fin n → S.Code α} (h : ∀ i, ReadsTo (fun _ => True) m (f i)) :
    ReadsTo (fun _ => True) (n * m) (Reads.vector n f) := by
  induction n with
  | zero => exact .pure _ trivial
  | succ n ih =>
    refine .mono (le_of_eq (by rw [Nat.succ_mul, Nat.add_zero, Nat.add_comm])) ((h 0).bind
      fun x => (ih (f := fun i => f i.succ) fun _ => h _).bind fun xs => .pure (n := 0) _ trivial)

theorem gather {ι : Type} [Fintype ι] {m : ℕ} {f : ι → S.Code α}
    (h : ∀ i, ReadsTo (fun _ => True) m (f i)) :
    ReadsTo (fun _ => True) (Fintype.card ι * m) (Reads.gather f) :=
  (vector fun _ => h _).bind (m := 0) fun _ => .pure _ trivial

end ReadsTo

/-! ### From read programs to table reads of a closed program -/

/-- A map of tables that rewrites each cell as a function of that cell only. -/
def Pointwise (W : S.Table → S.Table) : Prop := ∀ T U x, T x = U x → W T x = W U x

theorem Pointwise.id : Pointwise (S := S) fun T => T := fun _ _ _ h => h

theorem Pointwise.slice {I Y : Type} (A : Slice S.Value I Y) (v : I → Y) {W : S.Table → S.Table}
    (hW : Pointwise W) : Pointwise fun T => A.write (W T) v := by
  intro T U x h
  unfold Slice.write
  dsimp only
  split
  · rfl
  · exact hW T U x h

variable [∀ x, Nonempty (S.Value x)] {V Ref : Type} [Wires V] [Fintype Ref] [DecidableEq Ref]

/-- **A read program at a pointwise image of the table is table-local**: a continuation that is
table-local with budget `q` for every admissible result is table-local with budget `q + n` after
the `n` reads. -/
theorem code_local {W : S.Table → S.Table} (hW : Pointwise W) {post : β → Prop} {n : ℕ}
    {p : S.Code β} (hp : ReadsTo post n p) {q : ℕ}
    {K : β → S.Table → ProbOracleComp (ClosedPorts V) α}
    (hK : ∀ b, post b → TableLocal (Val := S.Value) Ref q (K b)) :
    TableLocal (Val := S.Value) Ref (q + n) (fun T => K (val (W T) p) T) := by
  induction hp with
  | pure b h => exact .mono (Nat.le_add_right _ _) (hK b h)
  | mono le _ ih => exact .mono (Nat.add_le_add_left le q) ih
  | read x next _ ih =>
    let T₀ : S.Table := fun _ => Classical.ofNonempty
    let w (v : S.Value x) : S.Value x := W (Function.update T₀ x v) x
    have e : (fun T => K (val (W T) (PFunctor.FreeM.liftBind (Sum.inr x) next)) T) =
        fun T => (fun v T => K (val (W T) (next (w v))) T) (T x) T := by
      funext T
      have hx : W T x = w (T x) := hW _ _ x (by simp)
      change K (val (W T) (next (W T x))) T = _
      rw [hx]
    rw [e]
    exact .read x _ fun v => ih (w v)

end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
