import QromOT.Efficiency.Cost.BoolCost.Basic
import CslibFrontier.Computability.Circuit.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.Word

/-! # Closure properties of `BoolCost`

`BoolCost` is the circuit-size predicate of `Basic.lean`. This file connects it with cslib's
synthesis calculus (`Cslib.Circuits.Synthesis`) and proves the closure rules used to price
classical maps:

* `BoolCost.of_synthesis`, `BoolCost.synthesis`: a `BoolCost` certificate is a synthesis bound
  from the input projections, and conversely; a priced map can be applied inside a synthesis
  construction to any available bits at its price.
* `mono`, `congr`, `wiring` (projection, duplication, permutation: cost `0`), `id`, `const`
  (cost `2`), `comp` (costs add), `append` (pairing, costs add), `ofBits` (one output bit at a
  time, costs add).
* `ite` (multiplexer), `xorBits`, `andBits`, `notBits` (bitwise operations).
* Blocks: `block`, `unblock` lay out `Fin k → Bits w` in `Bits (k * w)`; `pi` builds a tuple of
  blocks; `map` applies one map to every block (`k * c`).
* Bounded folds: `iterate` (`t * c`), `foldBlocks` (`k * c`, a step consuming one data block at
  a time).

All costs are explicit closed formulas.
-/

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Bit-level helpers -/

/-- The bits of a word-valued function on `n` input bits are all available in `s`. -/
def BitsIn {n w : ℕ} (s : Set (BooleanFunction n)) (v : Bits n → Bits w) : Prop :=
  ∀ i, (fun x => v x i) ∈ s

/-- The first `a` bits of a string of `a + b` bits. -/
def leftBits {a b : ℕ} (x : Bits (a + b)) : Bits a := fun i => x (Fin.castAdd b i)

/-- The last `b` bits of a string of `a + b` bits. -/
def rightBits {a b : ℕ} (x : Bits (a + b)) : Bits b := fun i => x (Fin.natAdd a i)

@[simp] theorem leftBits_append {a b : ℕ} (x : Bits a) (y : Bits b) :
    leftBits (Fin.append x y) = x := funext fun i => Fin.append_left x y i

@[simp] theorem rightBits_append {a b : ℕ} (x : Bits a) (y : Bits b) :
    rightBits (Fin.append x y) = y := funext fun i => Fin.append_right x y i

@[simp] theorem append_leftBits_rightBits {a b : ℕ} (x : Bits (a + b)) :
    Fin.append (leftBits x) (rightBits x) = x := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [leftBits]
  · simp [rightBits]

/-- Block `i` of a string of `k` blocks of `w` bits. -/
def block {k w : ℕ} (x : Bits (k * w)) (i : Fin k) : Bits w :=
  fun j => x (finProdFinEquiv (i, j))

/-- Lay out `k` blocks of `w` bits as one string of `k * w` bits. -/
def unblock {k w : ℕ} (y : Fin k → Bits w) : Bits (k * w) :=
  fun t => y (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2

@[simp] theorem block_unblock {k w : ℕ} (y : Fin k → Bits w) : block (unblock y) = y := by
  funext i j
  simp [block, unblock]

@[simp] theorem unblock_block {k w : ℕ} (x : Bits (k * w)) : unblock (block x) = x := by
  funext t
  show x (finProdFinEquiv ((finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).2)) = x t
  rw [Prod.mk.eta, Equiv.apply_symm_apply]

theorem unblock_injective {k w : ℕ} : Function.Injective (unblock : (Fin k → Bits w) → _) :=
  fun y y' h => by rw [← block_unblock y, h, block_unblock]

namespace BoolCost

variable {a b d : ℕ}

/-! ### Basic rules -/

theorem mono {f : Bits a → Bits b} {c c' : ℕ} (h : BoolCost f c) (hc : c ≤ c') :
    BoolCost f c' := by
  obtain ⟨C, hs, hC⟩ := h
  exact ⟨C, hs.trans hc, hC⟩

theorem congr {f g : Bits a → Bits b} {c : ℕ} (h : BoolCost f c) (hfg : ∀ x, f x = g x) :
    BoolCost g c := by
  obtain ⟨C, hs, hC⟩ := h
  exact ⟨C, hs, fun x => (hC x).trans (hfg x)⟩

/-- A synthesis bound from the input projections for all output bits is a `BoolCost`. -/
theorem of_synthesis {f : Bits a → Bits b} {c : ℕ}
    (h : Synthesis interpretation (inputs a) (Set.range fun j x => f x j) c) : BoolCost f c := by
  obtain ⟨C, hC, hs⟩ := h.exists_circuit_outputs
  exact ⟨C, hs, hC⟩

/-- A priced map applied to available bits makes its output bits available at its price. -/
theorem synthesis {f : Bits a → Bits b} {c : ℕ} (h : BoolCost f c) {n : ℕ}
    {s : Set (BooleanFunction n)} (v : Bits n → Bits a) (hv : BitsIn s v) :
    Synthesis interpretation s (Set.range fun j x => f (v x) j) c := by
  obtain ⟨C, hs, hC⟩ := h
  have h' := Synthesis.circuit (I := interpretation) C (fun i x => v x i) hv
  refine h'.mono Set.Subset.rfl ?_ hs
  rintro _ ⟨j, rfl⟩
  exact ⟨j, funext fun x => by
    change C.eval interpretation (v x) j = f (v x) j
    rw [hC (v x)]⟩

/-- `BoolCost` is exactly a synthesis bound from the input projections. -/
theorem iff_synthesis {f : Bits a → Bits b} {c : ℕ} :
    BoolCost f c ↔ Synthesis interpretation (inputs a) (Set.range fun j x => f x j) c :=
  ⟨fun h => h.synthesis (s := inputs a) id fun i => ⟨i, rfl⟩, of_synthesis⟩

/-- Single-output form of `synthesis`. -/
theorem synthesis_single {f : Bits a → Bits 1} {c : ℕ} (h : BoolCost f c) {n : ℕ}
    {s : Set (BooleanFunction n)} (v : Bits n → Bits a) (hv : BitsIn s v) :
    Synthesis interpretation s {fun x => f (v x) 0} c :=
  (h.synthesis v hv).mono Set.Subset.rfl (by simp) le_rfl

/-- Selecting, duplicating or permuting input bits costs nothing. -/
theorem wiring (sel : Fin b → Fin a) : BoolCost (fun x : Bits a => x ∘ sel) 0 :=
  ⟨Circuit.wiring _ sel, le_rfl, Circuit.wiring_computes sel _⟩

theorem id : BoolCost (fun x : Bits a => x) 0 := wiring (b := a) _root_.id

theorem leftBits : BoolCost (fun x : Bits (a + b) => Quantum.leftBits x) 0 :=
  wiring (Fin.castAdd b)

theorem rightBits : BoolCost (fun x : Bits (a + b) => Quantum.rightBits x) 0 :=
  wiring (Fin.natAdd a)

/-- Sequential composition: the costs add. -/
theorem comp {f : Bits a → Bits b} {g : Bits b → Bits d} {c₁ c₂ : ℕ} (hg : BoolCost g c₂)
    (hf : BoolCost f c₁) : BoolCost (fun x => g (f x)) (c₁ + c₂) := by
  obtain ⟨C, hC, hCf⟩ := hf
  obtain ⟨D, hD, hDg⟩ := hg
  exact ⟨D.comp C, by rw [Circuit.size_comp]; omega, hCf.comp hDg⟩

/-- Pairing: both maps on the same input, outputs concatenated; the costs add. -/
theorem append {f : Bits a → Bits b} {g : Bits a → Bits d} {c₁ c₂ : ℕ} (hf : BoolCost f c₁)
    (hg : BoolCost g c₂) : BoolCost (fun x => Fin.append (f x) (g x)) (c₁ + c₂) := by
  obtain ⟨C, hC, hCf⟩ := hf
  obtain ⟨D, hD, hDg⟩ := hg
  exact ⟨C.append D, by rw [Circuit.size_append]; omega, hCf.append hDg⟩

/-- A constant output costs two gates (the two constants, wired to every output). -/
theorem const (v : Bits b) : BoolCost (fun _ : Bits a => v) 2 := by
  refine of_synthesis (((Synthesis.const (s := inputs a) true).union
    (Synthesis.const false)).mono Set.Subset.rfl ?_ le_rfl)
  rintro _ ⟨j, rfl⟩
  cases h : v j
  · exact Or.inr (Set.mem_singleton_iff.2 (funext fun _ => h))
  · exact Or.inl (Set.mem_singleton_iff.2 (funext fun _ => h))

/-- One output bit at a time: the costs add. -/
theorem ofBits {f : Bits a → Bits b} (c : Fin b → ℕ)
    (h : ∀ j, Synthesis interpretation (inputs a) {fun x => f x j} (c j)) :
    BoolCost f (∑ j, c j) :=
  of_synthesis (Synthesis.family (fun j x => f x j) c h)

/-! ### Multiplexer and bitwise operations -/

/-- A multiplexer controlled by a priced bit: four gates per output bit beyond its parts. -/
theorem ite {p : Bits a → Bits 1} {f g : Bits a → Bits b} {c₀ c₁ c₂ : ℕ} (hp : BoolCost p c₀)
    (hf : BoolCost f c₁) (hg : BoolCost g c₂) :
    BoolCost (fun x => if p x 0 then f x else g x) (c₀ + c₁ + c₂ + 4 * b) := by
  have hall := ((hp.synthesis (s := inputs a) _root_.id fun i => ⟨i, rfl⟩).union
    (hf.synthesis (s := inputs a) _root_.id fun i => ⟨i, rfl⟩)).union
    (hg.synthesis (s := inputs a) _root_.id fun i => ⟨i, rfl⟩)
  let S := ((Set.range fun (j : Fin 1) (x : Bits a) => p x j) ∪
    (Set.range fun j (x : Bits a) => f x j)) ∪ (Set.range fun j (x : Bits a) => g x j)
  have hm := Synthesis.family (I := interpretation) (s := inputs a ∪ S)
    (fun j (x : Bits a) => if p x 0 then f x j else g x j) (fun _ => 4) fun j =>
      Synthesis.mux (Or.inr (Or.inl (Or.inl ⟨0, rfl⟩))) (Or.inr (Or.inl (Or.inr ⟨j, rfl⟩)))
        (Or.inr (Or.inr ⟨j, rfl⟩))
  refine of_synthesis ((hall.trans hm).mono Set.Subset.rfl ?_ ?_)
  · rintro _ ⟨j, rfl⟩
    exact ⟨j, funext fun x => by by_cases hpx : p x 0 = true <;> simp [hpx]⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega

/-- Bitwise exclusive or of the two halves: four gates per bit. -/
theorem xorBits (b : ℕ) :
    BoolCost (fun x : Bits (b + b) => fun i => Quantum.leftBits x i ^^ Quantum.rightBits x i)
      (4 * b) := by
  have h := ofBits (f := fun x : Bits (b + b) => fun i =>
      Quantum.leftBits x i ^^ Quantum.rightBits x i) (fun _ => 4) fun i =>
    (Synthesis.of_mem (s := inputs (b + b)) ⟨Fin.castAdd b i, rfl⟩).xor
      (Synthesis.of_mem ⟨Fin.natAdd b i, rfl⟩)
  simpa [Nat.mul_comm] using h

/-- Bitwise conjunction of the two halves: one gate per bit. -/
theorem andBits (b : ℕ) :
    BoolCost (fun x : Bits (b + b) => fun i => Quantum.leftBits x i && Quantum.rightBits x i)
      b := by
  have h := ofBits (f := fun x : Bits (b + b) => fun i =>
      Quantum.leftBits x i && Quantum.rightBits x i) (fun _ => 1) fun i =>
    (Synthesis.of_mem (s := inputs (b + b)) ⟨Fin.castAdd b i, rfl⟩).and
      (Synthesis.of_mem ⟨Fin.natAdd b i, rfl⟩)
  simpa using h

/-- Bitwise negation: one gate per bit. -/
theorem notBits (b : ℕ) : BoolCost (fun x : Bits b => fun i => !x i) b := by
  have h := ofBits (f := fun x : Bits b => fun i => !x i) (fun _ => 1) fun i =>
    (Synthesis.of_mem (s := inputs b) ⟨i, rfl⟩).not
  simpa using h

/-! ### Blocks -/

/-- A tuple of priced blocks: the costs add. -/
theorem pi {k w : ℕ} {g : Bits a → Fin k → Bits w} (c : Fin k → ℕ)
    (h : ∀ i, BoolCost (fun x => g x i) (c i)) :
    BoolCost (fun x => unblock (g x)) (∑ i, c i) := by
  have hu := Synthesis.iUnion (I := interpretation) (s := inputs a)
    (fun i => Set.range fun j (x : Bits a) => g x i j) c fun i =>
      (h i).synthesis (s := inputs a) _root_.id fun i => ⟨i, rfl⟩
  refine of_synthesis (hu.mono Set.Subset.rfl ?_ le_rfl)
  rintro _ ⟨t, rfl⟩
  exact Set.mem_iUnion.2 ⟨(finProdFinEquiv.symm t).1, ⟨(finProdFinEquiv.symm t).2, rfl⟩⟩

/-- Reading block `i` costs nothing. -/
theorem block {k w : ℕ} (i : Fin k) : BoolCost (fun x : Bits (k * w) => Quantum.block x i) 0 :=
  wiring fun j => finProdFinEquiv (i, j)

/-- A map applied to each of `k` blocks: `k` times its price. -/
theorem map {k : ℕ} {f : Bits a → Bits b} {c : ℕ} (h : BoolCost f c) :
    BoolCost (fun x : Bits (k * a) => unblock fun i => f (Quantum.block x i)) (k * c) := by
  have hp := pi (g := fun (x : Bits (k * a)) i => f (Quantum.block x i)) (fun _ => c)
    fun i => (h.comp (block i)).mono (by omega)
  simpa [Nat.mul_comm] using hp

/-! ### Bounded folds -/

/-- Iterating a priced map `t` times costs `t` times its price. -/
theorem iterate {f : Bits a → Bits a} {c : ℕ} (h : BoolCost f c) (t : ℕ) :
    BoolCost f^[t] (t * c) := by
  induction t with
  | zero => exact ((BoolCost.id (a := a)).congr fun _ => rfl).mono (Nat.zero_le _)
  | succ t ih =>
    refine (h.comp ih).congr (fun x => ?_) |>.mono (by rw [Nat.succ_mul])
    rw [Function.iterate_succ_apply']

/-- A fold over `k` data blocks of `e` bits, with a priced step: `k` times the step's price.
The input is the initial state followed by the blocks. -/
theorem foldBlocks {s e k : ℕ} (step : Bits s → Bits e → Bits s) {c : ℕ}
    (h : BoolCost (fun x : Bits (s + e) => step (Quantum.leftBits x) (Quantum.rightBits x)) c) :
    BoolCost (fun x : Bits (s + k * e) =>
      Fin.foldl k (fun acc i => step acc (Quantum.block (Quantum.rightBits x) i))
        (Quantum.leftBits x)) (k * c) := by
  -- the states after `t` steps, all available
  let st (t : ℕ) (ht : t ≤ k) (x : Bits (s + k * e)) : Bits s :=
    Fin.foldl t (fun acc (i : Fin t) =>
      step acc (Quantum.block (Quantum.rightBits x) (Fin.castLE ht i))) (Quantum.leftBits x)
  have key : ∀ t (ht : t ≤ k), Synthesis interpretation (inputs (s + k * e))
      (Set.range fun j x => st t ht x j) (t * c) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine (Synthesis.of_subset ?_).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)
      rintro _ ⟨j, rfl⟩
      exact ⟨Fin.castAdd (k * e) j, rfl⟩
    | succ t ih =>
      intro ht
      have ht' : t ≤ k := by omega
      have hprev := ih ht'
      let i : Fin k := ⟨t, by omega⟩
      have hstep := h.synthesis (s := inputs (s + k * e) ∪ Set.range fun j x => st t ht' x j)
        (fun x => Fin.append (st t ht' x) (Quantum.block (Quantum.rightBits x) i)) (by
          intro j
          refine Fin.addCases (fun j => ?_) (fun j => ?_) j
          · exact Or.inr ⟨j, funext fun x => by simp⟩
          · exact Or.inl ⟨Fin.natAdd s (finProdFinEquiv (i, j)), funext fun x => by
              simp [Quantum.block, Quantum.rightBits]⟩)
      refine (hprev.trans hstep).mono Set.Subset.rfl ?_ (by rw [Nat.succ_mul])
      rintro _ ⟨j, rfl⟩
      refine ⟨j, funext fun x => ?_⟩
      simp only [leftBits_append, rightBits_append, st]
      rw [Fin.foldl_succ_last]
      rfl
  refine of_synthesis ((key k le_rfl).mono Set.Subset.rfl ?_ le_rfl)
  rintro _ ⟨j, rfl⟩
  exact ⟨j, rfl⟩

end BoolCost

end Cslib.Crypto.Protocols.UC.Quantum
