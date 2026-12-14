import QromOT.Efficiency.Cost.BoolCost.CodecImports
import QromOT.Efficiency.Cost.BoolCost.Closure
import CslibFrontier.Foundations.Data.BitString.BitVec

/-! # Codecs and prices of typed maps

A `Codec α` is a fixed-width injective binary encoding of `α`. `CostOn A B f c` prices a map
`f : α → β` on encodings: some map of bit strings of `BoolCost` at most `c` sends the code of
every `x` to the code of `f x`. What it does on strings that are not codes does not matter.

Codecs: `bool`, `bits`, `fin`/`zmod` (fixed-width binary, least significant bit first), `prod`,
`option` (a presence bit, then the payload), `pi` (`Fin k → α`, blocks), `transfer` (along an
equivalence, e.g. coefficient vectors or matrices).

`CostOn` rules: `mono`, `comp`, `id`, `fst`, `snd`, `pair`, `const`, `pi`, `map`, `transfer`,
and the bridge `CostOn.bits` to plain `BoolCost`. For synthesis-level constructions, `vals C u`
is the set of bit functions of a typed value and `CostOn.apply` applies a priced map to
available values.
-/

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Binary numbers -/

/-- The low `w` bits of `k`, least significant first. -/
def natBits (w k : ℕ) : Bits w := fun i => (BitVec.ofNat w k).getLsbD i.val

/-- The value of a bit string read in binary, least significant bit first. -/
def bitsVal {w : ℕ} (x : Bits w) : ℕ := (BitString.equivBitVec x).toNat

theorem equivBitVec_natBits (w k : ℕ) : BitString.equivBitVec (natBits w k) = BitVec.ofNat w k :=
  BitString.equivBitVec_getLsbD _

@[simp] theorem bitsVal_natBits (w k : ℕ) : bitsVal (natBits w k) = k % 2 ^ w := by
  simp [bitsVal, equivBitVec_natBits]

theorem bitsVal_lt {w : ℕ} (x : Bits w) : bitsVal x < 2 ^ w := (BitString.equivBitVec x).isLt

@[simp] theorem natBits_bitsVal {w : ℕ} (x : Bits w) : natBits w (bitsVal x) = x := by
  funext i
  simp [natBits, bitsVal]

theorem natBits_inj {w k k' : ℕ} (hk : k < 2 ^ w) (hk' : k' < 2 ^ w)
    (h : natBits w k = natBits w k') : k = k' := by
  have := congrArg bitsVal h
  simp only [bitsVal_natBits, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at this
  exact this

/-! ### Codecs -/

/-- A fixed-width injective binary encoding. -/
structure Codec (α : Type*) where
  /-- The number of bits. -/
  width : ℕ
  /-- The encoding. -/
  enc : α → Bits width
  /-- Distinct values have distinct codes. -/
  inj : Function.Injective enc

namespace Codec

variable {α β γ : Type*}

/-- One bit. -/
def bool : Codec Bool where
  width := 1
  enc b := fun _ => b
  inj _ _ h := congrFun h 0

/-- Bit strings encode themselves. -/
def bits (m : ℕ) : Codec (Bits m) where
  width := m
  enc := _root_.id
  inj := Function.injective_id

/-- `Fin n` in `w` binary digits, `n ≤ 2 ^ w`. -/
def fin (n w : ℕ) (h : n ≤ 2 ^ w) : Codec (Fin n) where
  width := w
  enc i := natBits w i.val
  inj i j hij := Fin.ext (natBits_inj (by omega) (by omega) hij)

/-- `ZMod q` (`q ≠ 0`) in `w` binary digits of the canonical representative, `q ≤ 2 ^ w`. -/
def zmod (q w : ℕ) [NeZero q] (h : q ≤ 2 ^ w) : Codec (ZMod q) where
  width := w
  enc x := natBits w x.val
  inj x y hxy := ZMod.val_injective q
    (natBits_inj (by have := ZMod.val_lt x; omega) (by have := ZMod.val_lt y; omega) hxy)

/-- Pairs: the code of the first component, then the code of the second. -/
def prod (A : Codec α) (B : Codec β) : Codec (α × β) where
  width := A.width + B.width
  enc p := Fin.append (A.enc p.1) (B.enc p.2)
  inj p p' h := by
    have h1 := congrArg leftBits h
    have h2 := congrArg rightBits h
    simp only [leftBits_append, rightBits_append] at h1 h2
    exact Prod.ext (A.inj h1) (B.inj h2)

/-- `Option α`: a presence bit, then the payload (all bits false for `none`). -/
def option (A : Codec α) : Codec (Option α) where
  width := 1 + A.width
  enc
    | none => fun _ => false
    | some a => Fin.append (fun _ => true) (A.enc a)
  inj o o' h := by
    have h0 := congrFun h (Fin.castAdd A.width 0)
    cases o <;> cases o'
    · rfl
    · simp at h0
    · simp at h0
    · have h2 := congrArg rightBits h
      simp only [rightBits_append] at h2
      rw [A.inj h2]

/-- Tuples `Fin k → α`: the codes of the components as consecutive blocks. -/
def pi (k : ℕ) (A : Codec α) : Codec (Fin k → α) where
  width := k * A.width
  enc v := unblock fun i => A.enc (v i)
  inj _ _ h := funext fun i => A.inj (congrFun (unblock_injective h) i)

/-- Transfer a codec along an equivalence. -/
def transfer (A : Codec α) (e : β ≃ α) : Codec β where
  width := A.width
  enc b := A.enc (e b)
  inj _ _ h := e.injective (A.inj h)

/-- A decoder: some left inverse of the encoding (classical; values off the codes are arbitrary). -/
noncomputable def dec [Nonempty α] (A : Codec α) : Bits A.width → α := Function.invFun A.enc

@[simp] theorem dec_enc [Nonempty α] (A : Codec α) (x : α) : A.dec (A.enc x) = x :=
  Function.leftInverse_invFun A.inj x

@[simp] theorem prod_enc (A : Codec α) (B : Codec β) (p : α × β) :
    (A.prod B).enc p = Fin.append (A.enc p.1) (B.enc p.2) := rfl

@[simp] theorem pi_enc {k : ℕ} (A : Codec α) (v : Fin k → α) :
    (A.pi k).enc v = unblock fun i => A.enc (v i) := rfl

@[simp] theorem transfer_enc (A : Codec α) (e : β ≃ α) (b : β) :
    (A.transfer e).enc b = A.enc (e b) := rfl

@[simp] theorem option_enc_none (A : Codec α) : A.option.enc none = fun _ => false := rfl

@[simp] theorem option_enc_some (A : Codec α) (a : α) :
    A.option.enc (some a) = Fin.append (fun _ => true) (A.enc a) := rfl

end Codec

/-! ### Prices on codes -/

/-- `CostOn A B f c`: a map of bit strings with `BoolCost` at most `c` sends the code of every
`x` to the code of `f x`. -/
def CostOn {α β : Type*} (A : Codec α) (B : Codec β) (f : α → β) (c : ℕ) : Prop :=
  ∃ g : Bits A.width → Bits B.width, BoolCost g c ∧ ∀ x, g (A.enc x) = B.enc (f x)

/-- The bit functions of a typed value: bit `j` of its code. -/
def vals {α : Type*} (A : Codec α) {n : ℕ} (u : Bits n → α) : Set (BooleanFunction n) :=
  Set.range fun j x => A.enc (u x) j

namespace CostOn

variable {α β γ δ : Type*} {A : Codec α} {B : Codec β} {C : Codec γ} {D : Codec δ}

theorem mono {f : α → β} {c c' : ℕ} (h : CostOn A B f c) (hc : c ≤ c') : CostOn A B f c' := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨g, hg.mono hc, he⟩

theorem congr {f f' : α → β} {c : ℕ} (h : CostOn A B f c) (hf : ∀ x, f x = f' x) :
    CostOn A B f' c := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨g, hg, fun x => (he x).trans (by rw [hf])⟩

/-- On plain bit strings `CostOn` is `BoolCost`. -/
theorem bits_iff {a b : ℕ} {f : Bits a → Bits b} {c : ℕ} :
    CostOn (Codec.bits a) (Codec.bits b) f c ↔ BoolCost f c := by
  constructor
  · rintro ⟨g, hg, he⟩
    exact hg.congr he
  · exact fun h => ⟨f, h, fun _ => rfl⟩

theorem comp {f : α → β} {g : β → γ} {c₁ c₂ : ℕ} (hg : CostOn B C g c₂) (hf : CostOn A B f c₁) :
    CostOn A C (fun x => g (f x)) (c₁ + c₂) := by
  obtain ⟨F, hF, heF⟩ := hf
  obtain ⟨G, hG, heG⟩ := hg
  exact ⟨fun x => G (F x), hG.comp hF, fun x => by show G (F (A.enc x)) = _; rw [heF, heG]⟩

theorem id : CostOn A A (fun x => x) 0 := ⟨fun x => x, BoolCost.id, fun _ => rfl⟩

theorem fst : CostOn (A.prod B) A Prod.fst 0 :=
  ⟨leftBits, BoolCost.leftBits, fun _ => leftBits_append _ _⟩

theorem snd : CostOn (A.prod B) B Prod.snd 0 :=
  ⟨rightBits, BoolCost.rightBits, fun _ => rightBits_append _ _⟩

theorem pair {f : α → β} {g : α → γ} {c₁ c₂ : ℕ} (hf : CostOn A B f c₁) (hg : CostOn A C g c₂) :
    CostOn A (B.prod C) (fun x => (f x, g x)) (c₁ + c₂) := by
  obtain ⟨F, hF, heF⟩ := hf
  obtain ⟨G, hG, heG⟩ := hg
  exact ⟨fun x => Fin.append (F x) (G x), hF.append hG, fun x => by
    show Fin.append (F (A.enc x)) (G (A.enc x)) = _
    rw [heF, heG]; rfl⟩

/-- A constant costs two gates. -/
theorem const (b : β) : CostOn A B (fun _ => b) 2 :=
  ⟨fun _ => B.enc b, BoolCost.const _, fun _ => rfl⟩

/-- Componentwise construction of a tuple: the costs add. -/
theorem pi {k : ℕ} {f : α → Fin k → β} (c : Fin k → ℕ) (h : ∀ i, CostOn A B (fun x => f x i) (c i)) :
    CostOn A (B.pi k) f (∑ i, c i) := by
  choose g hg he using h
  exact ⟨fun x => unblock fun i => g i x, BoolCost.pi c hg, fun x => by
    show unblock (fun i => g i (A.enc x)) = _
    simp only [he]; rfl⟩

/-- Projection to a component of a tuple costs nothing. -/
theorem eval {k : ℕ} (i : Fin k) : CostOn (A.pi k) A (fun v => v i) 0 :=
  ⟨fun x => block x i, BoolCost.block i, fun v => by simp⟩

/-- A map applied to every component: `k` times its price. -/
theorem map {k : ℕ} {f : α → β} {c : ℕ} (h : CostOn A B f c) :
    CostOn (A.pi k) (B.pi k) (fun v i => f (v i)) (k * c) := by
  have hp := pi (A := A.pi k) (B := B) (f := fun v i => f (v i)) (fun _ => c)
    fun i => (h.comp (eval i)).mono (by omega)
  simpa [Nat.mul_comm] using hp

/-- Transfer along equivalences on both sides. -/
theorem transfer {α' β' : Type*} (e : α' ≃ α) (e' : β' ≃ β) {f : α' → β'} {c : ℕ}
    (h : CostOn A B (fun x => e' (f (e.symm x))) c) :
    CostOn (A.transfer e) (B.transfer e') f c := by
  obtain ⟨g, hg, he⟩ := h
  exact ⟨g, hg, fun x => he (e x) |>.trans (by simp)⟩

/-- A multiplexer: a priced test selects one of two priced maps. -/
theorem ite {p : α → Bool} {f g : α → β} {c₀ c₁ c₂ : ℕ} (hp : CostOn A Codec.bool p c₀)
    (hf : CostOn A B f c₁) (hg : CostOn A B g c₂) :
    CostOn A B (fun x => if p x then f x else g x) (c₀ + c₁ + c₂ + 4 * B.width) := by
  obtain ⟨P, hP, heP⟩ := hp
  obtain ⟨F, hF, heF⟩ := hf
  obtain ⟨G, hG, heG⟩ := hg
  refine ⟨_, BoolCost.ite hP hF hG, fun x => ?_⟩
  have h0 : P (A.enc x) (0 : Fin 1) = p x := by rw [heP]; rfl
  rw [h0]
  by_cases hpx : p x = true
  · simp [hpx, heF]
  · simp [hpx, heG]

/-! ### Synthesis-level application -/

/-- A priced map applied to available values makes its value available at its price. -/
theorem apply {f : α → β} {c : ℕ} (h : CostOn A B f c) {n : ℕ} {s : Set (BooleanFunction n)}
    {u : Bits n → α} (hu : vals A u ⊆ s) :
    Synthesis interpretation s (vals B fun x => f (u x)) c := by
  obtain ⟨g, hg, he⟩ := h
  have := hg.synthesis (s := s) (fun x => A.enc (u x)) fun i => hu ⟨i, rfl⟩
  simpa [vals, he] using this

end CostOn

/-! ### Availability of typed values -/

section vals

variable {α β : Type*} {n : ℕ}

theorem vals_prod_subset {A : Codec α} {B : Codec β} {s : Set (BooleanFunction n)}
    {u : Bits n → α} {v : Bits n → β} (hu : vals A u ⊆ s) (hv : vals B v ⊆ s) :
    vals (A.prod B) (fun x => (u x, v x)) ⊆ s := by
  rintro _ ⟨j, rfl⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa using hu ⟨j, rfl⟩
  · simpa using hv ⟨j, rfl⟩

theorem vals_pi_subset {k : ℕ} {A : Codec α} {s : Set (BooleanFunction n)}
    {u : Fin k → Bits n → α} (hu : ∀ i, vals A (u i) ⊆ s) :
    vals (A.pi k) (fun x i => u i x) ⊆ s := by
  rintro _ ⟨t, rfl⟩
  exact hu (finProdFinEquiv.symm t).1 ⟨(finProdFinEquiv.symm t).2, rfl⟩

theorem vals_pi_component {k : ℕ} {A : Codec α} {s : Set (BooleanFunction n)}
    {u : Bits n → Fin k → α} (hu : vals (A.pi k) u ⊆ s) (i : Fin k) :
    vals A (fun x => u x i) ⊆ s := by
  rintro _ ⟨j, rfl⟩
  refine (Set.mem_of_eq_of_mem ?_ (hu ⟨finProdFinEquiv (i, j), rfl⟩))
  funext x
  simp [unblock]

theorem vals_transfer {A : Codec α} (e : β ≃ α) (u : Bits n → β) :
    vals (A.transfer e) u = vals A (fun x => e (u x)) := rfl

end vals

/-- Extract a `CostOn` from a synthesis construction over the input codes. -/
theorem CostOn.of_synthesis {α β : Type*} {A : Codec α} {B : Codec β} {f : α → β} {c : ℕ}
    (dec : Bits A.width → α) (hdec : ∀ x, dec (A.enc x) = x)
    (h : Synthesis interpretation (inputs A.width) (vals B fun x => f (dec x)) c) :
    CostOn A B f c :=
  ⟨fun x => B.enc (f (dec x)), BoolCost.of_synthesis h, fun x => by
    show B.enc (f (dec (A.enc x))) = _
    rw [hdec]⟩

end Cslib.Crypto.Protocols.UC.Quantum
