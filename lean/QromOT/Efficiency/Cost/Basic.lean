import QromOT.Efficiency.Cost.BoolCost.Basic
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Lowering
import CslibFrontier.Crypto.Protocols.UC.Quantum.Machine
import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
import CslibFrontier.Computability.QueryComplexity.Quantum.XorOracle
import CslibFrontier.Computability.Circuit.Boolean.Comparison
import CslibFrontier.Computability.Circuit.Boolean.WordConstant

/-!
# Work of quantum UC programs

The work model of plan-qpt 1.2 (revised in plan-qpt-reuse 4). `Work F p m o Y n` says that the
family `Y σ` of cslib programs over the ports `QPorts W L S`, indexed by a classical memory
`σ : Bits m` and returning `Bits o`, is executed by priced steps of total price at most `n`. Every
constructor is one thing the cslib handler executes, or a reindexing of the family:

* `ret f`: return `f σ`, priced by a Boolean circuit for `f` (`BoolCost`).
* `step f`: replace the memory by `f σ`, priced by a Boolean circuit for `f`.
* `op g Q`: one operation, optionally guarded by the memory bit `g`. The operation is a unitary
  (an elementary gate, a coherent classical map `xor`, or a permutation `perm`, priced in
  `UCost`), a computational-basis measurement, a uniform sample, or a port call. Its reply is
  appended to the memory through a fixed code; when the guard is off, a padded reply is appended
  instead. A guarded operation costs what the operation costs, whether or not it fires.

A family member depends on the memory only through priced constructors: the guard is one memory
bit, a unitary's dependence on memory is priced by a circuit (`UCost`), a call's query by a circuit
for its code, and the reply enters the memory through the port's fixed `Format`. A program that
reads a challenge and returns an arbitrary function of it has no cheaper derivation than a circuit
for that function (`Work.shadow`, `HasWork.call_ret_circuit`).

Port calls are priced per call shape by a caller-supplied price `p : F.K → ℕ` (the work of the
machine that will answer them). Linking against a machine whose activations cost at most the price
is then additive (`HasWork.host_link`).

## Pricing conventions (reported with every bound)

1. `xor` and `perm` cost `revCost` of a Boolean circuit, the Bennett compute-copy-uncompute price
   with cslib's compiler constant, without exhibiting the gate list (plan-qpt D2, F3).
2. A uniform sample from `Fin (k + 1)` costs `Nat.size k + 1`, also when `k + 1` is not a power of
   two.
3. Every operation costs at least one (`OpCost.succ_le`): measurements and samples pay one more
   than their width, and a call pays its selector circuit, its query and reply widths, the price
   of its shape and one.
-/

namespace Cslib.Crypto.Protocols.UC.Quantum

/-! ### Helper facts about `BoolCost` -/

namespace Work

open Cslib.Circuits

variable {a b m o : ℕ}

theorem bc_mono {f : Bits a → Bits b} {c c' : ℕ} (h : BoolCost f c) (hc : c ≤ c') :
    BoolCost f c' := by
  obtain ⟨C, hs, hC⟩ := h
  exact ⟨C, hs.trans hc, hC⟩

/-- Wiring is free: any selection of the input bits costs nothing. -/
theorem bc_wire (ρ : Fin o → Fin m) : BoolCost (fun x : Bits m => fun j => x (ρ j)) 0 :=
  ⟨Circuit.wiring _ ρ, le_rfl, fun _ => rfl⟩

/-- **Routing around a circuit**: a circuit for `f`, fed by a wiring of the memory, whose outputs
are interleaved with copies of the memory, costs what the circuit for `f` costs. -/
theorem bc_route {f : Bits a → Bits b} {c : ℕ} (hf : BoolCost f c) (π : Fin a → Fin m)
    (ρ : Fin o → Fin m ⊕ Fin b) :
    BoolCost (fun x : Bits m => fun j => Sum.elim x (f fun i => x (π i)) (ρ j)) c := by
  obtain ⟨C, hs, hC⟩ := hf
  refine ⟨((Circuit.id _ m).append (C.mapInputs π)).comapOutputs
    (fun j => Sum.elim (Fin.castAdd b) (Fin.natAdd m) (ρ j)), ?_, fun x => ?_⟩
  · simpa using hs
  · funext j
    rw [Circuit.eval_comapOutputs, Circuit.eval_append, Function.comp_apply]
    rcases h : ρ j with i | i
    · simp only [h, Sum.elim_inl, Fin.append_left]
      rfl
    · simp only [h, Sum.elim_inr, Fin.append_right, Circuit.eval_mapInputs]
      rw [hC]
      rfl

/-- Sequential composition of circuits adds their costs. -/
theorem bc_comp {f : Bits a → Bits b} {g : Bits b → Bits o} {c d : ℕ} (hf : BoolCost f c)
    (hg : BoolCost g d) : BoolCost (fun x => g (f x)) (c + d) := by
  obtain ⟨C, hs, hC⟩ := hf
  obtain ⟨D, ht, hD⟩ := hg
  exact ⟨D.comp C, by simp only [Circuit.size_comp]; omega, Circuit.Computes.comp hC hD⟩

/-- Two circuits side by side add their costs. -/
theorem bc_pair {f : Bits a → Bits b} {g : Bits a → Bits o} {c d : ℕ} (hf : BoolCost f c)
    (hg : BoolCost g d) : BoolCost (fun x => Fin.append (f x) (g x)) (c + d) := by
  obtain ⟨C, hs, hC⟩ := hf
  obtain ⟨D, ht, hD⟩ := hg
  exact ⟨C.append D, by simp only [Circuit.size_append]; omega, Circuit.Computes.append hC hD⟩

/-- A constant costs two gates (cslib's `wordConstCircuit`). -/
theorem bc_const (y : Bits o) : BoolCost (fun _ : Bits a => y) 2 :=
  ⟨Boolean.wordConstCircuit a y, le_of_eq (Boolean.size_wordConstCircuit a y), fun x =>
    Boolean.eval_wordConstCircuit y x⟩

theorem bc_congr {f g : Bits a → Bits b} {c : ℕ} (h : BoolCost f c) (e : ∀ x, f x = g x) :
    BoolCost g c := by
  obtain ⟨C, hs, hC⟩ := h
  exact ⟨C, hs, fun x => (hC x).trans (e x)⟩

/-- **The multiplexer** on one memory bit costs the two circuits and `3 o + 1` gates (cslib's
`muxCircuit`). -/
theorem bc_mux (i : Fin a) {f g : Bits a → Bits o} {c d : ℕ} (hf : BoolCost f c)
    (hg : BoolCost g d) :
    BoolCost (fun x => if x i then f x else g x) (c + d + (3 * o + 1)) := by
  have hmux : BoolCost (fun x => (Boolean.muxCircuit o).eval Boolean.interpretation x)
      (3 * o + 1) :=
    ⟨Boolean.muxCircuit o, le_of_eq (Boolean.size_muxCircuit o), fun _ => rfl⟩
  have h := bc_comp (bc_pair (bc_wire (o := 1) fun _ => i) (bc_pair hf hg)) hmux
  refine bc_mono (bc_congr h fun x => ?_) (by omega)
  exact Boolean.eval_muxCircuit (x i) (f x) (g x)

/-- One AND gate. -/
theorem bc_and (i j : Fin a) : BoolCost (fun x : Bits a => fun _ : Fin 1 => x i && x j) 1 :=
  ⟨Circuit.oneGate Boolean.Op.and ![i, j], le_rfl, fun _ => rfl⟩

/-- Precomposing with a wiring of the inputs keeps the cost. -/
theorem bc_comap {f : Bits a → Bits b} {c : ℕ} (hf : BoolCost f c) (π : Fin a → Fin m) :
    BoolCost (fun x : Bits m => f fun i => x (π i)) c :=
  bc_route hf π Sum.inr

/-- Appending a computed word to the memory costs the circuit. -/
theorem bc_appendSelf {f : Bits a → Bits b} {c : ℕ} (hf : BoolCost f c) (π : Fin a → Fin m) :
    BoolCost (fun x : Bits m => Fin.append x (f fun i => x (π i))) c := by
  refine bc_congr (bc_route hf π (Fin.append Sum.inl Sum.inr)) fun x => ?_
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp

/-- Acting on the left part of the memory and keeping the right part costs the circuit. -/
theorem bc_frame {f : Bits a → Bits b} {c : ℕ} (hf : BoolCost f c) (e : ℕ) :
    BoolCost (fun x : Bits (a + e) =>
      Fin.append (f fun i => x (Fin.castAdd e i)) fun j => x (Fin.natAdd a j)) c := by
  refine bc_congr (bc_route hf (Fin.castAdd e)
    (Fin.append Sum.inr fun j => Sum.inl (Fin.natAdd a j))) fun x => ?_
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp

/-- Appending `b` zero bits to the output of a circuit costs at most `b + 1` more. -/
theorem bc_appendZero {f : Bits a → Bits o} {c : ℕ} (hf : BoolCost f c) :
    BoolCost (fun x => Fin.append (f x) fun _ : Fin b => false) (c + (b + 1)) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · refine bc_mono (bc_congr (bc_route hf id (o := o + 0) fun j => Sum.inr j) fun x => ?_)
      (Nat.le_add_right _ _)
    funext j
    exact (Fin.append_left (f x) (fun _ => false) j).symm
  · exact bc_mono (bc_pair hf (bc_const fun _ => false)) (by omega)

/-- Appending `b` zero bits costs at most `b + 1`: nothing when `b = 0`, two constant gates
otherwise. -/
theorem bc_zeroExt (m b : ℕ) :
    BoolCost (fun x : Bits m => Fin.append x fun _ : Fin b => false) (b + 1) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · refine bc_mono (bc_congr (bc_wire (o := m + 0) fun j => j) fun x => ?_) (Nat.zero_le _)
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => j.elim0) j
    exact (Fin.append_left x (fun _ => false) j).symm
  · refine bc_mono (bc_appendSelf (bc_const (a := 0) (o := b) fun _ => false) Fin.elim0)
      (by omega)

end Work

/-! ### Formats, elementary gates and priced operations -/

open Cslib.Quantum

variable {ι W : Type} {L S : ι → Type}

/-- **The bit format of a port interface** `QPorts _ L S`, part of a theorem statement and never
chosen by a machine. A query `q` has a call shape `shape q`; every query of a shape lends wires of
the same type `Lend k`, through the fixed equivalence `lendEquiv q`. A call site fixes its shape;
only the query within the shape depends on memory. Queries are written in `qBits` bits by a code
that is injective within each shape (queries of different shapes may share a code, since the shape
of a call is static), replies in `rBits` bits. -/
structure Format (L S : ι → Type) where
  /-- The call shapes. -/
  K : Type
  /-- The shape of a query. -/
  shape : ι → K
  /-- The wires a call of each shape lends. -/
  Lend : K → Type
  /-- The wires a query lends, as those of its shape. -/
  lendEquiv : (q : ι) → L q ≃ Lend (shape q)
  /-- The width of a query code. -/
  qBits : ℕ
  /-- The width of a reply code. -/
  rBits : ℕ
  /-- The query code. -/
  qCode : ι → Bits qBits
  /-- The reply code. -/
  rCode : (q : ι) → S q → Bits rBits
  /-- Distinct queries of the same shape have distinct codes. -/
  qCode_injective : ∀ q q', shape q = shape q' → qCode q = qCode q' → q = q'

/-- The wires a query of shape `k` lends, as those of the shape. -/
def Format.lendTo (F : Format L S) {q : ι} {k : F.K} (h : F.shape q = k) : L q ↪ F.Lend k :=
  (F.lendEquiv q).toEmbedding.trans (Equiv.cast (congrArg F.Lend h)).toEmbedding

/-- The Bennett compute-copy-uncompute price of a coherent classical map with a Boolean circuit of
`c` gates and `b` output bits, with the constant of cslib's reversible compiler (`3c + 3` gates per
direction). -/
def revCost (c b : ℕ) : ℕ := 2 * (3 * c + 3) + b

/-- The binary digits of a sample from `Fin (k + 1)`. -/
def finBits (k : ℕ) (x : Fin (k + 1)) : Bits (Nat.size k) := fun i => x.val.testBit i

/-- An optional guard on one memory bit: `none` always fires. -/
def Guard.on {m : ℕ} : Option (Fin m) → Bits m → Bool
  | none, _ => true
  | some i, σ => σ i

@[simp] theorem Guard.on_none {m : ℕ} (σ : Bits m) : Guard.on none σ = true := rfl
@[simp] theorem Guard.on_some {m : ℕ} (i : Fin m) (σ : Bits m) : Guard.on (some i) σ = σ i := rfl

/-- **Priced unitaries** on `k` wires, as a function of the memory: an elementary gate (cost 1),
the XOR gate of a map whose Boolean circuit, with the memory as an input, has `c` gates (cost
`revCost c b`), or the permutation gate of a map whose forward and inverse circuits have `c` and
`c'` gates (cost `revCost (c + c') a`). -/
inductive UCost {m : ℕ} : (k : ℕ) → (Bits m → Gate k) → ℕ → Prop
  | elem {k : ℕ} (U : Gate k) (hU : Elementary U) : UCost k (fun _ => U) 1
  | xor {a b c : ℕ} (f : Bits m → Bits a → Bits b)
      (hf : BoolCost (fun x : Bits (m + a) =>
        f (fun i => x (Fin.castAdd a i)) fun j => x (Fin.natAdd m j)) c) :
      UCost (a + b) (fun σ => xorGate (f σ)) (revCost c b)
  | perm {a c c' : ℕ} (π : Bits m → Equiv.Perm (Bits a))
      (hf : BoolCost (fun x : Bits (m + a) =>
        π (fun i => x (Fin.castAdd a i)) fun j => x (Fin.natAdd m j)) c)
      (hg : BoolCost (fun x : Bits (m + a) =>
        (π fun i => x (Fin.castAdd a i)).symm fun j => x (Fin.natAdd m j)) c') :
      UCost a (fun σ => Gate.ofPerm (π σ)) (revCost (c + c') a)

/-- A request of a program over `QPorts W L S`: a sample, a device operation or a port call. -/
abbrev Ask (W : Type) (L : ι → Type) := ℕ ⊕ (QOp W ⊕ (Σ q : ι, L q ↪ W))

/-- The reply to a request. -/
abbrev Reply (W : Type) (L S : ι → Type) (x : Ask W L) : Type := probOracleSpec (QPorts W L S) x

/-- **Priced operations** `OpCost F p b Q code pad c`: the request `Q σ` made from memory `σ`, its
reply code `code σ` into `b` bits, the padded reply `pad σ` used when a guard is off, and its
price `c`. A unitary appends nothing; a measurement of `k` wires appends the outcome; a sample
appends its binary digits; a call of shape `s` with lent wires `e` appends the query code and the
reply code, and pads with the query code and zeros. -/
inductive OpCost (F : Format L S) (p : F.K → ℕ) {m : ℕ} :
    (b : ℕ) → (Q : Bits m → Ask W L) → ((σ : Bits m) → Reply W L S (Q σ) → Bits b) →
      (Bits m → Bits b) → ℕ → Prop
  | unitary {k c : ℕ} (w : Fin k ↪ W) (U : Bits m → Gate k) (hU : UCost k U c) :
      OpCost F p 0 (fun σ => .inr (.inl ⟨k, w, .unitary (U σ)⟩)) (fun _ _ => Fin.elim0)
        (fun _ => Fin.elim0) c
  | measure {k : ℕ} (w : Fin k ↪ W) :
      OpCost F p k (fun _ => .inr (.inl ⟨k, w, .measure⟩)) (fun _ x => x) (fun _ _ => false)
        (k + 1)
  | sample (k : ℕ) :
      OpCost F p (Nat.size k) (fun _ => .inl k) (fun _ x => finBits k x) (fun _ _ => false)
        (Nat.size k + 1)
  | call {c : ℕ} (s : F.K) (e : F.Lend s ↪ W) (sel : Bits m → ι) (hs : ∀ σ, F.shape (sel σ) = s)
      (hsel : BoolCost (fun σ => F.qCode (sel σ)) c) :
      OpCost F p (F.qBits + F.rBits) (fun σ => .inr (.inr ⟨sel σ, (F.lendTo (hs σ)).trans e⟩))
        (fun σ r => Fin.append (F.qCode (sel σ)) (F.rCode (sel σ) r))
        (fun σ => Fin.append (F.qCode (sel σ)) fun _ => false) (c + F.qBits + F.rBits + p s + 1)

/-- **The work predicate.** `Work F p m o Y n`: the family `Y σ` of programs over `QPorts W L S`,
indexed by the memory `σ : Bits m` and returning `Bits o`, is run by priced steps of total price
at most `n`, port calls of shape `k` priced at `p k`. -/
inductive Work (F : Format L S) (p : F.K → ℕ) :
    (m o : ℕ) → (Bits m → ProbOracleComp (QPorts W L S) (Bits o)) → ℕ → Prop
  /-- Return a function of the memory, priced by a circuit for it. -/
  | ret {m o c : ℕ} (f : Bits m → Bits o) (hf : BoolCost f c) :
      Work F p m o (fun σ => pure (f σ)) c
  /-- A larger price is still a price. -/
  | mono {m o n n' : ℕ} {Y : Bits m → ProbOracleComp (QPorts W L S) (Bits o)}
      (h : Work F p m o Y n) (hn : n ≤ n') : Work F p m o Y n'
  /-- Replace the memory by a function of it, priced by a circuit for it. -/
  | step {m m' o c n : ℕ} (f : Bits m → Bits m') (hf : BoolCost f c)
      {Y : Bits m' → ProbOracleComp (QPorts W L S) (Bits o)} (h : Work F p m' o Y n) :
      Work F p m o (fun σ => Y (f σ)) (n + c)
  /-- One priced operation, guarded by `g`; its reply code (or its padded reply, when the guard is
  off) is appended to the memory. -/
  | op {m o b c n : ℕ} (g : Option (Fin m)) {Q : Bits m → Ask W L}
      {code : (σ : Bits m) → Reply W L S (Q σ) → Bits b} {pad : Bits m → Bits b}
      (hQ : OpCost F p b Q code pad c)
      {Y : Bits (m + b) → ProbOracleComp (QPorts W L S) (Bits o)} (h : Work F p (m + b) o Y n) :
      Work F p m o (fun σ => cond (Guard.on g σ)
        (PFunctor.FreeM.liftBind (Q σ) fun r => Y (Fin.append σ (code σ r)))
        (Y (Fin.append σ (pad σ)))) (n + c)

/-- **A closed program has work `n`** when the one-member family returning its result bit does. -/
def HasWork (F : Format L S) (p : F.K → ℕ) (Y : ProbOracleComp (QPorts W L S) Bool) (n : ℕ) :
    Prop :=
  Work F p 0 1 (fun _ => (fun b (_ : Fin 1) => b) <$> Y) n

/-- **Work on a coded index type**: a family indexed by `E` has work `n` through the code
`code : E → Bits m` when some family of work `n` agrees with it on the codes. A non-surjective code
restricts the family to an invariant; a non-injective one forces the family to factor through it. -/
def WorkOn (F : Format L S) (p : F.K → ℕ) {E : Type} {m o : ℕ} (code : E → Bits m)
    (Y : E → ProbOracleComp (QPorts W L S) (Bits o)) (n : ℕ) : Prop :=
  ∃ Y' : Bits m → ProbOracleComp (QPorts W L S) (Bits o), Work F p m o Y' n ∧ ∀ e, Y' (code e) = Y e

/-! ### Reindexing the memory -/

section Reindex

variable {m a b r : ℕ}

theorem append_comp_natAdd' (σ : Bits m) (y : Bits b) :
    (fun i => Fin.append σ y (Fin.natAdd m i)) = y := by
  funext i; simp

theorem append_comp_sub (σ : Bits m) (π : Fin a → Fin m) (y : Bits b) :
    (fun i => Fin.append σ y (Fin.append (fun i => Fin.castAdd b (π i)) (Fin.natAdd m) i)) =
      Fin.append (fun i => σ (π i)) y := by
  funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem append_comp_drop (σ : Bits m) (y : Bits b) (x : Bits r) :
    (fun j => Fin.append (Fin.append σ y) x
      (Fin.append (fun i => Fin.castAdd r (Fin.castAdd b i)) (Fin.natAdd (m + b)) j)) =
      Fin.append σ x := by
  funext j; refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp

/-- Moving `b` new bits in front of `e` context bits, with the memory of the outer program placed
by `t`. -/
def midWire {e M : ℕ} (m b : ℕ) (t : Fin (m + e) → Fin M) : Fin ((m + b) + e) → Fin (M + b) :=
  Fin.append (Fin.append (fun i => Fin.castAdd b (t (Fin.castAdd e i))) (Fin.natAdd M))
    fun k => Fin.castAdd b (t (Fin.natAdd m k))

theorem midWire_castAdd {e M : ℕ} (t : Fin (m + e) → Fin M) (υ : Bits M) (x : Bits b) :
    (fun i => Fin.append υ x (midWire m b t (Fin.castAdd e i))) =
      Fin.append (fun i => υ (t (Fin.castAdd e i))) x := by
  funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [midWire]

theorem midWire_natAdd {e M : ℕ} (t : Fin (m + e) → Fin M) (υ : Bits M) (x : Bits b)
    (k : Fin e) : Fin.append υ x (midWire m b t (Fin.natAdd (m + b) k)) = υ (t (Fin.natAdd m k)) := by
  simp [midWire]

end Reindex

theorem Guard.on_map {m m' : ℕ} (g : Option (Fin m)) (π : Fin m → Fin m') (τ : Bits m') :
    Guard.on (g.map π) τ = Guard.on g fun i => τ (π i) := by
  cases g <;> rfl

theorem cond_bind {α β : Type} {spec : ℕ ⊕ ι → Type} (c : Bool)
    (A B : OracleComp (fun x => spec x) α) (k : α → OracleComp (fun x => spec x) β) :
    cond c A B >>= k = cond c (A >>= k) (B >>= k) := by
  cases c <;> rfl

namespace UCost

variable {m m' k c : ℕ}

/-- Precomposing the memory with a wiring keeps a priced unitary priced. -/
theorem comap {U : Bits m → Gate k} (h : UCost k U c) (π : Fin m → Fin m') :
    UCost k (fun τ : Bits m' => U fun i => τ (π i)) c := by
  cases h with
  | elem U hU => exact .elem U hU
  | xor f hf =>
    refine .xor (fun τ => f fun i => τ (π i)) (Work.bc_congr
      (Work.bc_comap hf (Fin.append (fun i => Fin.castAdd _ (π i)) (Fin.natAdd m'))) fun x => ?_)
    simp only [Fin.append_left, Fin.append_right]
  | perm π' hf hg =>
    refine .perm (fun τ => π' fun i => τ (π i)) (Work.bc_congr
      (Work.bc_comap hf (Fin.append (fun i => Fin.castAdd _ (π i)) (Fin.natAdd m'))) fun x => ?_)
      (Work.bc_congr
      (Work.bc_comap hg (Fin.append (fun i => Fin.castAdd _ (π i)) (Fin.natAdd m'))) fun x => ?_)
    · simp only [Fin.append_left, Fin.append_right]
    · simp only [Fin.append_left, Fin.append_right]

/-- Every priced unitary costs at least one. -/
theorem one_le {U : Bits m → Gate k} (h : UCost k U c) : 1 ≤ c := by
  cases h <;> simp [revCost] <;> omega

end UCost

namespace OpCost

variable {F : Format L S} {p : F.K → ℕ} {m m' b c : ℕ} {Q : Bits m → Ask W L}
  {code : (σ : Bits m) → Reply W L S (Q σ) → Bits b} {pad : Bits m → Bits b}

/-- Precomposing the memory with a wiring keeps a priced operation priced. -/
theorem comap (h : OpCost F p b Q code pad c) (π : Fin m → Fin m') :
    OpCost F p b (fun τ : Bits m' => Q fun i => τ (π i)) (fun τ r => code (fun i => τ (π i)) r)
      (fun τ => pad fun i => τ (π i)) c := by
  cases h with
  | unitary w U hU => exact .unitary w _ (hU.comap π)
  | measure w => exact .measure w
  | sample k => exact .sample k
  | call s e sel hs hsel => exact .call s e _ (fun τ => hs _) (Work.bc_comap hsel π)

/-- **Every operation costs more than its reply width**, in particular at least one. -/
theorem succ_le (h : OpCost F p b Q code pad c) : b + 1 ≤ c := by
  cases h with
  | unitary w U hU => exact hU.one_le
  | measure w => exact le_rfl
  | sample k => exact le_rfl
  | call s e sel hs hsel => omega

/-- The memory extended by the padded reply has a circuit within the operation's price. -/
theorem pad_cost (h : OpCost F p b Q code pad c) :
    BoolCost (fun σ : Bits m => Fin.append σ (pad σ)) c := by
  cases h with
  | unitary w U hU =>
    exact Work.bc_mono (Work.bc_congr (Work.bc_wire (o := m + 0) fun j => j) fun σ => by
      funext j; exact (Fin.append_left σ _ j).symm) (Nat.zero_le _)
  | measure w => exact Work.bc_zeroExt m _
  | sample k => exact Work.bc_zeroExt m _
  | call s e sel hs hsel =>
    exact Work.bc_mono (Work.bc_congr (Work.bc_appendSelf (Work.bc_appendZero hsel) id)
      fun _ => rfl) (by omega)

end OpCost

namespace Work

variable {F : Format L S} {p : F.K → ℕ}

theorem congr {m o n : ℕ} {Y Y' : Bits m → ProbOracleComp (QPorts W L S) (Bits o)}
    (h : Work F p m o Y n) (e : ∀ σ, Y σ = Y' σ) : Work F p m o Y' n :=
  funext e ▸ h

/-- Rewiring the memory is free. -/
theorem wire {m m' o n : ℕ} (π : Fin m' → Fin m)
    {Y : Bits m' → ProbOracleComp (QPorts W L S) (Bits o)} (h : Work F p m' o Y n) :
    Work F p m o (fun σ => Y fun j => σ (π j)) n :=
  h.step _ (bc_wire π)

/-- **Sequencing with a sub-memory**: run `H` on a wiring `π` of the memory, append its result to
the memory, and continue with `K`; the prices add. -/
theorem bind_sub {a r nH : ℕ} {H : Bits a → ProbOracleComp (QPorts W L S) (Bits r)}
    (hH : Work F p a r H nH) :
    ∀ {m o nK : ℕ} (π : Fin a → Fin m) {K : Bits (m + r) → ProbOracleComp (QPorts W L S) (Bits o)},
      Work F p (m + r) o K nK →
      Work F p m o (fun σ => H (fun i => σ (π i)) >>= fun x => K (Fin.append σ x)) (nH + nK) := by
  induction hH with
  | ret f hf =>
    intro m o nK π K hK
    exact ((hK.step _ (bc_appendSelf hf π)).congr fun σ => rfl).mono (by omega)
  | mono h hn ih =>
    intro m o nK π K hK
    exact (ih π hK).mono (by omega)
  | step f hf h ih =>
    rename_i a a' r c n Y
    intro m o nK π K hK
    have h2 := ih (Fin.natAdd m) (hK.wire
      (Fin.append (fun i => Fin.castAdd r (Fin.castAdd a' i)) (Fin.natAdd (m + a'))))
    refine ((h2.step _ (bc_appendSelf hf π)).congr fun σ => ?_).mono (by omega)
    simp only [append_comp_natAdd', append_comp_drop]
  | op g hQ h ih =>
    rename_i a r b c n Q code pad Y
    intro m o nK π K hK
    have h2 := ih (Fin.append (fun i => Fin.castAdd b (π i)) (Fin.natAdd m)) (hK.wire
      (Fin.append (fun i => Fin.castAdd r (Fin.castAdd b i)) (Fin.natAdd (m + b))))
    refine ((Work.op (g.map π) (hQ.comap π) h2).congr fun σ => ?_).mono (by omega)
    rw [Guard.on_map, cond_bind]
    cases Guard.on g fun i => σ (π i)
    · simp only [Bool.cond_false, append_comp_sub, Fin.append_left]
    · simp only [Bool.cond_true, append_comp_sub, Fin.append_left]
      rfl

/-- **Sequencing**: the prices add. -/
theorem bind {m r o n n' : ℕ} {Y : Bits m → ProbOracleComp (QPorts W L S) (Bits r)}
    {K : Bits (m + r) → ProbOracleComp (QPorts W L S) (Bits o)} (hY : Work F p m r Y n)
    (hK : Work F p (m + r) o K n') :
    Work F p m o (fun σ => Y σ >>= fun x => K (Fin.append σ x)) (n + n') :=
  hY.bind_sub id hK

/-- **Postprocessing** the result by a circuit adds its price. -/
theorem map {m o o' n c : ℕ} {Y : Bits m → ProbOracleComp (QPorts W L S) (Bits o)}
    (h : Work F p m o Y n) {f : Bits o → Bits o'} (hf : BoolCost f c) :
    Work F p m o' (fun σ => f <$> Y σ) (n + c) := by
  refine (h.bind (Work.ret _ (bc_comap hf (Fin.natAdd m)))).congr fun σ => ?_
  rw [map_eq_bind_pure_comp]
  simp only [append_comp_natAdd']
  rfl

/-- **The frame rule**: memory the family does not read is carried to its result for free. -/
theorem frame {a r n : ℕ} {H : Bits a → ProbOracleComp (QPorts W L S) (Bits r)}
    (h : Work F p a r H n) (e : ℕ) :
    Work F p (a + e) (r + e) (fun τ => (fun x => Fin.append x fun j => τ (Fin.natAdd a j)) <$>
      H fun i => τ (Fin.castAdd e i)) n := by
  have h2 := h.bind_sub (Fin.castAdd e) (Work.ret (m := (a + e) + r) (o := r + e)
    _ (bc_wire (Fin.append (fun i => Fin.natAdd (a + e) i)
      fun j => Fin.castAdd r (Fin.natAdd a j))))
  refine h2.congr fun τ => ?_
  rw [map_eq_bind_pure_comp]
  refine congrArg _ (funext fun x => congrArg pure ?_)
  funext j; refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp

/-- The guarded run of a family, with the guard bit and the padded result held in `e` context bits
after the memory. -/
theorem guardAux {m o n : ℕ} {Y : Bits m → ProbOracleComp (QPorts W L S) (Bits o)}
    (h : Work F p m o Y n) :
    ∀ {e : ℕ} (gb : Fin e) (pd : Fin o → Fin e),
      Work F p (m + e) o (fun τ => cond (τ (Fin.natAdd m gb)) (Y fun i => τ (Fin.castAdd e i))
        (pure fun j => τ (Fin.natAdd m (pd j)))) (2 * n + (3 * o + 1)) := by
  induction h with
  | ret f hf =>
    intro e gb pd
    refine ((Work.ret _ (bc_mux (Fin.natAdd _ gb) (bc_comap hf (Fin.castAdd e))
      (bc_wire fun j => Fin.natAdd _ (pd j)))).congr fun τ => ?_).mono (by omega)
    cases τ (Fin.natAdd _ gb) <;> rfl
  | mono h hn ih =>
    intro e gb pd
    exact (ih gb pd).mono (by omega)
  | step f hf h ih =>
    rename_i m m' o c n Y
    intro e gb pd
    refine (((ih gb pd).step _ (bc_frame hf e)).congr fun τ => ?_).mono (by omega)
    simp only [Fin.append_left, Fin.append_right]
  | op g hQ h ih =>
    rename_i m o b c n Q code pad Y
    intro e gb pd
    have hc := hQ.succ_le
    cases g with
    | none =>
      have h2 := Work.op (some (Fin.natAdd m gb)) (hQ.comap (Fin.castAdd e))
        ((ih gb pd).wire (midWire m b id))
      refine (h2.congr fun τ => ?_).mono (by omega)
      cases hb : τ (Fin.natAdd m gb)
      · simp only [Guard.on_some, hb, Bool.cond_false, midWire_natAdd, id]
      · simp only [Guard.on_some, hb, Bool.cond_true, Guard.on_none, midWire_natAdd,
          midWire_castAdd, id]
    | some i =>
      have h2 := Work.op (some (Fin.natAdd (m + e) (0 : Fin 1)))
        (hQ.comap fun i => Fin.castAdd 1 (Fin.castAdd e i))
        ((ih gb pd).wire (midWire m b (Fin.castAdd 1)))
      have h3 := h2.step _ (bc_appendSelf (bc_and (Fin.natAdd m gb) (Fin.castAdd e i)) id)
      refine (h3.congr fun τ => ?_).mono (by omega)
      have hT : (fun j => Fin.append τ (fun _ : Fin 1 => τ (Fin.natAdd m gb) && τ (Fin.castAdd e i))
          (Fin.castAdd 1 (Fin.castAdd e j))) = fun j => τ (Fin.castAdd e j) :=
        funext fun j => by simp
      dsimp only [id]
      rw [hT]
      cases hb : τ (Fin.natAdd m gb) <;> cases hi : τ (Fin.castAdd e i) <;>
        simp [hb, hi, midWire_natAdd, midWire_castAdd]

/-- **The guarded run of a family**: run `Y` when the memory bit `i` is set, return `pad` otherwise.
It costs the guards' conjunctions (one gate per operation, so at most `n`), the circuit for the pad
and the output multiplexer. -/
theorem guard {m o n c : ℕ} {Y : Bits m → ProbOracleComp (QPorts W L S) (Bits o)}
    (h : Work F p m o Y n) (i : Fin m) {pad : Bits m → Bits o} (hpad : BoolCost pad c) :
    Work F p m o (fun σ => cond (σ i) (Y σ) (pure (pad σ))) (2 * n + (3 * o + 1) + c) := by
  have h2 := (h.guardAux (e := 1 + o) (Fin.castAdd o 0) (Fin.natAdd 1)).step _
    (bc_appendSelf (bc_pair (bc_wire (o := 1) fun _ => i) hpad) id)
  refine (h2.congr fun σ => ?_).mono (by omega)
  simp only [Fin.append_left, Fin.append_right]
  rfl

/-! ### Non-vacuity -/

/-- **The pure shadow of a family.** On a set of memories where every member is a returned value,
those values are computed by a circuit within the work. -/
theorem shadow {m o n : ℕ} {Y : Bits m → ProbOracleComp (QPorts W L S) (Bits o)}
    (h : Work F p m o Y n) :
    ∀ A : Set (Bits m), (∀ σ ∈ A, ∃ x, Y σ = pure x) →
      ∃ g : Bits m → Bits o, BoolCost g n ∧ ∀ σ ∈ A, Y σ = pure (g σ) := by
  induction h with
  | ret f hf => exact fun A _ => ⟨f, hf, fun σ _ => rfl⟩
  | mono _ hn ih =>
    intro A hA
    obtain ⟨g, hg, hgA⟩ := ih A hA
    exact ⟨g, bc_mono hg hn, hgA⟩
  | step f hf _ ih =>
    intro A hA
    obtain ⟨g, hg, hgA⟩ := ih (f '' A) (by rintro _ ⟨σ, hσ, rfl⟩; exact hA σ hσ)
    exact ⟨fun σ => g (f σ), bc_mono (bc_comp hf hg) (by omega),
      fun σ hσ => hgA _ ⟨σ, hσ, rfl⟩⟩
  | @op m o b c n gd Q code pad hQ Y _ ih =>
    intro A hA
    have hoff : ∀ σ ∈ A, Guard.on gd σ = false := by
      intro σ hσ
      obtain ⟨x, hx⟩ := hA σ hσ
      cases hg : Guard.on gd σ
      · rfl
      · simp only [hg, Bool.cond_true] at hx; cases hx
    obtain ⟨g', hg', hgA⟩ := ih ((fun σ => Fin.append σ (pad σ)) '' A) (by
      rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨x, hx⟩ := hA σ hσ
      refine ⟨x, ?_⟩
      have h0 := hoff σ hσ
      simp only [h0, Bool.cond_false] at hx
      exact hx)
    refine ⟨fun σ => g' (Fin.append σ (pad σ)), bc_mono (bc_comp hQ.pad_cost hg') (by omega),
      fun σ hσ => ?_⟩
    have h0 := hoff σ hσ
    simp only [h0, Bool.cond_false]
    exact hgA _ ⟨σ, hσ, rfl⟩

/-- **A one-call member reads its reply only through a circuit.** If a member of a family of work
`n` makes one port call and returns a value `v r` of its reply `r`, then a circuit of at most
`n + 1` gates computes `v r` from the codes of the query and of the reply. -/
theorem oneCall {q₀ : ι} (e₀ : L q₀ ↪ W) {m o n : ℕ}
    {Y : Bits m → ProbOracleComp (QPorts W L S) (Bits o)} (h : Work F p m o Y n) :
    ∀ (v : S q₀ → Bits o) (σ₀ : Bits m),
      Y σ₀ = PFunctor.FreeM.liftBind (.inr (.inr ⟨q₀, e₀⟩) : Ask W L) (fun r => pure (v r)) →
      ∃ G : Bits (F.qBits + F.rBits) → Bits o, BoolCost G (n + 1) ∧
        ∀ r, G (Fin.append (F.qCode q₀) (F.rCode q₀ r)) = v r := by
  induction h with
  | ret f hf => intro v σ₀ hY; cases hY
  | mono _ hn ih =>
    intro v σ₀ hY
    obtain ⟨G, hG, hGr⟩ := ih v σ₀ hY
    exact ⟨G, bc_mono hG (by omega), hGr⟩
  | step f hf _ ih =>
    intro v σ₀ hY
    obtain ⟨G, hG, hGr⟩ := ih v (f σ₀) hY
    exact ⟨G, bc_mono hG (by omega), hGr⟩
  | @op m o b c n gd Q code pad hQ Y hY' ih =>
    intro v σ₀ hY
    cases hg : Guard.on gd σ₀
    · simp only [hg, Bool.cond_false] at hY
      obtain ⟨G, hG, hGr⟩ := ih v _ hY
      exact ⟨G, bc_mono hG (by omega), hGr⟩
    · simp only [hg, Bool.cond_true] at hY
      cases hQ with
      | unitary w U hU => injection hY with h1; injection h1 with h1; cases h1
      | measure w => injection hY with h1; injection h1 with h1; cases h1
      | sample k => injection hY with h1; cases h1
      | call s e sel hs hsel =>
        injection hY with h1 h2
        injection h1 with h1
        injection h1 with h1
        injection h1 with hq
        subst hq
        have hK := eq_of_heq h2
        obtain ⟨g', hg', hgA⟩ := shadow hY'
          (Set.range fun r => Fin.append σ₀ (Fin.append (F.qCode (sel σ₀)) (F.rCode (sel σ₀) r)))
          (by rintro _ ⟨r, rfl⟩; exact ⟨v r, congrFun hK r⟩)
        refine ⟨fun y => g' (Fin.append σ₀ y),
          bc_mono (bc_comp (bc_pair (bc_const σ₀) (bc_wire id)) hg') (by omega), fun r => ?_⟩
        have := (congrFun hK r).symm.trans (hgA _ ⟨r, rfl⟩)
        injection this with this
        exact this.symm

end Work

/-- **Non-vacuity.** The distinguisher that reads a challenge with one call and returns an
arbitrary decision `f` of it has work `T` only if some circuit of at most `T + 1` gates computes
`f` from the codes of the query and of the challenge. -/
theorem HasWork.call_ret_circuit {F : Format L S} {p : F.K → ℕ} {q₀ : ι} {e₀ : L q₀ ↪ W}
    {f : S q₀ → Bool} {T : ℕ}
    (h : HasWork F p
      (PFunctor.FreeM.liftBind (.inr (.inr ⟨q₀, e₀⟩) : Ask W L) fun r => pure (f r)) T) :
    ∃ G : Bits (F.qBits + F.rBits) → Bits 1, BoolCost G (T + 1) ∧
      ∀ r, G (Fin.append (F.qCode q₀) (F.rCode q₀ r)) 0 = f r := by
  obtain ⟨G, hG, hGr⟩ := Work.oneCall e₀ h (fun r _ => f r) Fin.elim0 rfl
  exact ⟨G, hG, fun r => by rw [hGr]⟩

end Cslib.Crypto.Protocols.UC.Quantum
