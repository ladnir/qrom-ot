import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Probability.BitString.AffineHash
import CslibFrontier.Computability.QueryComplexity.Quantum.XorOracle
import QromOT.Oracle.Layout
import QromOT.Security.FiatShamir.SeededImports

/-! A bounded-query packet hash experiment (polynomial method for quantum queries,
Beals et al.; bounded independence for quantum oracles, Zhandry 2012). A query can use an arbitrary packet
in each coherent history. Density-matrix entries see one hash value on each
side. Independent intervening linear operations may include a private reference.
The work ledger below counts reversible field operations separately from those
logical queries. -/

namespace QromOT.PacketHash
open Finset Cslib.Probability
open scoped BigOperators

variable {X Y I Seed : Type} [Fintype I]

/-- Propagate density entries. The two addresses are determined by the incoming
basis indices. The kernel includes all oracle-independent work until the next
query. In particular it can copy a classical measurement outcome into a register. -/
noncomputable def evolve (addr : I → X)
    (kernel : ℕ → I → I → I → I → Y → Y → ℂ) (init : I → I → ℂ)
    (h : X → Y) : ℕ → I → I → ℂ
  | 0 => init
  | n+1 => fun i j => ∑ a, ∑ b, kernel n i j a b (h (addr a)) (h (addr b)) *
      evolve addr kernel init h n a b

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Seed]

private theorem weighted (addr : I → X)
    (K : ℕ → I → I → I → I → Y → Y → ℂ) (init : I → I → ℂ)
    {budget : ℕ} {H : Seed → X → Y} (ind : IsKWiseIndependentHash budget H)
    (n : ℕ) (i j : I) (s : Finset X) (w : (s → Y) → ℂ) (bound : s.card + 2*n ≤ budget) :
    (𝔼 t, w (s.restrict (H t)) * evolve addr K init (H t) n i j) =
      𝔼 h : X → Y, w (s.restrict h) * evolve addr K init h n i j := by
  classical
  induction n generalizing i j s with
  | zero =>
    let f (u : s → Y) := w u * init i j
    exact (ind.expect_restrict (by simpa using bound) f).trans
      ((isKWiseIndependentHash_id (X := X) (Y := Y) budget).expect_restrict
        (by simpa using bound) f).symm
  | succ n ih =>
    simp only [evolve, Finset.mul_sum, ← mul_assoc]
    rw [Finset.expect_sum_comm, Finset.expect_sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.expect_sum_comm, Finset.expect_sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    let u := insert (addr a) (insert (addr b) s)
    let f (v : u → Y) := w (fun x => v ⟨x.val, by simp [u, x.property]⟩) *
      K n i j a b (v ⟨addr a, by simp [u]⟩) (v ⟨addr b, by simp [u]⟩)
    have ca := Finset.card_insert_le (addr a) (insert (addr b) s)
    have cb := Finset.card_insert_le (addr b) s
    exact ih a b u f (by dsimp [u]; omega)

/-- The averaged final density matrix agrees entry by entry. The oracle prefix
uses at most Q queries (unused rounds may have oracle-independent kernels). -/
theorem seeded_eq_random (addr : I → X) (K : ℕ → I → I → I → I → Y → Y → ℂ)
    (init : I → I → ℂ) (Q : ℕ) {H : Seed → X → Y}
    (ind : IsKWiseIndependentHash (2*Q) H) (i j : I) :
    (𝔼 t, evolve addr K init (H t) Q i j) =
      𝔼 h : X → Y, evolve addr K init h Q i j := by
  simpa using weighted addr K init ind Q i j ∅ (fun _ => 1) (by simp)

/-- The actual unitary matrix for a query followed by a hash-independent mixer:
the hash selects a permutation of the incoming basis state. -/
def queryMatrix (addr : I → X) (shift : Y → I → I)
    (mix : Matrix I I ℂ) (h : X → Y) : Matrix I I ℂ :=
  fun i a => mix i (shift (h (addr a)) a)

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y] in
theorem evolve_matrix_step (addr : I → X) (shift : Y → I → I)
    (mix : ℕ → Matrix I I ℂ) (init : Matrix I I ℂ) (h : X → Y) (n : ℕ) :
    let K := fun l i j a b y z => mix l i (shift y a) * star (mix l j (shift z b))
    let D : Matrix I I ℂ := evolve addr K init h n
    let U := queryMatrix addr shift (mix n) h
    evolve addr K init h (n+1) = U * D * U.conjTranspose := by
  classical
  have expand (U D : Matrix I I ℂ) (i j : I) :
      (U * D * U.conjTranspose) i j = ∑ a, ∑ b, (U i a * star (U j b)) * D a b := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  intro K D U
  funext i j
  exact (expand U D i j).symm

section Packet
open QromOT.BatchOTq QromOT.BatchOT
variable (P : Params) [Nonempty P.Packet]

/-- The packet and digest registers may themselves be in superposition. All
additional work, including reference wires, can be included in the basis I.
The mixer takes the post-XOR basis; invalid codes receive the all-zero digest. -/
noncomputable def runBind (input : I → Fin (bits P.Packet) → Bool)
    (shift : (Fin P.wb → Bool) → I → I) (mix : ℕ → Matrix I I ℂ)
    (init : Matrix I I ℂ) (table : P.BindTable) : ℕ → Matrix I I ℂ
  | 0 => init
  | n+1 =>
    let U : Matrix I I ℂ := fun i a => mix n i (shift (bindFun P table (input a)) a)
    U * runBind input shift mix init table n * U.conjTranspose

theorem bind_eq_random (input : I → Fin (bits P.Packet) → Bool)
    (shift : (Fin P.wb → Bool) → I → I) (mix : ℕ → Matrix I I ℂ)
    (init : Matrix I I ℂ) (Q : ℕ) {H : Seed → P.BindTable}
    (ind : IsKWiseIndependentHash (2*Q) H) (i j : I) :
    (𝔼 t, runBind P input shift mix init (H t) Q i j) =
      𝔼 h : P.BindTable, runBind P input shift mix init h Q i j := by
  classical
  let dec (a : I) := decode P.Packet (input a)
  let addr (a : I) := (dec a).getD (Classical.choice inferInstance)
  let act (y : BitVec P.wb) (a : I) := shift
    (if (dec a).isSome then bitVecEquiv P.wb y else fun _ => false) a
  let K := fun n i j a b y z => mix n i (act y a) * star (mix n j (act z b))
  have eqRun (h : P.BindTable) (n : ℕ) : runBind P input shift mix init h n =
      evolve addr K init h n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change _ * runBind P input shift mix init h n * _ = _
      rw [ih, evolve_matrix_step addr act mix init h n]
      have point (a : I) : shift (bindFun P h (input a)) a = act (h (addr a)) a := by
        unfold bindFun
        change shift (match dec a with | some x => _ | none => _) a = _
        cases e : dec a <;> simp [act, addr, e]
      simp only [point]
      rfl
  simpa only [eqRun] using seeded_eq_random addr K init Q ind i j

/-- A seeded polynomial backend for the actual packet/digest signature. The
field codec is explicit: enc is injective and each digest has equal mass via
a surjective additive map and a relabeling. -/
theorem polynomial_bind {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddGroup G] [Fintype G] [DecidableEq G] (enc : P.Packet ↪ F)
    (out : F →+ G) (onto : Function.Surjective out) (bitsOut : G ≃ BitVec P.wb)
    (input : I → Fin (bits P.Packet) → Bool)
    (shift : (Fin P.wb → Bool) → I → I) (mix : ℕ → Matrix I I ℂ)
    (init : Matrix I I ℂ) (Q : ℕ) (i j : I) :
    (𝔼 c : Fin (2*Q) → F, runBind P input shift mix init
      (fun x => bitsOut (out (polynomialHash c (enc x)))) Q i j) =
      𝔼 h : P.BindTable, runBind P input shift mix init h Q i j :=
  bind_eq_random P input shift mix init Q
    ((((isKWiseIndependentHash_polynomialHash (F := F) (2*Q)).comp enc.injective
      ).comp_surjective_addMonoidHom out onto).map_equiv bitsOut) i j
omit [Nonempty P.Packet] in
/-- The matrix used by runBind with the native XOR wire layout is exactly
the product of the caller's mixer and the existing cslib packet-hash gate. -/
theorem native_bind_step (h : P.BindTable)
    (mix : Matrix (Fin (bits P.Packet + P.wb) → Bool) (Fin (bits P.Packet + P.wb) → Bool) ℂ) :
    (fun i a => mix i (Cslib.Quantum.xorPerm (bindFun P h) a) : Matrix _ _ ℂ) =
      mix * (Cslib.Quantum.xorGate (bindFun P h) : Matrix _ _ ℂ) := by
  classical
  funext i a
  let f := bindFun P h
  change mix i _ = ∑ z, mix i z *
    (Cslib.Quantum.xorGate f : Matrix (Fin (bits P.Packet + P.wb) → Bool) _ ℂ) z a
  simp_rw [Cslib.Quantum.xorGate_apply, mul_ite, mul_one, mul_zero]
  simp [f]

/-- Fully specified seed law for one query, using independent binary matrix
rows and an offset. This instantiation requires no field-selection hypothesis. -/
abbrev AffineSeed := (Fin P.wb → Cslib.BitString (bits P.Packet)) × Cslib.BitString P.wb

noncomputable def affineTable (s : AffineSeed P) : P.BindTable := fun p =>
  (bitVecEquiv P.wb).symm (Cslib.BitString.LinearHash.affineHash s (code P.Packet p))

omit [Nonempty P.Packet] in
/-- On the raw wires validity is the validity test of the packet code. Evaluating the seeded
affine hash needs no enumeration or inverse lookup of the packet type. -/
theorem affine_raw (s : AffineSeed P) (x : Fin (bits P.Packet) → Bool) :
    bindFun P (affineTable P s) x =
      if (decode P.Packet x).isSome then
        Cslib.BitString.LinearHash.affineHash s x else fun _ => false := by
  cases e : decode P.Packet x with
  | none => simp [bindFun, e]
  | some p =>
    have hx := code_of_decode_eq_some e
    simp only [bindFun, e, Option.isSome_some, ite_true, affineTable, Equiv.apply_symm_apply, hx]

theorem affine_one_query (input : I → Fin (bits P.Packet) → Bool)
    (shift : (Fin P.wb → Bool) → I → I) (mix : ℕ → Matrix I I ℂ)
    (init : Matrix I I ℂ) (i j : I) :
    (𝔼 s : AffineSeed P, runBind P input shift mix init (affineTable P s) 1 i j) =
      𝔼 h : P.BindTable, runBind P input shift mix init h 1 i j := by
  apply bind_eq_random
  have pair := Cslib.BitString.LinearHash.isPairwiseIndependentHash_affineHash P.wb (bits P.Packet)
  exact (((isKWiseIndependentHash_two_iff.mpr ⟨pair, inferInstance⟩).comp
    (code P.Packet).injective).map_equiv (bitVecEquiv P.wb).symm)

end Packet

/-! Work of a reversible Horner evaluator. A word instruction adds a product
and a coefficient into a distinct target register. Its inverse subtracts the
same quantity. Using a fresh register for each step makes all garbage removable.
Only registers 0 through k are addressed for k coefficients.
Costs are supplied in units of the chosen implementation, including inverses. -/
namespace Work
structure Program (R : Type) where
  action : R ≃ R
  work : ℕ

def Program.seq {R} (p q : Program R) : Program R :=
  ⟨p.action.trans q.action, p.work + q.work⟩

def Program.undo {R} (p : Program R) : Program R := ⟨p.action.symm, p.work⟩

variable {F : Type} [Field F]

def stage (x c : F) (i : ℕ) : (ℕ → F) ≃ (ℕ → F) where
  toFun v := Function.update v (i+1) (v (i+1) + (v i * x + c))
  invFun v := Function.update v (i+1) (v (i+1) - (v i * x + c))
  left_inv v := by
    ext j
    by_cases e : j = i+1
    · subst j; simp
    · simp [Function.update_of_ne e]
  right_inv v := by
    ext j
    by_cases e : j = i+1
    · subst j; simp
    · simp [Function.update_of_ne e]

def forward (x : F) (c : ℕ → F) (stepCost : ℕ) : ℕ → Program (ℕ → F)
  | 0 => ⟨Equiv.refl _, 0⟩
  | n+1 => (forward x c stepCost n).seq ⟨stage x (c n) n, stepCost⟩

private theorem untouched (x : F) (c : ℕ → F) (t n j : ℕ) (v : ℕ → F) (hj : n < j) :
    (forward x c t n).action v j = v j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Function.update _ (n+1) _ j = _
    rw [Function.update_of_ne (by omega : j ≠ n+1)]
    exact ih (by omega)

def value (x : F) (c : ℕ → F) : ℕ → F
  | 0 => 0
  | n+1 => value x c n * x + c n

theorem forward_value (x : F) (c : ℕ → F) (t n : ℕ) :
    (forward x c t n).action 0 n = value x c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Function.update _ (n+1) _ (n+1) = _
    rw [Function.update_self]
    change (forward x c t n).action 0 (n+1) + ((forward x c t n).action 0 n * x + c n) = _
    rw [untouched x c t n (n+1) 0 (by omega), ih]
    simp [value]

theorem forward_cost (x : F) (c : ℕ → F) (t n : ℕ) :
    (forward x c t n).work = n*t := by
  induction n with
  | zero => simp [forward]
  | succ n ih => simp [forward, Program.seq, ih, Nat.succ_mul]

/-- Reverse the coefficient order once at setup. -/
theorem value_polynomial (x : F) (k : ℕ) (c : ℕ → F) :
    value x c k = polynomialHash (fun i : Fin k => c (Fin.rev i).val) x := by
  change value x c k = polynomialHash ((fun i : Fin k => c i.val) ∘ Fin.rev) x
  rw [← coeffPolyHash_eq_polynomialHash_rev x (fun i : Fin k => c i.val)]
  unfold coeffPolyHash
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Fin.foldl_succ_last]
    exact congrArg (fun a => a*x+c k) ih

/-- The output register is separate from all Horner scratch registers. -/
def liftScratch {R B : Type} (p : Program R) : Program (R × B) :=
  ⟨p.action.prodCongr (Equiv.refl _), p.work⟩

def copyDigest {B : Type} (out : F → B) (update : B → B ≃ B) (k cost : ℕ) :
    Program ((ℕ → F) × B) :=
  ⟨{ toFun := fun (v,b) => (v, update (out (v k)) b)
     invFun := fun (v,b) => (v, (update (out (v k))).symm b)
     left_inv := by intro ⟨v,b⟩; simp
     right_inv := by intro ⟨v,b⟩; simp }, cost⟩

def cleanQuery {B : Type} (out : F → B) (update : B → B ≃ B)
    (x : F) (c : ℕ → F) (k stepCost copyCost : ℕ) : Program ((ℕ → F) × B) :=
  let p := liftScratch (B := B) (forward x c stepCost k)
  (p.seq (copyDigest out update k copyCost)).seq p.undo

theorem cleanQuery_action {B : Type} (out : F → B) (update : B → B ≃ B)
    (x : F) (c : ℕ → F) (k t u : ℕ) (b : B) :
    (cleanQuery out update x c k t u).action (0,b) =
      (0, update (out (polynomialHash (fun i : Fin k => c (Fin.rev i).val) x)) b) := by
  change ((forward x c t k).action.symm ((forward x c t k).action 0),
      update (out ((forward x c t k).action 0 k)) b) = _
  rw [Equiv.symm_apply_apply, forward_value, value_polynomial]

/-- Q logical queries use one shared seed of 2Q field words. T counts work:
setup once and a forward pass, output update and inverse pass per query.
The step cost prices either direction of the word instruction; codec and
control costs must be included when pricing a physical oracle port. -/
theorem total_work {B : Type} (out : F → B) (update : B → B ≃ B)
    (x : F) (c : ℕ → F) (Q stepCost copyCost setupCost : ℕ) :
    setupCost + Q * (cleanQuery out update x c (2*Q) stepCost copyCost).work =
      setupCost + Q * (4*Q*stepCost + copyCost) := by
  simp only [cleanQuery, Program.seq, Program.undo, liftScratch, copyDigest, forward_cost]
  ring

end Work
/-! Concrete cost on the affine (one-query) path. Each iteration adds the
product of a seed bit and an input bit into the output bit (one Toffoli).
Adding the seed offset is one CNOT. The seed and packet registers are read
only. Each row uses its own target. -/
namespace AffineWork
open Cslib
def row : (n : ℕ) → BitString n → BitString n → Bool → Bool × ℕ
  | 0, _, _, y => (y, 0)
  | n+1, a, x, y =>
    let next := row n (fun i => a i.succ) (fun i => x i.succ) (y + a 0 * x 0)
    (next.1, next.2 + 1)

theorem row_spec (n : ℕ) (a x : BitString n) (y : Bool) :
    row n a x y = (y + dotProduct a x, n) := by
  induction n generalizing y with
  | zero => simp [row, dotProduct]
  | succ n ih => simp [row, ih, dotProduct, Fin.sum_univ_succ, add_assoc]

def eval {w n : ℕ} (s : (Fin w → BitString n) × BitString w) (x : BitString n)
    (y : BitString w) : BitString w × ℕ :=
  let r (i : Fin w) := row n (s.1 i) x (y i + s.2 i)
  (fun i => (r i).1, ∑ i, ((r i).2 + 1))

theorem eval_spec {w n : ℕ} (s : (Fin w → BitString n) × BitString w) (x : BitString n)
    (y : BitString w) :
    eval s x y = (y + BitString.LinearHash.affineHash s x, w*(n+1)) := by
  apply Prod.ext
  · funext i
    change (row n (s.1 i) x (y i + s.2 i)).1 = y i + (dotProduct (s.1 i) x + s.2 i)
    rw [row_spec]
    simp only [add_assoc, add_comm (s.2 i)]
  · simp [eval, row_spec]

/-- Compute the affine digest into zero scratch, conditionally XOR it into
the target and erase it. The flag is computed and uncomputed separately.
One controlled XOR per digest bit is charged even on invalid inputs. -/
def guarded {w n : ℕ} (s : (Fin w → BitString n) × BitString w) (x : BitString n)
    (y : BitString w) (valid : Bool) (compareCost : ℕ) : BitString w × BitString w × ℕ :=
  let (tmp, first) := eval s x 0
  let answer := if valid then y + tmp else y
  let (scratch, last) := eval s x tmp
  (answer, scratch, compareCost + first + w + last + compareCost)

open QromOT.BatchOTq QromOT.BatchOT in
theorem guarded_bind (P : Params) (s : AffineSeed P)
    (x : Fin (bits P.Packet) → Bool) (y : BitString P.wb) (g : ℕ) :
    guarded s x y (decode P.Packet x).isSome g =
      (y + bindFun P (affineTable P s) x, 0,
        2*g + 2*P.wb*(bits P.Packet+1) + P.wb) := by
  rw [affine_raw]
  simp only [guarded, eval_spec, zero_add]
  have z (v : BitString P.wb) : v + v = 0 := by
    funext i
    change v i + v i = false
    cases v i <;> rfl
  rw [z]
  have cost : g + P.wb*(bits P.Packet+1) + P.wb + P.wb*(bits P.Packet+1) + g =
      2*g + 2*P.wb*(bits P.Packet+1) + P.wb := by ring
  rw [cost]
  cases (decode P.Packet x).isSome
  · simp
    rfl
  · rfl

end AffineWork

end QromOT.PacketHash
