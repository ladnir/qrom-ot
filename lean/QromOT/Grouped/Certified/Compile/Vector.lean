import QromOT.Grouped.Certified.Compile.Core
import CslibFrontier.Tactic.RealizePPT

/-! # X1b: the vector combinator of the compiler

`Reads.vector n f` runs `f 0, …, f (n-1)` in index order and returns the tuple. Its compiled form
is a bounded loop (`IsOraclePPTOn.iterateWith_of_bounded_growth`) over the state
`(position, accumulated word)`: each step runs the body word program at the current position and
appends its output word (`vectorStep`). Since a body word has the fixed element width, each step
grows the state by a polynomially bounded amount.

The accumulated word is the concatenation of the element words in index order, which is the word
of the tuple code `BitCode.pi` (`word_pi`): block `j` of `unblock` sits at bits
`j * width, …, j * width + width - 1`.

Interface (FOUR-WAY-PLAN2.md Appendix C, statement unchanged): `Compiled.vector`. Additionally
`Compiled.vectorOf` (a polynomial width bound instead of a unary width program) and the nested form
`Compiled.vector₂` for a vector of vectors, with output code `((code a).pi (n a)).pi (m a)`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open FS.Growing FourWay

/-! ### The word of a tuple code -/

/-- **The word of a tuple is the concatenation of the component words in index order.** -/
theorem word_pi {X : Type} (A : BitCode X) (k : ℕ) (v : Fin k → X) :
    word (A.pi k) v = (List.ofFn fun j => word A (v j)).flatten := by
  change List.ofFn (BitCode.unblock fun j => A.enc (v j)) = _
  rw [List.ofFn_mul]
  congr 1
  refine congrArg List.ofFn (funext fun j => congrArg List.ofFn (funext fun t => ?_))
  have h : (⟨j.val * A.width + t.val, by
      calc j.val * A.width + t.val < j.val * A.width + A.width := by omega
        _ = (j.val + 1) * A.width := by ring
        _ ≤ k * A.width := Nat.mul_le_mul_right _ j.isLt⟩ : Fin (k * A.width)) =
      finProdFinEquiv (j, t) := Fin.ext (by simp [finProdFinEquiv_apply_val]; ring)
  rw [h]
  simp [BitCode.unblock]

/-! ### The loop -/

section Loop
variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool}

/-- One step of the vector loop: run the body at the current position and append its word. -/
def vectorStep (run : α × ℕ → FunctionOracleComp Op (List Bool)) (a : α) (s : ℕ × List Bool) :
    FunctionOracleComp Op (ℕ × List Bool) :=
  (fun w => (s.1 + 1, s.2 ++ w)) <$> run (a, s.1)

/-- The vector loop: `m a` steps from position `0` and the empty word; output the word. -/
def vectorRun (m : α → ℕ) (run : α × ℕ → FunctionOracleComp Op (List Bool)) (a : α) :
    FunctionOracleComp Op (List Bool) :=
  Prod.snd <$> OracleComp.iterate (m a) (vectorStep run a) (0, [])

/-- **The vector loop is polynomial time** when every body output has a polynomially bounded
length. -/
theorem vectorRun_ppt {m : α → ℕ} (hm : ComputableInPolyTime m i encUnary)
    {run : α × ℕ → FunctionOracleComp Op (List Bool)}
    (hrun : IsOraclePPTOn (encProd i encUnary) encBits run)
    {width : α → ℕ} (hw : PolyBounded (fun a => (i a).length) width)
    (hb : ∀ a j, ∀ w ∈ OracleComp.support (run (a, j)), w.length ≤ width a) :
    IsOraclePPTOn i encBits (vectorRun m run) := by
  have hstep : IsOraclePPTOn (encProd i (encProd encUnary encBits)) (encProd encUnary encBits)
      (fun x : α × ℕ × List Bool => vectorStep run x.1 x.2) := by
    have harg : ComputableInPolyTime (fun x : α × ℕ × List Bool => (x.1, x.2.1))
        (encProd i (encProd encUnary encBits)) (encProd i encUnary) := by
      realize_ppt
    have hout : ComputableInPolyTime
        (fun x : (α × ℕ × List Bool) × List Bool => (x.1.2.1 + 1, x.1.2.2 ++ x.2))
        (encProd (encProd i (encProd encUnary encBits)) encBits) (encProd encUnary encBits) := by
      realize_ppt
    exact (hrun.preprocess harg).map_with hout
  have hstart : ComputableInPolyTime (fun _ : α => ((0 : ℕ), ([] : List Bool))) i
      (encProd encUnary encBits) := by
    realize_ppt
  have hpoly : PolyBounded (fun a => (i a).length) (fun a => 2 * width a + 2) :=
    ((PolyBounded.const 2).mul hw).add (PolyBounded.const 2)
  have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth hm hstart hstep hpoly
    (fun a s next hn => by
      unfold vectorStep at hn
      obtain ⟨w, hw', rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hn
      have h : w.length ≤ width a := hb a s.1 w hw'
      simp only [encProd_apply, List.length_append, length_delimit, encUnary_apply,
        List.length_replicate]
      simp only [encBits, Function.Embedding.coeFn_mk, id, List.length_append] at *
      omega)
  exact hloop.map (ComputableInPolyTime.snd _ _)

end Loop

/-! ### Exactness and the combinator -/

section Compiled
variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}
  (F : Fetcher Op i κ)

/-- **The vector loop computes the concatenated words.** From position `j₀` and word `acc`,
`n` steps run the elements `j₀, …, j₀ + n - 1` in index order and append their words. -/
theorem vectorStep_iterate {Y : Type} (a : α) (code : BitCode Y)
    (run : α × ℕ → FunctionOracleComp Op (List Bool)) (p : ℕ → (shape (κ a)).Code Y)
    (hrun : ∀ j, run (a, j) = word code <$> F.interp a (p j)) (n j₀ : ℕ) (acc : List Bool) :
    OracleComp.iterate n (vectorStep run a) (j₀, acc) =
      (fun v : Fin n → Y => (j₀ + n, acc ++ (List.ofFn fun t => word code (v t)).flatten)) <$>
        F.interp a (Reads.vector n fun t => p (j₀ + t)) := by
  induction n generalizing j₀ acc with
  | zero =>
    simp [Reads.vector, interp_pure, OracleComp.iterate]
  | succ n ih =>
    have hf : (fun t : Fin n => p (j₀ + ↑t.succ)) = fun t : Fin n => p (j₀ + 1 + ↑t) := by
      funext t
      congr 1
      simp only [Fin.val_succ]
      omega
    rw [OracleComp.iterate_succ_bind]
    simp only [Reads.vector, vectorStep, hrun, interp_bind, Fin.val_zero,
      Nat.add_zero, hf, Functor.map_map, bind_map_left, map_bind, ih, bind_pure_comp, interp_map]
    refine bind_congr fun x => ?_
    congr 1
    funext v
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons,
      List.append_assoc, Prod.mk.injEq]
    exact ⟨by omega, trivial⟩

/-- `Compiled.vector` with a polynomial bound on the element width (used for nesting). -/
def Compiled.vectorOf {Y : α → Type} (code : (a : α) → BitCode (Y a)) (m : α → ℕ)
    (hm : ComputableInPolyTime m i encUnary)
    (hw : PolyBounded (fun a => (i a).length) (fun a => (code a).width))
    (p : (a : α) → ℕ → (shape (κ a)).Code (Y a))
    (body : WordStage (Op := Op) (encProd i encUnary) (fun b : α × ℕ => code b.1)
      (fun b => F.interp b.1 (p b.1 b.2))) :
    Compiled F (fun a => (code a).pi (m a))
      (fun a => Reads.vector (m a) (fun j => p a j)) where
  run := vectorRun m body.run
  ppt := vectorRun_ppt hm body.ppt hw fun a j w hw => by
    rw [body.exact] at hw
    obtain ⟨y, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hw
    exact List.length_ofFn.le
  exact a := by
    unfold vectorRun
    rw [vectorStep_iterate F a (code a) body.run (p a) (fun j => body.exact (a, j)) (m a) 0 []]
    simp only [Functor.map_map, Nat.zero_add, List.nil_append]
    exact congrArg (· <$> _) (funext fun v => (word_pi (code a) (m a) v).symm)

/-- A vector of compiled codes in index order (`Reads.vector`): the body is compiled over the
index extended by the unary position. -/
def Compiled.vector {Y : α → Type} (code : (a : α) → BitCode (Y a)) (m : α → ℕ)
    (hm : ComputableInPolyTime m i encUnary)
    (width : ComputableInPolyTime (fun a => (code a).width) i encUnary)
    (p : (a : α) → ℕ → (shape (κ a)).Code (Y a))
    (body : WordStage (Op := Op) (encProd i encUnary) (fun b : α × ℕ => code b.1)
      (fun b => F.interp b.1 (p b.1 b.2))) :
    Compiled F (fun a => (code a).pi (m a))
      (fun a => Reads.vector (m a) (fun j => p a j)) :=
  Compiled.vectorOf F code m hm width.polyBounded p body

/-- **A vector of vectors**, compiled from a body over the index extended by both positions
(outer position first). The output code is the tuple of tuples. -/
def Compiled.vector₂ {Y : α → Type} (code : (a : α) → BitCode (Y a)) (m n : α → ℕ)
    (hm : ComputableInPolyTime m i encUnary) (hn : ComputableInPolyTime n i encUnary)
    (width : ComputableInPolyTime (fun a => (code a).width) i encUnary)
    (p : (a : α) → ℕ → ℕ → (shape (κ a)).Code (Y a))
    (body : WordStage (Op := Op) (encProd (encProd i encUnary) encUnary)
      (fun b : (α × ℕ) × ℕ => code b.1.1) (fun b => F.interp b.1.1 (p b.1.1 b.1.2 b.2))) :
    Compiled F (fun a => ((code a).pi (n a)).pi (m a))
      (fun a => Reads.vector (m a) (fun j => Reads.vector (n a) (fun j' => p a j j'))) :=
  Compiled.vectorOf F (fun a => (code a).pi (n a)) m hm
    (hn.polyBounded.mul width.polyBounded) (fun a j => Reads.vector (n a) fun j' => p a j j')
    (Compiled.vector (F.comap (encProd i encUnary) Prod.fst (ComputableInPolyTime.fst i encUnary))
      (fun b => code b.1) (fun b => n b.1) (hn.comp (ComputableInPolyTime.fst i encUnary))
      (width.comp (ComputableInPolyTime.fst i encUnary)) (fun b j' => p b.1 b.2 j') body)

/-- Spike S2: a vector of returned bit strings. The body may be any `Compiled` over the fetcher
reindexed along `Prod.fst` (definitionally the `WordStage` that `Compiled.vector` asks for). -/
example (n : ℕ) (m : α → ℕ) (hm : ComputableInPolyTime m i encUnary)
    (x : α → ℕ → (Fin n → Bool))
    (hx : ComputableInPolyTime (fun b : α × ℕ => word (BitCode.bits n) (x b.1 b.2))
      (encProd i encUnary) encBits) :
    Compiled F (fun a => (BitCode.bits n).pi (m a))
      (fun a => Reads.vector (m a) (fun j => pure (x a j))) :=
  Compiled.vector F (fun _ => BitCode.bits n) m hm (ComputableInPolyTime.const _)
    (fun a j => pure (x a j))
    (Compiled.pure (F.comap _ Prod.fst (ComputableInPolyTime.fst i encUnary))
      (fun b => x b.1 b.2) hx)

end Compiled

end QromOT.BatchOT.Grouped.Lattice.Certified
