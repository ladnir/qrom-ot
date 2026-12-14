module

public import QromOT.Concrete.Decoding.Main
public import QromOT.Algebra.Sender.Batch169
public import QromOT.Security.Receiver.Sim
public import QromOT.Security.Receiver.Glue
public import QromOT.Security.Sender.SimS.Sim

/-!
# The instance `batch169`: samplers, soundness, instances

The concrete data the four case theorems need at `Instance.batch169`.

* **Instances.** `Nonempty` of `batch169.Table`, `Seed`, `OutSeed`, `{Δ // π Δ = 1}`, `Salt`,
  `Offset`, `OutSalt`, `RowPub`, `EncCoins`: the eight instances of `ReceiverCase`, `SenderCase`
  and `PassiveCase`, and the one `encS169` needs.
* **The encryption-coin sampler** `encS169`: one uniform draw of a row's encryption coins.
  `encS169_eval : encS169.eval = batch169.encLaw` (the law is uniform), one call.
* **The key-coin sampler** `keyS169`: one uniform draw of a pair of fair bits per coefficient of
  `(s, e) ∈ R² × R³`, each pair read as `ternIdx` (`b₁ - b₂ ∈ {-1, 0, 1}`).
  `keyS169_eval : keyS169.eval = batch169.keyLaw` (every coefficient independently `CBD₁`), one
  call.
* `sound169 : batch169.Sound`, `batch169Sound` at `decFail = 2⁻⁶⁹` with stream 2's
  `decBound_batch169`; `hpad169`, the pad law.
* `rowsCoin169_isQueryBounded`: the coin of the receiver simulator's rows part makes at most
  `169 + 2` calls.

## Main definitions

* `encS169`, `keyS169`, `sound169`.

## Main results

* `encS169_eval`, `keyS169_eval`, `encS169_isQueryBounded`, `keyS169_isQueryBounded`,
  `hpad169`, `rowsCoin169_isQueryBounded`.
-/

@[expose] public noncomputable section

namespace QromOT.BatchOTq.Final.Batch169

open QromOT.BatchOT QromOT.BatchOT.Instance Cslib Cslib.Probability.PMF
open QromOT.BatchOT.Ring512 (q R)
open OracleComp (IsQueryBounded IsCostBounded)

/-! ### Instances -/

/-- The value types of the main table of `batch169` are inhabited. -/
theorem nonempty_out169 : ∀ d : Dom, Nonempty (batch169.Out d)
  | .setupRow => ⟨(0 : Matrix (Fin 3) (Fin 2) R)⟩
  | .setupShared => ⟨(0 : Fin 2 → R)⟩
  | .addrH => ⟨(0 : Fin 576 → ZMod 2)⟩
  | .addrF => ⟨(0 : Fin 3 → R)⟩
  | .checkExp => ⟨(0 : Fin 1989 → Fin 64 → ZMod 2)⟩
  | .tweakExp => ⟨(0 : Fin 271 → ZMod 2)⟩
  | .bit => ⟨(0 : ZMod 2)⟩
  | .out => ⟨(0 : Fin 128 → ZMod 2)⟩

instance instNonemptyTable169 : Nonempty batch169.Table :=
  ⟨fun a => (nonempty_out169 a.1).some⟩

instance instNonemptySeed169 : Nonempty batch169.Seed := ⟨(0 : Bits272)⟩

instance instNonemptyOutSeed169 : Nonempty batch169.OutSeed :=
  CorruptSender.Batch169.nonempty_outSeed

instance instNonemptyOdd169 : Nonempty {Δ : batch169.L // batch169.π Δ = 1} :=
  ⟨⟨(Fin.cons 1 0 : Label), rfl⟩⟩

instance instNonemptySalt169 : Nonempty batch169.Salt := ⟨(0 : Bits272)⟩

instance instNonemptyOffset169 : Nonempty batch169.Offset := ⟨(0 : Fin 281 → ZMod q)⟩

instance instNonemptyOutSalt169 : Nonempty batch169.OutSalt := ⟨(0 : Bits272)⟩

instance instNonemptyRowPub169 : Nonempty batch169.RowPub := ⟨(0 : Matrix (Fin 3) (Fin 2) R)⟩

instance instNonemptyEncCoins169 : Nonempty batch169.EncCoins :=
  inferInstanceAs (Nonempty EncCoins)

/-! ### The encryption-coin sampler -/

/-- **The encryption coins of one row**: one uniform draw. -/
def encS169 : ProbComp batch169.EncCoins := ProbComp.uniform EncCoins

/-- `encS169` realises `batch169.encLaw`, the uniform law on the encryption coins. -/
theorem encS169_eval : encS169.eval = batch169.encLaw :=
  ProbComp.eval_uniform EncCoins

/-- `encS169` makes one call. -/
theorem encS169_isQueryBounded : IsQueryBounded encS169 1 :=
  uniform_isQueryBounded EncCoins

/-! ### The key-coin sampler -/

/-- Pairs of fair bits, one per coefficient of `k` ring elements. -/
abbrev BitPairs (k : ℕ) : Type := Fin k → Fin 512 → Bool × Bool

/-- Read every pair of bits as a `tern` index. -/
def ternOf (k : ℕ) (u : BitPairs k) : Fin k → Fin 512 → Fin 3 := fun i j => ternIdx (u i j)

/-- **The key coins of one row**: one uniform draw of the bit pairs of `(s, e)`, read by
`ternIdx`. -/
def keyS169 : ProbComp batch169.KeyCoins :=
  Prod.map (ternOf 2) (ternOf 3) <$> ProbComp.uniform (BitPairs 2 × BitPairs 3)

/-- Uniform bit pairs read by `ternIdx` are `ternPi k`. -/
theorem uniform_map_ternOf (k : ℕ) :
    (uniformOfFintype (BitPairs k)).map (ternOf k) = ternPi k := by
  rw [ternPi, tern]
  simp only [Cslib.Probability.PMF.pi_map, Cslib.Probability.PMF.pi_uniformOfFintype]
  rfl

/-- `keyS169` realises `batch169.keyLaw`: every coefficient of `(s, e)` independently `CBD₁`. -/
theorem keyS169_eval : keyS169.eval = batch169.keyLaw := by
  change (Prod.map (ternOf 2) (ternOf 3) <$> ProbComp.uniform (BitPairs 2 × BitPairs 3)).eval =
    keyLaw
  rw [ProbComp.eval_map, ProbComp.eval_uniform, ← uniformOfFintype_prod, PMF.map_bind, keyLaw,
    ← uniform_map_ternOf 2, ← uniform_map_ternOf 3, PMF.bind_map]
  congr 1
  funext a
  simp only [Function.comp_apply, PMF.map_comp]
  rfl

/-- `keyS169` makes one call. -/
theorem keyS169_isQueryBounded : IsQueryBounded keyS169 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (uniform_isQueryBounded _)

/-! ### Soundness -/

/-- **The properties of `batch169`**, with the honest decoding failure bound `2⁻⁶⁹` of stream 2
(`DecBound.decBound_batch169`). -/
def sound169 : batch169.Sound := batch169Sound (2 ^ (-69 : ℤ)) DecBound.decBound_batch169

theorem sound169_decFail : sound169.decFail = 2 ^ (-69 : ℤ) := rfl

/-- **The pad law** at `batch169`: pads have exponent 2. -/
theorem hpad169 : ∀ x : batch169.Pad, x + x = 0 := sound169.pad_two

/-! ### The coin of the receiver simulator's rows part -/

/-- The coin of `rowsPart batch169 encS169` (two offsets and the encryption coins of the 169 rows)
makes at most `169 + 2` calls. -/
theorem rowsCoin169_isQueryBounded :
    IsQueryBounded (Receiver.Glue.rowsPart batch169 encS169).coinS
      (Fintype.card batch169.Row * 1 + 2) := by
  have u := uniform_isQueryBounded
  have hs := samplePi_isQueryBounded (ι := batch169.Row) encS169_isQueryBounded
  exact ((u _).bind fun _ => (u _).bind fun _ => hs.bind fun _ => IsCostBounded.pure _ 0).mono
    (by omega)

end QromOT.BatchOTq.Final.Batch169
