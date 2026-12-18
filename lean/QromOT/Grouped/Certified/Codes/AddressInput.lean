import QromOT.Grouped.Certified.Sizes
import QromOT.Regev.Encoding.Inputs
import QromOT.Efficiency.Execution.PartyUniformTagged
import QromOT.Efficiency.Simulator.Validity

/-! # W2a: word codes for the typed inputs of the twelve oracle purposes

For each `d : Purpose` the input type `(shape k).Input d` gets a fixed-width `BitCode`,
`inputCode k d`, built from the structural constructors of `Efficiency/Cost/BitCode.lean`:

* a group index `Fin (n k)` and an output index `Fin P.n` in `⌈log₂ n k⌉` binary digits
  (`groupCode`), a check index `Fin (count k)` in `⌈log₂ count k⌉` digits (`checkIxCode`);
* bit vectors (`Bits m`, `ZMod 2`) as their bits (`bitsCode`, `bitCode`), a branch
  `Digit = Fin 2 → ZMod 2` in two bits;
* functions out of `Fin m` (and out of `ZMod 2 = Fin 2`) as consecutive blocks (`BitCode.pi`),
  functions out of a branch as four blocks in the order of `digitEquiv` (`digitFun`);
* tuples side by side (`BitCode.prod`); the challenge pair of digests by `digestsCode`.

Every input code has a uniform unary width program (`inputWidth`) and a uniform validator
(`inputValidity`): a word is accepted iff it is the code of an input. Most fields are full
codes (every word of the right length is valid); the only partial fields are the indices.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open FS.Growing FS.Asym
open Global Global.CertifiedPartyUniform Global.CertifiedNetworkPorts
open Global.RegevField (valid_full bits_full pi_full finValidity)

/-! ### Component codes -/

/-- A group index in `⌈log₂ n k⌉` binary digits. -/
def groupCode (k : ℕ) : BitCode (Fin (n k)) :=
  BitCode.fin (n k) (Nat.clog 2 (n k)) (Nat.le_pow_clog Nat.one_lt_two _)

/-- A check index in `⌈log₂ count k⌉` binary digits. -/
def checkIxCode (k : ℕ) : BitCode (Fin (count k)) :=
  BitCode.fin (count k) (Nat.clog 2 (count k)) (Nat.le_pow_clog Nat.one_lt_two _)

/-- A branch `a : Fin 2 → ZMod 2`, coefficient `a 0` first. -/
def digitCode : BitCode Layout.Digit := bitsCode 2

/-- The explicit enumeration of the four branches: `a ↦ a 0 + 2 a 1`. -/
def digitEquiv : Layout.Digit ≃ Fin 4 :=
  (finFunctionFinEquiv : (Fin 2 → Fin 2) ≃ Fin (2 ^ 2)).trans (finCongr (by norm_num))

/-- A function out of the branches: four blocks, in the order of `digitEquiv`. -/
def digitFun {X : Type} (c : BitCode X) : BitCode (Layout.Digit → X) :=
  (c.pi 4).transfer (Equiv.arrowCongr digitEquiv (Equiv.refl X))

/-- Two-head ciphertexts per group: `G → H → RowCt` with `H = ZMod 2`. -/
def ctGrid (k : ℕ) : BitCode (Fin (n k) → ZMod 2 → CT k) := ((ctCode k).pi 2).pi (n k)

/-- The masked label extras per group and branch: `G → A → (I → L)`. -/
def extraGrid (k : ℕ) : BitCode (Fin (n k) → Layout.Digit → Fin 2 → Bits (label k)) :=
  (digitFun ((bitsCode (label k)).pi 2)).pi (n k)

/-- The first message: per group, the key shift and the two pad layers. -/
def firstCode (k : ℕ) :
    BitCode (Fin (n k) → Bits (keySize k) × ((Fin (n k) → Layout.Digit) × (Fin (n k) → Layout.Digit))) :=
  ((bitsCode (keySize k)).prod ((digitCode.pi (n k)).prod (digitCode.pi (n k)))).pi (n k)

/-- The bound body: salt, two (empty) offsets, the ciphertext heads and the masked extras. -/
def bodyCode (k : ℕ) :
    BitCode (Bits (2 * k) × Bits 0 × Bits 0 × (Fin (n k) → ZMod 2 → CT k) ×
      (Fin (n k) → Layout.Digit → Fin 2 → Bits (label k))) :=
  (bitsCode (2 * k)).prod ((bitsCode 0).prod ((bitsCode 0).prod ((ctGrid k).prod (extraGrid k))))

/-! ### The input code of each purpose -/

/-- **The input code** of the purpose `d`. -/
def inputCode (k : ℕ) : (d : Purpose) → BitCode ((shape k).Input d)
  | .matrix => groupCode k
  | .shared => BitCode.unit
  | .inner => (groupCode k).prod (digitCode.prod ((bitsCode (keySize k)).prod (bitsCode (n k * 2))))
  | .outer => (groupCode k).prod (digitCode.prod (bitsCode (n k * 2)))
  | .pad => (groupCode k).prod (digitCode.prod (bitsCode (label k)))
  | .check => bitsCode (digestSize k)
  | .tweak => bitsCode (digestSize k)
  | .tag => (bitsCode (2 * k)).prod ((bitsCode (digestSize k)).prod
      ((checkIxCode k).prod (bitCode.prod (bitsCode (label k)))))
  | .output => (bitsCode (n k)).prod ((groupCode k).prod (bitCode.prod (bitsCode (label k))))
  | .first => firstCode k
  | .bind => bodyCode k
  | .challenge => digestsCode (digestSize k)

/-! ### Widths -/

theorem bitsW {f : ℕ → ℕ} (hf : GrowthTime.U encUnary f) : HasWidth (fun k => bitsCode (f k)) :=
  bits_width_ppt hf

theorem groupWidth : HasWidth groupCode := outIndex_ppt
theorem checkIxWidth : HasWidth checkIxCode := checkIndex_ppt
theorem digitWidth : HasWidth (fun _ => digitCode) := const _
theorem bitWidth : HasWidth (fun _ => bitCode) := const _

theorem digitFunWidth {X : ℕ → Type} {c : ∀ k, BitCode (X k)} (h : HasWidth c) :
    HasWidth (fun k => digitFun (c k)) := width_pi h (const 4)

theorem ctWidth : HasWidth ctCode :=
  width_prod (bitsW uSize_ppt) (width_prod (bitsW vSize_ppt) (bitsW vSize_ppt))

theorem ctGridWidth : HasWidth ctGrid := width_pi (width_pi ctWidth (const 2)) n_ppt

theorem extraGridWidth : HasWidth extraGrid :=
  width_pi (digitFunWidth (width_pi (bitsW label_ppt) (const 2))) n_ppt

theorem firstWidth : HasWidth firstCode :=
  width_pi (width_prod (bitsW keySize_ppt)
    (width_prod (width_pi digitWidth n_ppt) (width_pi digitWidth n_ppt))) n_ppt

theorem bodyWidth : HasWidth bodyCode :=
  width_prod (bitsW saltSize_ppt) (width_prod (bitsW (const 0))
    (width_prod (bitsW (const 0)) (width_prod ctGridWidth extraGridWidth)))

theorem digestsWidth' : HasWidth (fun k => digestsCode (digestSize k)) :=
  width_prod digestSize_ppt digestSize_ppt

/-- Every input code has a uniform unary width program. -/
theorem inputWidth (d : Purpose) : HasWidth (fun k => inputCode k d) := by
  cases d
  · exact groupWidth
  · exact const 0
  · exact width_prod groupWidth (width_prod digitWidth (width_prod (bitsW keySize_ppt) (bitsW padSize_ppt)))
  · exact width_prod groupWidth (width_prod digitWidth (bitsW padSize_ppt))
  · exact width_prod groupWidth (width_prod digitWidth (bitsW label_ppt))
  · exact bitsW digestSize_ppt
  · exact bitsW digestSize_ppt
  · exact width_prod (bitsW saltSize_ppt) (width_prod (bitsW digestSize_ppt)
      (width_prod checkIxWidth (width_prod bitWidth (bitsW label_ppt))))
  · exact width_prod (bitsW n_ppt) (width_prod groupWidth (width_prod bitWidth (bitsW label_ppt)))
  · exact firstWidth
  · exact bodyWidth
  · exact digestsWidth'

/-! ### Validity -/

theorem bitsV {f : ℕ → ℕ} (hf : GrowthTime.U encUnary f) : HasValidation (fun k => bitsCode (f k)) :=
  valid_full (bitsW hf) fun _ => bits_full _

theorem groupValid : HasValidation groupCode := finValidity _ n_ppt outIndex_ppt
theorem checkIxValid : HasValidation checkIxCode := finValidity _ count_ppt checkIndex_ppt
theorem digitValid : HasValidation (fun _ => digitCode) := valid_const _
theorem bitValid : HasValidation (fun _ => bitCode) := valid_const _

theorem digitFunValid {X : ℕ → Type} {c : ∀ k, BitCode (X k)} (v : HasValidation c)
    (w : HasWidth c) : HasValidation (fun k => digitFun (c k)) :=
  valid_transfer _ _ (valid_pi v w (const 4))

theorem ctValid : HasValidation ctCode :=
  valid_prod (bitsV uSize_ppt) (valid_prod (bitsV vSize_ppt) (bitsV vSize_ppt) (bitsW vSize_ppt))
    (bitsW uSize_ppt)

theorem ctGridValid : HasValidation ctGrid :=
  valid_pi (valid_pi ctValid ctWidth (const 2)) (width_pi ctWidth (const 2)) n_ppt

theorem extraGridValid : HasValidation extraGrid :=
  valid_pi (digitFunValid (valid_pi (bitsV label_ppt) (bitsW label_ppt) (const 2))
      (width_pi (bitsW label_ppt) (const 2)))
    (digitFunWidth (width_pi (bitsW label_ppt) (const 2))) n_ppt

theorem firstValid : HasValidation firstCode := by
  have wd : HasWidth (fun k => digitCode.pi (n k)) := width_pi digitWidth n_ppt
  have vd : HasValidation (fun k => digitCode.pi (n k)) := valid_pi digitValid digitWidth n_ppt
  exact valid_pi (valid_prod (bitsV keySize_ppt) (valid_prod vd vd wd) (bitsW keySize_ppt))
    (width_prod (bitsW keySize_ppt) (width_prod wd wd)) n_ppt

theorem bodyValid : HasValidation bodyCode :=
  valid_prod (bitsV saltSize_ppt)
    (valid_prod (bitsV (const 0))
      (valid_prod (bitsV (const 0)) (valid_prod ctGridValid extraGridValid ctGridWidth)
        (bitsW (const 0)))
      (bitsW (const 0)))
    (bitsW saltSize_ppt)

theorem digestsValid' : HasValidation (fun k => digestsCode (digestSize k)) := by
  have v : HasValidation (fun k => (BitCode.bits (digestSize k)).transfer (bitVecEquiv (digestSize k))) :=
    valid_transfer _ _ (SimQPT.valid_bits digestSize_ppt)
  exact valid_prod v v digestSize_ppt

/-- Every input code has a uniform validator. -/
theorem inputValidity (d : Purpose) : HasValidation (fun k => inputCode k d) := by
  cases d
  · exact groupValid
  · exact valid_const _
  · exact valid_prod groupValid (valid_prod digitValid
      (valid_prod (bitsV keySize_ppt) (bitsV padSize_ppt) (bitsW keySize_ppt))
      digitWidth) groupWidth
  · exact valid_prod groupValid (valid_prod digitValid (bitsV padSize_ppt) digitWidth) groupWidth
  · exact valid_prod groupValid (valid_prod digitValid (bitsV label_ppt) digitWidth) groupWidth
  · exact bitsV digestSize_ppt
  · exact bitsV digestSize_ppt
  · exact valid_prod (bitsV saltSize_ppt) (valid_prod (bitsV digestSize_ppt)
      (valid_prod checkIxValid (valid_prod bitValid (bitsV label_ppt) bitWidth) checkIxWidth)
      (bitsW digestSize_ppt)) (bitsW saltSize_ppt)
  · exact valid_prod (bitsV n_ppt) (valid_prod groupValid (valid_prod bitValid (bitsV label_ppt)
      bitWidth) groupWidth) (bitsW n_ppt)
  · exact firstValid
  · exact bodyValid
  · exact digestsValid'

end QromOT.BatchOT.Grouped.Lattice.FourWay
