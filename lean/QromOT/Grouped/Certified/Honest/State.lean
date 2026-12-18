import QromOT.Grouped.Certified.Sizes
import QromOT.Grouped.Certified.Honest.StateAux.MemorySlots

/-! # X2s: the state code of the honest machines (Appendix C `MemoryCode`)

`MemoryCode` is the Appendix C interface: a code for `(shape k).Memory` with a polynomial-time
width, uniform validation, and a default memory whose word is computable from `k`.

`memoryCodeX2` instantiates it with `State.memoryCode` (the nine memory fields side by side,
`State.memory_word`), validated field by field, with the default `State.memoryDefault`.
Every memory word has the fixed width `(memoryCode k).width` (`memory_fixed`), polynomially
bounded in `k` (`memory_width_poly`).

The field reads and updates are the slots of `StateAux/MemorySlots.lean` (`State.memR`,
`State.memPhase`, ..., `State.memRKey`, ...).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape

/-- X2: the state code and its uniform facts (owned by X2-S). -/
structure MemoryCode where
  code : ∀ k, BitCode (shape k).Memory
  width : QromOT.BatchOT.Global.CertifiedPartyUniform.HasWidth code
  valid : QromOT.BatchOT.Global.CertifiedPartyUniform.HasValidation code
  dflt : ∀ k, (shape k).Memory
  dflt_ppt : ComputableInPolyTime
    (fun k => QromOT.BatchOT.Global.CertifiedNetworkPorts.word (code k) (dflt k)) encUnary encBits

/-- **The X2s instance**: the memory code of `StateAux/Memory.lean`. -/
def memoryCodeX2 : MemoryCode where
  code := FourWay.State.memoryCode
  width := FourWay.State.width_memoryCode
  valid := FourWay.State.valid_memoryCode
  dflt := FourWay.State.memoryDefault.val
  dflt_ppt := FourWay.State.memoryDefault.ppt

@[simp] theorem memoryCodeX2_code : memoryCodeX2.code = FourWay.State.memoryCode := rfl

/-- **Fixed width**: every memory word has the width of the code (growth `0`). -/
theorem memory_fixed (k : ℕ) (m : (shape k).Memory) :
    (QromOT.BatchOT.Global.CertifiedNetworkPorts.word (memoryCodeX2.code k) m).length =
      (memoryCodeX2.code k).width :=
  FourWay.State.memory_length k m

/-- **Width bound**: the memory width is polynomial in `k`. -/
theorem memory_width_poly : PolynomiallyBounded (fun k => (memoryCodeX2.code k).width) :=
  FourWay.ppt_bound memoryCodeX2.width

/-- Every memory word is bounded by the polynomial width. -/
theorem memory_word_poly : ∃ size : ℕ → ℕ, PolynomiallyBounded size ∧
    ∀ k (m : (shape k).Memory),
      (QromOT.BatchOT.Global.CertifiedNetworkPorts.word (memoryCodeX2.code k) m).length ≤
        size k :=
  ⟨_, memory_width_poly, fun k m => (memory_fixed k m).le⟩

end QromOT.BatchOT.Grouped.Lattice.Certified
