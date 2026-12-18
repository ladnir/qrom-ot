import QromOT.Grouped.Certified.Codes.WireFields

/-! # W2b: the framed programming port of the four-way ideal network

A batch of writes is the framed list of its entry words (`encList entry`), as in the
binary ideal network (`CertifiedNetworkIdeal.writesPort`). The entry code is a
parameter: the four-way ideal network should use the same entry code as the setup
port's `program` requests (owned by W3), so that the controller forwards writes
without re-encoding them. Decoding drops malformed frames and keeps order and
repetitions.

Uniformity across the security parameter needs only a uniform entry validator
(`writesNorm_uniform`), the hypothesis shape of
`CertifiedSetupWords.uniform_requestNorm_of_entryValidation`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.Wire
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOT.Global
open CertifiedNetworkPorts
open CertifiedSetupWords (inCode inCode_eq_isSome partialInv_some inCode_poly)

variable {α : Type} (entry : α ↪ List Bool)

/-- Decode a framed batch, dropping malformed frames. -/
def writesDecode (w : List Bool) : List α :=
  (frames w).filterMap (Function.partialInv entry)

@[simp] theorem writesDecode_enc (xs : List α) : writesDecode entry (encList entry xs) = xs := by
  rw [writesDecode, frames_encList]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Function.partialInv_left entry.injective, ih]

/-- Canonical re-encoding of a batch: keep the well-formed frames. -/
def writesNorm (w : List Bool) : List Bool :=
  encList encBits ((frames w).filter (inCode entry))

theorem writesNorm_eq (w : List Bool) :
    writesNorm entry w = encList entry (writesDecode entry w) := by
  unfold writesNorm writesDecode
  rw [encList_eq_encList_bits_map entry]
  apply congrArg (fun l : List (List Bool) => encList encBits l)
  induction frames w with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filter_cons, List.filterMap_cons, inCode_eq_isSome]
    cases h : Function.partialInv entry a with
    | none => simpa [h] using ih
    | some x =>
      simp only [Option.isSome_some, ite_true, List.map_cons]
      rw [ih, partialInv_some entry a x h]

theorem writesNorm_ppt [Finite α] :
    ComputableInPolyTime (writesNorm entry) encBits encBits :=
  ((ComputableInPolyTime.filter (inCode_poly entry)).comp computableInPolyTime_frames).of_enc_eq
    fun _ => rfl

/-- Polynomial-time decoder of framed batches at one parameter. -/
def writesDecoder [Finite α] : Decoder (encList entry) where
  decode := writesDecode entry
  decode_enc := writesDecode_enc entry
  computable := by
    have h := ((ComputableInPolyTime.filter (inCode_poly entry)).comp
      computableInPolyTime_frames).of_enc_eq
      (encD := encList entry) (g := writesDecode entry) (fun w => (writesNorm_eq entry w).symm)
    exact h.exists_degree

/-- The programming port: framed writes, one acceptance bit. -/
def writesPort [Finite α] : WordPort (List α) Bool where
  query := encList entry
  queryDecoder := writesDecoder entry
  reply := word BitCode.bool
  replyDecoder := decoder BitCode.bool false

/-- One program normalizes batches at every parameter, given a uniform entry validator. -/
theorem writesNorm_uniform {A : ℕ → Type} (e : ∀ k, A k ↪ List Bool)
    (valid : ComputableInPolyTime (fun x : ℕ × List Bool => inCode (e x.1) x.2)
      (encProd encUnary encBits) encBool) :
    ComputableInPolyTime (fun x : ℕ × List Bool => writesNorm (e x.1) x.2)
      (encProd encUnary encBits) encBits :=
  (ComputableInPolyTime.filterWith valid (ComputableInPolyTime.fst _ _)
    (computableInPolyTime_frames.comp (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ => rfl

end QromOT.BatchOT.Grouped.Lattice.FourWay.Wire
