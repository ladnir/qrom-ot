import QromOT.Grouped.Certified.Family
import QromOT.Efficiency.Network.Ideal
import QromOT.Efficiency.Execution.PartyUniform
import QromOT.Regev.Encoding.Basic

/-! # W2b: fixed-width codes for the fields of the four-way messages

Every field of a four-way network message is a fixed-width block of bits in which
every bit pattern is a valid code (`Full`). Validation therefore reduces to a length
test (`RegevField.valid_full`), and only the tagged message and schedule codes in
`WireMessage` need the tagged validator.

The output-map seed and the party fields reuse the binary codecs through
`fields k : CertifiedNetworkCodecs.Fields (batch k)`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.Wire
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open FS.Growing
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedPartyUniform
open RegevField (bits_full bit_full pi_full valid_full)

/-! ## Sizes (local copies; `Certified/Sizes.lean` is owned by W1) -/

theorem rawRows_ppt : ComputableInPolyTime rawRows encUnary encUnary :=
  unary_add' n_ppt n_ppt

theorem count_ppt : ComputableInPolyTime count encUnary encUnary :=
  unary_mul' (const 6) (unary_add' (unary_add' id' (const 5)) (unary_mul' (const 2) rawRows_ppt))

/-! ## Full codes -/

/-- Every word of the right width is a code. -/
abbrev Full {X : Type} (c : BitCode X) : Prop := Function.Surjective c.enc

theorem full_prod {X Y : Type} {A : BitCode X} {B : BitCode Y} (ha : Full A) (hb : Full B) :
    Full (A.prod B) := by
  intro w
  obtain ⟨x, hx⟩ := ha (BitCode.leftBits w)
  obtain ⟨y, hy⟩ := hb (BitCode.rightBits w)
  refine ⟨(x, y), ?_⟩
  rw [BitCode.prod_enc, hx, hy, BitCode.append_leftBits_rightBits]

theorem full_transfer {X Y : Type} {A : BitCode X} (e : Y ≃ X) (ha : Full A) :
    Full (A.transfer e) := by
  intro w
  obtain ⟨x, hx⟩ := ha w
  exact ⟨e.symm x, by rw [BitCode.transfer_enc, Equiv.apply_symm_apply, hx]⟩

theorem full_pi {X : Type} {A : BitCode X} (ha : Full A) (m : ℕ) : Full (A.pi m) :=
  pi_full A ha m

theorem full_bits (m : ℕ) : Full (bitsCode m) := bits_full m

theorem full_grid (r m : ℕ) : Full (gridCode r m) := pi_full _ (bits_full m) r

theorem full_zmod2 : Full zmod2Code := bit_full

theorem full_ct (k : ℕ) : Full (ctCode k) :=
  full_prod (full_bits _) (full_prod (full_bits _) (full_bits _))

/-! ## Widths of the scalar fields -/

theorem width_bits {f : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary) :
    HasWidth (fun k => bitsCode (f k)) := bits_width_ppt hf

theorem width_grid {r m : ℕ → ℕ} (hr : ComputableInPolyTime r encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary) :
    HasWidth (fun k => gridCode (r k) (m k)) := width_pi (width_bits hm) hr

theorem width_ct : HasWidth (fun k => ctCode k) :=
  width_prod (width_bits uSize_ppt) (width_prod (width_bits vSize_ppt) (width_bits vSize_ppt))

theorem width_zmod2 : HasWidth (fun _ => zmod2Code) := const 1

/-- Validation from fullness and a uniform width. -/
theorem valid_of_full {X : ℕ → Type} {c : ∀ k, BitCode (X k)} (w : HasWidth c)
    (h : ∀ k, Full (c k)) : HasValidation c := valid_full w h

/-! ## Binary field codecs at the four-way parameters -/

/-- Message, output-seed and check codecs for the binary party and flight codecs. -/
def fields (k : ℕ) : Fields (batch k) where
  message := bitsCode (n k)
  outSeed := gridCode (n k) (n k)
  checks := finCongr (Fintype.card_fin _).symm

theorem n_count : ComputableInPolyTime (fun k => (batch k).n) encUnary encUnary := n_ppt

theorem width_plain : HasWidth (fun k => (fields k).message) := width_bits n_ppt
theorem width_outSeed : HasWidth (fun k => (fields k).outSeed) := width_grid n_ppt n_ppt
theorem full_plain (k : ℕ) : Full (fields k).message := full_bits _
theorem full_outSeed (k : ℕ) : Full (fields k).outSeed := full_grid _ _
theorem valid_plain : HasValidation (fun k => (fields k).message) :=
  valid_of_full width_plain full_plain
theorem valid_outSeed : HasValidation (fun k => (fields k).outSeed) :=
  valid_of_full width_outSeed full_outSeed

/-- Flight 5 (correction) and flight 6 (payload) are the binary codecs. -/
theorem width_flight5 : HasWidth (fun k => flight5 (batch k) (fields k)) :=
  width_prod width_outSeed (width_pi (const 1) n_ppt)
theorem width_flight6 : HasWidth (fun k => flight6 (batch k) (fields k)) :=
  width_prod (width_bits n_ppt) (width_pi (width_pi width_plain (const 2)) n_ppt)
theorem full_flight5 (k : ℕ) : Full (flight5 (batch k) (fields k)) :=
  full_prod (full_outSeed k) (full_pi full_zmod2 _)
theorem full_flight6 (k : ℕ) : Full (flight6 (batch k) (fields k)) :=
  full_prod (full_bits _) (full_pi (full_pi (full_plain k) _) _)
theorem valid_flight5 : HasValidation (fun k => flight5 (batch k) (fields k)) :=
  valid_of_full width_flight5 full_flight5
theorem valid_flight6 : HasValidation (fun k => flight6 (batch k) (fields k)) :=
  valid_of_full width_flight6 full_flight6

/-! ## First message and response -/

/-- The four branches `Fin 2 → ZMod 2` in base-two order. -/
def branchEquiv : (Fin 2 → ZMod 2) ≃ Fin (2 ^ 2) := finFunctionFinEquiv

/-- Tuples indexed by the four branches. -/
def branches {X : Type} (c : BitCode X) : BitCode ((Fin 2 → ZMod 2) → X) :=
  (c.pi (2 ^ 2)).transfer (Equiv.arrowCongr branchEquiv (Equiv.refl X))

theorem branches_width {X : Type} (c : BitCode X) : (branches c).width = 2 ^ 2 * c.width := rfl

theorem full_branches {X : Type} {c : BitCode X} (h : Full c) : Full (branches c) :=
  full_transfer _ (full_pi h _)

theorem width_branches {X : ℕ → Type} {c : ∀ k, BitCode (X k)} (h : HasWidth c) :
    HasWidth (fun k => branches (c k)) := width_pi h (const (2 ^ 2))

/-- A packet: the key and the two pad vectors of one group. -/
def packet (k : ℕ) : BitCode (Layout.Packet (batch k).Key (shape k).D) :=
  (batch k).keyCode.prod ((gridCode (n k) 2).prod (gridCode (n k) 2))

/-- The first message: one packet per group. -/
def first (k : ℕ) : BitCode (shape k).First := (packet k).pi (n k)

/-- The response body: salt, two offsets, two ciphertext heads per group and one masked
label vector per group and branch. -/
def body (k : ℕ) : BitCode (shape k).Body :=
  (batch k).saltCode.prod ((batch k).offsetCode.prod ((batch k).offsetCode.prod
    ((((batch k).rowCtCode.pi 2).pi (n k)).prod
      ((branches ((batch k).labCode.pi 2)).pi (n k)))))

/-- The response: the body and two tag bits per check. -/
def response (k : ℕ) : BitCode (shape k).Response :=
  (body k).prod ((zmod2Code.pi 2).pi (count k))

theorem width_packet : HasWidth packet :=
  width_prod (width_bits keySize_ppt) (width_prod (width_grid n_ppt (const 2)) (width_grid n_ppt (const 2)))

theorem width_first : HasWidth first := width_pi width_packet n_ppt

theorem width_body : HasWidth body :=
  width_prod (width_bits (unary_mul' (const 2) id'))
    (width_prod (width_bits (const 0)) (width_prod (width_bits (const 0))
      (width_prod (width_pi (width_pi width_ct (const 2)) n_ppt)
        (width_pi (width_branches (width_pi (width_bits label_ppt) (const 2))) n_ppt))))

theorem width_response : HasWidth response :=
  width_prod width_body (width_pi (width_pi width_zmod2 (const 2)) count_ppt)

theorem full_packet (k : ℕ) : Full (packet k) :=
  full_prod (full_bits _) (full_prod (full_grid _ _) (full_grid _ _))

theorem full_first (k : ℕ) : Full (first k) := full_pi (full_packet k) _

theorem full_body (k : ℕ) : Full (body k) :=
  full_prod (full_bits _) (full_prod (full_bits _) (full_prod (full_bits _)
    (full_prod (full_pi (full_pi (full_ct k) _) _)
      (full_pi (full_branches (full_pi (full_bits _) _)) _))))

theorem full_response (k : ℕ) : Full (response k) :=
  full_prod (full_body k) (full_pi (full_pi full_zmod2 _) _)

theorem valid_first : HasValidation first := valid_of_full width_first full_first
theorem valid_body : HasValidation body := valid_of_full width_body full_body
theorem valid_response : HasValidation response := valid_of_full width_response full_response

end QromOT.BatchOT.Grouped.Lattice.FourWay.Wire
