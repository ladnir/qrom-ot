import QromOT.Grouped.Certified.Honest.StateAux.Slot
import QromOT.Grouped.Certified.Codes.WireMessage
import QromOT.Grouped.Certified.Sizes
import QromOT.Regev.Sampling.DefaultWord

/-! # X2s: codes of the honest parties' tapes (`Receiver`, `Sender`)

Every field is a fixed-width block in which every bit pattern is a code (`Full`), so both
codes validate by a length test. Field order is the structure order:

* receiver: `choice` (`n k` digits of two bits), `key` (`n k` key coins), `z`, `l` (`n k` pads
  each), `matrix` (the output seed);
* sender: `base` (`rawRows k` labels), `difference` (the `tail k` free bits of the odd label, as
  in the binary `RegevField.oddEquiv`), `salt`, `offsets` (two empty offsets), `coins` (`n k`
  groups of two encryption tapes), `randomness` (`n k` groups of four labels), `finalSalt`.

Default words are the all-zero words (`receiverDefault`, `senderDefault`). The slots of every
field are `rcv*` and `snd*` (`StateAux/Slot.lean`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.State
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Grouped.Layout (Digit)
open FS.Growing
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform CertifiedFixedCodec
open RegevSampleDefaults (bits)
open Wire (Full full_prod full_transfer full_pi full_bits full_grid valid_of_full fields branches
  full_branches width_branches width_bits width_grid)

/-! ## Common pieces -/

/-- Two raw bits: one branch `Digit = Fin 2 → ZMod 2`. -/
abbrev digit : BitCode Digit := bitsCode 2

/-- The odd label (`π δ = 1`, the first bit is one) by its `tail k` free bits. -/
def oddEquiv (k : ℕ) : {δ : (batch k).L // (batch k).π δ = 1} ≃ Bits (tail k) where
  toFun x := Fin.tail x.val
  invFun x := ⟨Fin.cons 1 x, rfl⟩
  left_inv := by
    intro x
    apply Subtype.ext
    change Fin.cons 1 (Fin.tail x.val) = x.val
    let y : Bits (tail k + 1) := x.val
    have hx : y 0 = 1 := x.property
    change Fin.cons 1 (Fin.tail y) = y
    calc
      _ = Fin.cons (y 0) (Fin.tail y) := congrArg (fun b => Fin.cons b (Fin.tail y)) hx.symm
      _ = y := Fin.cons_self_tail y
  right_inv x := Fin.tail_cons _ _

/-- The odd label code. -/
def odd (k : ℕ) : BitCode {δ : (batch k).L // (batch k).π δ = 1} :=
  (bitsCode (tail k)).transfer (oddEquiv k)

theorem full_both {X : Type} {c : BitCode X} (h : Full c) : Full (SimQPT.both c) :=
  full_transfer _ (full_pi h _)

theorem full_odd (k : ℕ) : Full (odd k) := full_transfer _ (full_bits _)

theorem width_odd : HasWidth odd := width_bits tail_ppt

/-- A uniform full code. -/
theorem uniform_full {X : ℕ → Type} {c : ∀ k, BitCode (X k)} (w : HasWidth c)
    (h : ∀ k, Full (c k)) : UniformCode c := ⟨w, valid_of_full w h⟩

/-! ## Receiver -/

/-- The receiver tape as a tuple. -/
abbrev ReceiverTuple (k : ℕ) :=
  (Fin (n k) → Digit) × (Fin (n k) → Bits (kcSize k)) × (Fin (n k) → Bits (n k * 2)) ×
    (Fin (n k) → Bits (n k * 2)) × (batch k).OutSeed

def receiverEquiv (k : ℕ) : (shape k).Receiver ≃ ReceiverTuple k where
  toFun r := (r.choice, r.key, r.z, r.l, r.matrix)
  invFun r := ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def rcvChoice (k : ℕ) : BitCode (Fin (n k) → Digit) := digit.pi (n k)
def rcvKey (k : ℕ) : BitCode (Fin (n k) → Bits (kcSize k)) := (bitsCode (kcSize k)).pi (n k)
def rcvPad (k : ℕ) : BitCode (Fin (n k) → Bits (n k * 2)) := (bitsCode (n k * 2)).pi (n k)
def rcvMatrix (k : ℕ) : BitCode (batch k).OutSeed := (fields k).outSeed

/-- The tuple code: `choice`, `(key, (z, (l, matrix)))`. -/
def receiverTuple (k : ℕ) : BitCode (ReceiverTuple k) :=
  (rcvChoice k).prod ((rcvKey k).prod ((rcvPad k).prod ((rcvPad k).prod (rcvMatrix k))))

/-- **The receiver tape code.** -/
def receiver (k : ℕ) : BitCode (shape k).Receiver := (receiverTuple k).transfer (receiverEquiv k)

theorem uniform_rcvChoice : UniformCode rcvChoice :=
  uniform_full (width_pi (const 2) n_ppt) fun _ => full_pi (full_bits 2) _
theorem uniform_rcvKey : UniformCode rcvKey :=
  uniform_full (width_pi (width_bits kcSize_ppt) n_ppt) fun _ => full_pi (full_bits _) _
theorem uniform_rcvPad : UniformCode rcvPad :=
  uniform_full (width_pi (width_bits padSize_ppt) n_ppt) fun _ => full_pi (full_bits _) _
theorem uniform_rcvMatrix : UniformCode rcvMatrix :=
  uniform_full Wire.width_outSeed Wire.full_outSeed

theorem uniform_receiverTuple : UniformCode receiverTuple :=
  uniform_rcvChoice.prod (uniform_rcvKey.prod (uniform_rcvPad.prod
    (uniform_rcvPad.prod uniform_rcvMatrix)))

theorem uniform_receiver : UniformCode receiver := uniform_receiverTuple.transfer receiverEquiv

theorem width_receiver : HasWidth receiver := uniform_receiver.width
theorem valid_receiver : HasValidation receiver := uniform_receiver.valid

theorem full_receiver (k : ℕ) : Full (receiver k) :=
  full_transfer _ (full_prod (full_pi (full_bits 2) _) (full_prod (full_pi (full_bits _) _)
    (full_prod (full_pi (full_bits _) _) (full_prod (full_pi (full_bits _) _)
      (Wire.full_outSeed k)))))

/-- The all-zero receiver tape word. -/
def receiverDefault : DefaultWord receiver :=
  (((bits (const 2)).vector n_ppt).prod (((bits kcSize_ppt).vector n_ppt).prod
    (((bits padSize_ppt).vector n_ppt).prod (((bits padSize_ppt).vector n_ppt).prod
      ((bits n_ppt).vector n_ppt))))).transfer receiverEquiv

/-! ## Sender -/

/-- The sender tape as a tuple. -/
abbrev SenderTuple (k : ℕ) :=
  (Fin (rawRows k) → Bits (label k)) × {δ : (batch k).L // (batch k).π δ = 1} × Bits (2 * k) ×
    (ZMod 2 → Bits 0) × (Fin (n k) → ZMod 2 → Bits (ecSize k)) ×
    (Fin (n k) → Digit → Bits (label k)) × Bits (n k)

def senderEquiv (k : ℕ) : (shape k).Sender ≃ SenderTuple k where
  toFun s := (s.base, s.difference, s.salt, s.offsets, s.coins, s.randomness, s.finalSalt)
  invFun s := ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def sndBase (k : ℕ) : BitCode (Fin (rawRows k) → Bits (label k)) :=
  (bitsCode (label k)).pi (rawRows k)
def sndSalt (k : ℕ) : BitCode (Bits (2 * k)) := bitsCode (2 * k)
def sndOffsets (_ : ℕ) : BitCode (ZMod 2 → Bits 0) := SimQPT.both (bitsCode 0)
def sndCoins (k : ℕ) : BitCode (Fin (n k) → ZMod 2 → Bits (ecSize k)) :=
  (SimQPT.both (bitsCode (ecSize k))).pi (n k)
def sndRandomness (k : ℕ) : BitCode (Fin (n k) → Digit → Bits (label k)) :=
  (branches (bitsCode (label k))).pi (n k)
def sndFinalSalt (k : ℕ) : BitCode (Bits (n k)) := bitsCode (n k)

/-- The tuple code: `base`, `(difference, (salt, (offsets, (coins, (randomness, finalSalt)))))`. -/
def senderTuple (k : ℕ) : BitCode (SenderTuple k) :=
  (sndBase k).prod ((odd k).prod ((sndSalt k).prod ((sndOffsets k).prod ((sndCoins k).prod
    ((sndRandomness k).prod (sndFinalSalt k))))))

/-- **The sender tape code.** -/
def sender (k : ℕ) : BitCode (shape k).Sender := (senderTuple k).transfer (senderEquiv k)

theorem uniform_sndBase : UniformCode sndBase :=
  uniform_full (width_pi (width_bits label_ppt) rawRows_ppt) fun _ => full_pi (full_bits _) _
theorem uniform_odd : UniformCode odd := uniform_full width_odd full_odd
theorem uniform_sndSalt : UniformCode sndSalt :=
  uniform_full (width_bits saltSize_ppt) fun _ => full_bits _
theorem uniform_sndOffsets : UniformCode sndOffsets :=
  uniform_full (width_pi (width_bits (const 0)) (const 2)) fun _ => full_both (full_bits _)
theorem uniform_sndCoins : UniformCode sndCoins :=
  uniform_full (width_pi (width_pi (width_bits ecSize_ppt) (const 2)) n_ppt)
    fun _ => full_pi (full_both (full_bits _)) _
theorem uniform_sndRandomness : UniformCode sndRandomness :=
  uniform_full (width_pi (width_branches (width_bits label_ppt)) n_ppt)
    fun _ => full_pi (full_branches (full_bits _)) _
theorem uniform_sndFinalSalt : UniformCode sndFinalSalt :=
  uniform_full (width_bits n_ppt) fun _ => full_bits _

theorem uniform_senderTuple : UniformCode senderTuple :=
  uniform_sndBase.prod (uniform_odd.prod (uniform_sndSalt.prod (uniform_sndOffsets.prod
    (uniform_sndCoins.prod (uniform_sndRandomness.prod uniform_sndFinalSalt)))))

theorem uniform_sender : UniformCode sender := uniform_senderTuple.transfer senderEquiv

theorem width_sender : HasWidth sender := uniform_sender.width
theorem valid_sender : HasValidation sender := uniform_sender.valid

theorem full_sender (k : ℕ) : Full (sender k) :=
  full_transfer _ (full_prod (full_pi (full_bits _) _) (full_prod (full_odd k)
    (full_prod (full_bits _) (full_prod (full_both (full_bits _))
      (full_prod (full_pi (full_both (full_bits _)) _)
        (full_prod (full_pi (full_branches (full_bits _)) _) (full_bits _)))))))

/-- The sender tape word whose free bits are all zero. -/
def senderDefault : DefaultWord sender :=
  (((bits label_ppt).vector rawRows_ppt).prod (((bits tail_ppt).transfer oddEquiv).prod
    ((bits saltSize_ppt).prod ((bits (const 0)).both.prod
      ((((bits ecSize_ppt).both).vector n_ppt).prod
        ((((bits label_ppt).vector (const (2 ^ 2))).transfer
          (fun _ => Equiv.arrowCongr Wire.branchEquiv (Equiv.refl _))).vector n_ppt |>.prod
          (bits n_ppt))))))).transfer senderEquiv

end QromOT.BatchOT.Grouped.Lattice.FourWay.State
