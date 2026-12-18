import QromOT.Grouped.Certified.HonestSlot.BootProofAux.Good
import QromOT.Grouped.Certified.HonestSlot.BootProofAux.Valid
import QromOT.Grouped.Certified.HonestSlot.BootProofAux.Default
import QromOT.Grouped.Certified.HonestSlot.Final

/-! # X5b: the boot word of the honest-slot machine

* **`honestBootWords : HonestBootWords Sid`**: the boot state word `stateEnc Sid k (bootState Sid
  k w)` is uniform polynomial time in `(k, w)`. It is `bootW` (`bootW_eq`): if the tape part of
  `w` is a tape word at the format `formatOf w` (`validB`: its width and the first bit of the label
  difference, `inRange_tape`), the word `goodW` of the state booted from it (`goodW_eq`: the
  normalized banks of the seed slices with the side word's modulus words, the patch word, the live
  word); otherwise the word `defaultW` of the default state (`defaultW_eq`).
* **`honest_machine_final`**: the statement of the `FourWay.honest_machine` obligation
  (`HonestSlot/Main.lean`), with its binders and no hypothesis: X5f's `honest_machine_closed` at
  `honestBootWords`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestBoot
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits delimit)
open FS.Seeded FS.Growing Gate HonestSlotMachine SenderMachine TapeCode HonestCert

variable (Sid : Type) [Global.Session Sid]

/-- **A tape word at format `Q`**: the width of `tapeCode Sid k Q` and the first bit of the label
difference set. -/
def validB (k Q : ℕ) (tw : List Bool) : Bool :=
  decide (tw.length = (tapeCode Sid k Q).width) && tw.getD (sendOff Sid k Q + baseW k) false

theorem validB_iff (k Q : ℕ) (tw : List Bool) :
    validB Sid k Q tw = true ↔ InRange (tapeCode Sid k Q) tw := by
  rw [inRange_tape, validB, Bool.and_eq_true, decide_eq_true_eq]

/-- **The boot state word.** -/
def bootW (x : ℕ × List Bool) : List Bool :=
  if validB Sid x.1 (formatOf x.2) (tapePart x.2) then
    goodW Sid x.1 (formatOf x.2) (localModsOf x.2) (foreignModsOf x.2) (tapePart x.2) (cwOf x)
  else defaultW Sid x.1

theorem bootW_eq (k : ℕ) (w : List Bool) :
    bootW Sid (k, w) = stateEnc Sid k (HonestSlotMachine.bootState Sid k w) := by
  unfold HonestSlotMachine.bootState HonestSlotMachine.bootAt
  rw [bootChallenge_eq]
  cases h : readSome (tapeCode Sid k (formatOf w)) (tapePart w) with
  | none =>
    have hv : validB Sid k (formatOf w) (tapePart w) = false := by
      cases hv : validB Sid k (formatOf w) (tapePart w)
      · rfl
      · have h' := (readSome_isSome _ _).mpr ((validB_iff Sid _ _ _).mp hv)
        rw [h] at h'
        exact absurd h' (by simp)
    change (if validB Sid k (formatOf w) (tapePart w) = true then _ else _) = _
    rw [hv]
    exact (defaultW_eq k).symm
  | some t =>
    have ht := (readSome_eq_some _ _ _).mp h
    have hv : validB Sid k (formatOf w) (tapePart w) = true := (validB_iff Sid _ _ _).mpr ⟨t, ht⟩
    change (if validB Sid k (formatOf w) (tapePart w) = true then _ else _) = _
    rw [if_pos hv, ← ht]
    exact goodW_eq k _ _ _ t _

theorem bootW_ppt : ComputableInPolyTime (bootW Sid) (encProd encUnary encBits) encBits := by
  have hk := fst encUnary encBits
  have hw := snd encUnary encBits
  have hQ := formatOf_ppt hw
  have htw := tapePart_ppt hw
  have hv : ComputableInPolyTime (fun x : ℕ × List Bool =>
      validB Sid x.1 (formatOf x.2) (tapePart x.2)) (encProd encUnary encBits) encBool :=
    bool_and' (decide_eq' (bitsLen_ppt htw) (tapeWidth_ppt (Sid := Sid) hk hQ))
      (bitsGetDWithInput htw (unary_add' (sendOff_ppt (Sid := Sid) hk hQ) (baseW_ppt.comp hk))
        false)
  exact ComputableInPolyTime.ite hv
    (goodW_ppt Sid hk hQ (localModsOf_ppt hw) (foreignModsOf_ppt hw) htw cwOf_ppt)
    ((defaultW_ppt Sid).comp hk)

/-- **X5b: the boot state word is uniform polynomial time.** -/
theorem honestBootWords : HonestBootWords Sid :=
  (bootW_ppt Sid).of_enc_eq fun x => congrArg encBits (bootW_eq Sid x.1 x.2).symm

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestBoot

namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- **X5: the honest-slot machine**, the statement of the `honest_machine` obligation
(`HonestSlot/Main.lean`) with its binders and no hypothesis. -/
theorem honest_machine_final {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (A : Computational.Global.Adversary (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) realNetwork)
    (hA : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Eligible A)
    (Z : Computational.Global.Tester (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) ∅)
    (hZ : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Tests
      A ∅ Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length)
    (fake : Bool) (c : ∀ k, Context k) :
    HonestMachine encoding sid setupPort (LA := LA) external partyPort rawReal routedReal
      A Z z fake c :=
  honest_machine_closed sid external (HonestBoot.honestBootWords Sid) hcap control A hA Z hZ z hz
    fake c

end QromOT.BatchOT.Grouped.Lattice.FourWay
