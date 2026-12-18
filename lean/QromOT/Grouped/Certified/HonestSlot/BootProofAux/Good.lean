import QromOT.Grouped.Certified.HonestSlot.BootProofAux.Patch
import QromOT.Grouped.Certified.HonestSlot.BootProofAux.Parse

/-! # X5b (good): the state word booted from a tape word

`goodW Sid k Q lm fm tw cw` computes, from the tape format `Q`, the modulus words `lm`, `fm`, a
tape word `tw` and a challenge word `cw`, the state word of `tapeStateWith lm fm t (challengeOf k cw)`
when `tw` is the tape word of `t` (`goodW_eq`), in polynomial time (`goodW_ppt`):

* the static word: the normalized banks (`normBanks`) of the reparsed bank words of the two seed
  slices (`bankW`), then the patch word (`patchW`) of the first packet, columns, receiver coins and
  masks slices;
* the empty cache word;
* the live word: the sender slice without the first bit of the label difference, the first packet
  and receiver slices, the start clock and the empty lazy cache.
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

/-- The local bank word of a tape word. -/
def locW (k Q : ℕ) (lm : List (List Bool)) (tw : List Bool) : List Bool :=
  bankW locIn locAns locFw TableWords.purposes k (degree k Q) lm (tw.take (seedW k Q))

/-- The foreign bank word of a tape word. -/
def forBankW (k Q : ℕ) (fm : List (List Bool)) (tw : List Bool) : List Bool :=
  bankW (forIn Sid) locAns (forFw Sid) TableWords.purposes k (2 * Q) fm
    (slice (forOff k Q) (foreignSeedCode Sid k (2 * Q)).width tw)

/-- The stored banks booted from a tape word. -/
def banksOf (k Q : ℕ) (lm fm : List (List Bool)) (tw : List Bool) : Bank × Bank :=
  normBanks Sid k (bankRead (locW k Q lm tw), bankRead (forBankW Sid k Q fm tw))

/-- The patch word booted from a tape word. -/
def patchOf (k Q : ℕ) (tw cw : List Bool) : List Bool :=
  patchW k (slice (firstOff Sid k Q) (Wire.first k).width tw)
    (slice (seedW k Q) (columnsCode k).width tw) (slice (recvOff Sid k Q) (receiverCode k).width tw)
    (slice (maskOff Sid k Q) (masksCode k).width tw) cw

/-- The live word booted from a tape word. -/
def liveW (k Q : ℕ) (tw : List Bool) : List Bool :=
  ((slice (sendOff Sid k Q) (senderCode k).width tw).take (baseW k) ++
    (slice (sendOff Sid k Q) (senderCode k).width tw).drop (baseW k + 1)) ++
  (slice (firstOff Sid k Q) (Wire.first k).width tw ++
    (slice (recvOff Sid k Q) (receiverCode k).width tw ++
      (word (clockCode k) (clockDefault.val k) ++ word (lazyCode k) (lazyDefault.val k))))

/-- **The state word booted from a tape word.** -/
def goodW (k Q : ℕ) (lm fm : List (List Bool)) (tw cw : List Bool) : List Bool :=
  encProd encBits (encProd encBits encBits)
    (encProd encBits (encProd encBits encBits) (bankEncoding (banksOf Sid k Q lm fm tw).1,
      (bankEncoding (banksOf Sid k Q lm fm tw).2, patchOf Sid k Q tw cw)), [], liveW Sid k Q tw)

variable {Sid}

theorem banksOf_eq (k Q : ℕ) (lm fm : List (List Bool)) (t : SenderTape Sid k Q) :
    banksOf Sid k Q lm fm (tapeWord Sid k Q t) =
      normBanks Sid k (withModuli lm (localBank k t.seed), withModuli fm (foreignBank k t.foreign)) := by
  rw [banksOf, locW, forBankW, seed_slice, foreign_slice, localBankW, foreignBankW, bankRead_enc,
    bankRead_enc]

theorem patchOf_eq (k Q : ℕ) (t : SenderTape Sid k Q) (cw : List Bool) :
    patchOf Sid k Q (tapeWord Sid k Q t) cw =
      encList (setupEntry k) (honestPatch (rowList k) (indexList k) t (challengeOf k cw)) := by
  rw [patchOf, first_slice, columns_slice, receiver_slice, masks_slice,
    patchW_exact k t.first t.columns t.coins t.receiver t.masks cw]
  rfl

theorem liveW_eq (k Q : ℕ) (t : SenderTape Sid k Q) :
    liveW Sid k Q (tapeWord Sid k Q t) =
      word (liveCode k) (t.sender, t.first, t.receiver, clockDefault.val k, lazyDefault.val k) := by
  rw [liveW, sender_slice, first_slice, receiver_slice, sender_live]
  change _ = word ((State.sender k).prod ((Wire.first k).prod ((State.receiver k).prod
    ((clockCode k).prod (lazyCode k))))) (t.sender, t.first, t.receiver, clockDefault.val k,
      lazyDefault.val k)
  simp only [State.word_pair]
  rfl

/-- **On a tape word** the booted state word is the word of `tapeStateWith`. -/
theorem goodW_eq (k Q : ℕ) (lm fm : List (List Bool)) (t : SenderTape Sid k Q) (cw : List Bool) :
    goodW Sid k Q lm fm (tapeWord Sid k Q t) cw =
      stateEnc Sid k (tapeStateWith lm fm t (challengeOf k cw)) := by
  rw [goodW, banksOf_eq, patchOf_eq, liveW_eq, stateEnc_apply]
  rfl

/-! ### Polynomial time -/

section Ppt
variable {I : Type} {e : I ↪ List Bool} {k Q : I → ℕ} {lm fm : I → List (List Bool)}
  {tw cw : I → List Bool}

theorem slice_ppt {o l : I → ℕ} (ho : ComputableInPolyTime o e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hw : ComputableInPolyTime tw e encBits) :
    ComputableInPolyTime (fun x => slice (o x) (l x) (tw x)) e encBits :=
  bitsTakeWithInput (bitsDropWithInput hw ho) hl

variable (Sid) in
theorem banksOf_ppt (hk : ComputableInPolyTime k e encUnary) (hQ : ComputableInPolyTime Q e encUnary)
    (hlm : ComputableInPolyTime lm e (encList encBits))
    (hfm : ComputableInPolyTime fm e (encList encBits)) (htw : ComputableInPolyTime tw e encBits) :
    ComputableInPolyTime (fun x => banksOf Sid (k x) (Q x) (lm x) (fm x) (tw x)) e
      (encProd bankEncoding bankEncoding) := by
  have hl := bankW_ppt locIn locAns locFw locIn_ppt locAns_ppt locFw_ppt TableWords.purposes hk
    (degree_ppt hk hQ) hlm (bitsTakeWithInput htw (seedW_ppt hk hQ))
  have hf := bankW_ppt (forIn Sid) locAns (forFw Sid) forIn_ppt locAns_ppt forFw_ppt
    TableWords.purposes hk (unary_mul' (const 2) hQ) hfm
    (slice_ppt (forOff_ppt hk hQ) (forW_ppt (Sid := Sid) hk hQ) htw)
  exact (normBanks_ppt Sid).comp (hk.prod ((bankRead_ppt.comp hl).prod (bankRead_ppt.comp hf)))

variable (Sid) in
theorem goodW_ppt (hk : ComputableInPolyTime k e encUnary) (hQ : ComputableInPolyTime Q e encUnary)
    (hlm : ComputableInPolyTime lm e (encList encBits))
    (hfm : ComputableInPolyTime fm e (encList encBits)) (htw : ComputableInPolyTime tw e encBits)
    (hcw : ComputableInPolyTime cw e encBits) :
    ComputableInPolyTime (fun x => goodW Sid (k x) (Q x) (lm x) (fm x) (tw x) (cw x)) e encBits := by
  have hb := banksOf_ppt Sid hk hQ hlm hfm htw
  have hb1 : ComputableInPolyTime (fun x => bankEncoding (banksOf Sid (k x) (Q x) (lm x) (fm x)
      (tw x)).1) e encBits := hb.fst'.of_enc_eq (encMid := bankEncoding) fun _ => rfl
  have hb2 : ComputableInPolyTime (fun x => bankEncoding (banksOf Sid (k x) (Q x) (lm x) (fm x)
      (tw x)).2) e encBits := hb.snd'.of_enc_eq (encMid := bankEncoding) fun _ => rfl
  have hfirst := slice_ppt (firstOff_ppt (Sid := Sid) hk hQ) (Wire.width_first.comp hk) htw
  have hrecv := slice_ppt (recvOff_ppt (Sid := Sid) hk hQ) (receiver_width.comp hk) htw
  have hp : ComputableInPolyTime (fun x => patchOf Sid (k x) (Q x) (tw x) (cw x)) e encBits :=
    patchW_ppt hk hfirst (slice_ppt (seedW_ppt hk hQ) (columns_width.comp hk) htw) hrecv
      (slice_ppt (maskOff_ppt (Sid := Sid) hk hQ) (masks_width.comp hk) htw) hcw
  have hs := slice_ppt (sendOff_ppt (Sid := Sid) hk hQ) (sender_width.comp hk) htw
  have hl : ComputableInPolyTime (fun x => liveW Sid (k x) (Q x) (tw x)) e encBits :=
    bitsAppend (bitsAppend (bitsTakeWithInput hs (baseW_ppt.comp hk))
      (bitsDropWithInput hs (unary_add' (baseW_ppt.comp hk) (const 1))))
      (bitsAppend hfirst (bitsAppend hrecv (bitsAppend (clockDefault.ppt.comp hk)
        (lazyDefault.ppt.comp hk))))
  have hst : ComputableInPolyTime (fun x => encProd encBits (encProd encBits encBits)
      (bankEncoding (banksOf Sid (k x) (Q x) (lm x) (fm x) (tw x)).1,
        (bankEncoding (banksOf Sid (k x) (Q x) (lm x) (fm x) (tw x)).2,
          patchOf Sid (k x) (Q x) (tw x) (cw x)))) e encBits :=
    (hb1.prod (hb2.prod hp)).of_enc_eq (encMid := encProd encBits (encProd encBits encBits))
      fun _ => rfl
  exact (hst.prod ((const []).prod hl)).of_enc_eq
    (encMid := encProd encBits (encProd encBits encBits)) fun _ => rfl

end Ppt

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestBoot
