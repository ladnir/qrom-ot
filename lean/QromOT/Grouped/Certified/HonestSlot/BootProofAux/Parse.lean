import QromOT.Grouped.Certified.HonestSlot.BootProofAux.Bank
import QromOT.Grouped.Certified.HonestSlot.BootProofAux.Slice

/-! # X5b (parse): the parts of the input word and the tape widths in polynomial time

* the input parts (`tapePart`, `formatOf`, `localModsOf`, `foreignModsOf`, the challenge word
  `cwOf` of `bootChallenge`) of `(k, w)`;
* the widths of the tape fields and their offsets, from unary `k` and `Q` (`seedLen_eq`: the seed
  widths are `seedLen`).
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
open QromOT.BatchOT.Global.CertifiedPartyUniform (length_word width_prod width_pi)
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits delimit)
open FS.Seeded FS.Growing Gate HonestSlotMachine SenderMachine TapeCode
open Wire (width_bits width_grid width_branches)

/-! ### The input word -/

/-- The challenge word of an input word (`bootChallenge k w = challengeOf k (cwOf (k, w))`). -/
def cwOf (x : ℕ × List Bool) : List Bool :=
  assembleWord (x.1, encProd encBits encBits (contextPart x.2, samplePart x.2))

theorem bootChallenge_eq (k : ℕ) (w : List Bool) : bootChallenge k w = challengeOf k (cwOf (k, w)) :=
  rfl

section Input
variable {I : Type} {e : I ↪ List Bool} {w : I → List Bool}

theorem bitsLen_ppt (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => (w x).length) e encUnary :=
  (bitsMapWithInput (f := fun _ _ => true) hw (const true)).of_enc_eq fun x => by
    rw [encUnary_apply, encBits_apply, List.map_const']

theorem sidePart_ppt (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => sidePart (w x)) e encBits :=
  ComputableInPolyTime.dropDelimited.comp (ComputableInPolyTime.dropDelimited.comp
    (ComputableInPolyTime.dropDelimited.comp (ComputableInPolyTime.undelimit.comp hw)))

theorem formatOf_ppt (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => formatOf (w x)) e encUnary :=
  bitsLen_ppt (ComputableInPolyTime.undelimit.comp (sidePart_ppt hw))

theorem localModsOf_ppt (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => localModsOf (w x)) e (encList encBits) :=
  computableInPolyTime_frames.comp (ComputableInPolyTime.undelimit.comp
    (ComputableInPolyTime.dropDelimited.comp (sidePart_ppt hw)))

theorem foreignModsOf_ppt (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => foreignModsOf (w x)) e (encList encBits) :=
  computableInPolyTime_frames.comp (ComputableInPolyTime.dropDelimited.comp
    (ComputableInPolyTime.dropDelimited.comp (sidePart_ppt hw)))

theorem tapePart_ppt (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => tapePart (w x)) e encBits :=
  ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.undelimit.comp hw)

end Input

theorem cwOf_ppt : ComputableInPolyTime cwOf (encProd encUnary encBits) encBits := by
  have hw := snd encUnary encBits
  have hc : ComputableInPolyTime (fun x : ℕ × List Bool => contextPart x.2) _ encBits :=
    ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.dropDelimited.comp
      (ComputableInPolyTime.undelimit.comp hw))
  have hs : ComputableInPolyTime (fun x : ℕ × List Bool => samplePart x.2) _ encBits :=
    ComputableInPolyTime.dropDelimited.comp hw
  have hp : ComputableInPolyTime
      (fun x : ℕ × List Bool => encProd encBits encBits (contextPart x.2, samplePart x.2))
      (encProd encUnary encBits) encBits :=
    (hc.prod hs).of_enc_eq (encMid := encProd encBits encBits) fun _ => rfl
  exact assembleWord_ppt.comp ((fst encUnary encBits).prod hp)

/-! ### Widths -/

theorem seedLen_eq (k m : ℕ) : seedLen locFw TableWords.purposes k m = (seedCode k m).width := by
  obtain ⟨c, -⟩ := full_seed k m (fun _ => false)
  rw [← length_word (seedCode k m) c, seed_word,
    length_flatten_blocks locFw k m (seedBlock k m c) (fun d => length_word _ _)]

variable {Sid : Type} [Global.Session Sid]

theorem foreignSeedLen_eq (k m : ℕ) :
    seedLen (forFw Sid) TableWords.purposes k m = (foreignSeedCode Sid k m).width := by
  obtain ⟨c, -⟩ := full_foreignSeed (Sid := Sid) k m (fun _ => false)
  rw [← length_word (foreignSeedCode Sid k m) c, foreignSeed_word,
    length_flatten_blocks (forFw Sid) k m (foreignBlock Sid k m c) (fun d => length_word _ _)]

theorem columns_width : ComputableInPolyTime (fun k => (columnsCode k).width) encUnary encUnary :=
  width_branches (width_pi (width_bits keySize_ppt) n_ppt)

theorem coins_width : ComputableInPolyTime (fun k => (coinsCode k).width) encUnary encUnary :=
  width_branches (width_pi (width_bits kcSize_ppt) n_ppt)

theorem masks_width : ComputableInPolyTime (fun k => (masksCode k).width) encUnary encUnary :=
  width_pi (width_branches (width_bits padSize_ppt)) n_ppt

theorem baseW_ppt : ComputableInPolyTime baseW encUnary encUnary :=
  width_pi (width_bits label_ppt) rawRows_ppt

theorem sender_width : ComputableInPolyTime (fun k => (senderCode k).width) encUnary encUnary :=
  width_prod baseW_ppt (width_prod (width_bits label_ppt) (width_prod (width_bits saltSize_ppt)
    (width_prod (width_pi (width_bits (const 0)) (const 2))
      (width_prod (width_pi (width_pi (width_bits ecSize_ppt) (const 2)) n_ppt)
        (width_prod (width_pi (width_branches (width_bits label_ppt)) n_ppt) (width_bits n_ppt))))))

theorem receiver_width : ComputableInPolyTime (fun k => (receiverCode k).width) encUnary encUnary :=
  width_prod (width_pi (width_bits (const 2)) n_ppt) (width_prod
    (width_pi (width_bits kcSize_ppt) n_ppt) (width_prod (width_pi (width_bits padSize_ppt) n_ppt)
      (width_prod (width_pi (width_bits padSize_ppt) n_ppt) (width_grid n_ppt n_ppt))))

section Widths
variable {I : Type} {e : I ↪ List Bool} {k Q : I → ℕ}

theorem degree_ppt (hk : ComputableInPolyTime k e encUnary) (hQ : ComputableInPolyTime Q e encUnary) :
    ComputableInPolyTime (fun x => degree (k x) (Q x)) e encUnary :=
  (unary_add' (unary_add' (unary_mul' (const 2) hQ) (unary_mul' (const 220) hk)) (const 388)).of_enc_eq
    fun x => by rw [degree_eq]

theorem seedW_ppt (hk : ComputableInPolyTime k e encUnary) (hQ : ComputableInPolyTime Q e encUnary) :
    ComputableInPolyTime (fun x => seedW (k x) (Q x)) e encUnary :=
  (seedLen_ppt locFw locFw_ppt TableWords.purposes hk (degree_ppt hk hQ)).of_enc_eq
    fun x => by rw [seedLen_eq]

theorem forW_ppt (hk : ComputableInPolyTime k e encUnary) (hQ : ComputableInPolyTime Q e encUnary) :
    ComputableInPolyTime (fun x => (foreignSeedCode Sid (k x) (2 * Q x)).width) e encUnary :=
  (seedLen_ppt (forFw Sid) forFw_ppt TableWords.purposes hk (unary_mul' (const 2) hQ)).of_enc_eq
    fun x => by rw [foreignSeedLen_eq]

theorem forOff_ppt (hk : ComputableInPolyTime k e encUnary) (hQ : ComputableInPolyTime Q e encUnary) :
    ComputableInPolyTime (fun x => forOff (k x) (Q x)) e encUnary :=
  unary_add' (seedW_ppt hk hQ) (unary_add' (columns_width.comp hk) (coins_width.comp hk))

theorem sendOff_ppt (hk : ComputableInPolyTime k e encUnary) (hQ : ComputableInPolyTime Q e encUnary) :
    ComputableInPolyTime (fun x => sendOff Sid (k x) (Q x)) e encUnary :=
  unary_add' (seedW_ppt hk hQ) (unary_add' (columns_width.comp hk)
    (unary_add' (coins_width.comp hk) (forW_ppt hk hQ)))

theorem recvOff_ppt (hk : ComputableInPolyTime k e encUnary) (hQ : ComputableInPolyTime Q e encUnary) :
    ComputableInPolyTime (fun x => recvOff Sid (k x) (Q x)) e encUnary :=
  unary_add' (sendOff_ppt hk hQ) (sender_width.comp hk)

theorem firstOff_ppt (hk : ComputableInPolyTime k e encUnary) (hQ : ComputableInPolyTime Q e encUnary) :
    ComputableInPolyTime (fun x => firstOff Sid (k x) (Q x)) e encUnary :=
  unary_add' (recvOff_ppt hk hQ) (receiver_width.comp hk)

theorem maskOff_ppt (hk : ComputableInPolyTime k e encUnary) (hQ : ComputableInPolyTime Q e encUnary) :
    ComputableInPolyTime (fun x => maskOff Sid (k x) (Q x)) e encUnary :=
  unary_add' (firstOff_ppt hk hQ) (Wire.width_first.comp hk)

theorem tapeWidth_ppt (hk : ComputableInPolyTime k e encUnary) (hQ : ComputableInPolyTime Q e encUnary) :
    ComputableInPolyTime (fun x => (tapeCode Sid (k x) (Q x)).width) e encUnary :=
  (unary_add' (seedW_ppt hk hQ) (unary_add' (columns_width.comp hk) (unary_add'
    (coins_width.comp hk) (unary_add' (forW_ppt hk hQ) (unary_add' (sender_width.comp hk)
      (unary_add' (receiver_width.comp hk) (unary_add' (Wire.width_first.comp hk)
        (masks_width.comp hk)))))))).of_enc_eq fun _ => rfl

end Widths

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestBoot
