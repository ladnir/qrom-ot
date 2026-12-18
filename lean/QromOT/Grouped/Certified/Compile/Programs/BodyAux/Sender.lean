import QromOT.Grouped.Certified.Compile.Programs.BodyAux.Plumb
import QromOT.Grouped.Certified.Honest.StateAux.Tapes

/-! # X1p2a: fields of the sender tape word

The sender tape code `State.sender k` is the tuple `base, difference, salt, offsets, coins,
randomness, finalSalt`. Word programs read the fields used by `makeBody` and `prepare`:
`baseWord`, `saltWord`, `coinsWord` (with `coinWord` for one group and head) and `randWord`
(with `randAt` for one group and branch), each exact on the code word of a sender tape.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (length_word word_prod)
open FS.Growing FourWay
open QromOT.BatchOT.Global.RegevField (indexValue indexValue_ppt indexValue_fin)
open FourWay.LayoutKernel (blockWord blockWord_ppt block_pi branchWord branchWord_ppt
  branches_block)
open FourWay.State (sender sndBase sndSalt sndOffsets sndCoins sndRandomness sndFinalSalt
  uniform_sndBase uniform_odd uniform_sndSalt uniform_sndOffsets uniform_sndCoins
  uniform_sndRandomness)

namespace BodyAux

theorem take_prod {X Y : Type} (A : BitCode X) (B : BitCode Y) (x : X) (y : Y) :
    (word (A.prod B) (x, y)).take A.width = word A x := by
  rw [word_prod]
  exact List.take_left' (length_word A x)

theorem drop_prod {X Y : Type} (A : BitCode X) (B : BitCode Y) (x : X) (y : Y) :
    (word (A.prod B) (x, y)).drop A.width = word B y := by
  rw [word_prod]
  exact List.drop_left' (length_word A x)

/-- The sender tape word as its tuple word. -/
theorem sender_word (k : ℕ) (s : (shape k).Sender) :
    word (sender k) s = word ((sndBase k).prod ((State.odd k).prod ((sndSalt k).prod ((sndOffsets k).prod
      ((sndCoins k).prod ((sndRandomness k).prod (sndFinalSalt k)))))))
      (s.base, s.difference, s.salt, s.offsets, s.coins, s.randomness, s.finalSalt) := rfl

/-! ### The fields -/

/-- The row labels `s.base`. -/
def baseWord (k : ℕ) (sw : List Bool) : List Bool := sw.take (sndBase k).width

/-- The salt `s.salt`. -/
def saltWord (k : ℕ) (sw : List Bool) : List Bool :=
  ((sw.drop (sndBase k).width).drop (State.odd k).width).take (sndSalt k).width

/-- The encryption coins `s.coins`. -/
def coinsWord (k : ℕ) (sw : List Bool) : List Bool :=
  ((((sw.drop (sndBase k).width).drop (State.odd k).width).drop (sndSalt k).width).drop
    (sndOffsets k).width).take (sndCoins k).width

/-- The codec randomness `s.randomness`. -/
def randWord (k : ℕ) (sw : List Bool) : List Bool :=
  (((((sw.drop (sndBase k).width).drop (State.odd k).width).drop (sndSalt k).width).drop
    (sndOffsets k).width).drop (sndCoins k).width).take (sndRandomness k).width

theorem baseWord_exact (k : ℕ) (s : (shape k).Sender) :
    baseWord k (word (sender k) s) = word (sndBase k) s.base := by
  rw [baseWord, sender_word, take_prod]

theorem saltWord_exact (k : ℕ) (s : (shape k).Sender) :
    saltWord k (word (sender k) s) = word (sndSalt k) s.salt := by
  rw [saltWord, sender_word, drop_prod, drop_prod, take_prod]

theorem coinsWord_exact (k : ℕ) (s : (shape k).Sender) :
    coinsWord k (word (sender k) s) = word (sndCoins k) s.coins := by
  rw [coinsWord, sender_word, drop_prod, drop_prod, drop_prod, drop_prod, take_prod]

theorem randWord_exact (k : ℕ) (s : (shape k).Sender) :
    randWord k (word (sender k) s) = word (sndRandomness k) s.randomness := by
  rw [randWord, sender_word, drop_prod, drop_prod, drop_prod, drop_prod, drop_prod, take_prod]

section Ppt
variable {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {sw : I → List Bool}
  (hk : ComputableInPolyTime k e encUnary) (hsw : ComputableInPolyTime sw e encBits)
include hk hsw

theorem baseWord_ppt : ComputableInPolyTime (fun x => baseWord (k x) (sw x)) e encBits :=
  bitsTakeWithInput hsw (uniform_sndBase.width.comp hk)

theorem saltWord_ppt : ComputableInPolyTime (fun x => saltWord (k x) (sw x)) e encBits :=
  bitsTakeWithInput (bitsDropWithInput (bitsDropWithInput hsw (uniform_sndBase.width.comp hk))
    (uniform_odd.width.comp hk)) (uniform_sndSalt.width.comp hk)

theorem coinsWord_ppt : ComputableInPolyTime (fun x => coinsWord (k x) (sw x)) e encBits :=
  bitsTakeWithInput (bitsDropWithInput (bitsDropWithInput (bitsDropWithInput
    (bitsDropWithInput hsw (uniform_sndBase.width.comp hk)) (uniform_odd.width.comp hk))
    (uniform_sndSalt.width.comp hk)) (uniform_sndOffsets.width.comp hk))
    (uniform_sndCoins.width.comp hk)

theorem randWord_ppt : ComputableInPolyTime (fun x => randWord (k x) (sw x)) e encBits :=
  bitsTakeWithInput (bitsDropWithInput (bitsDropWithInput (bitsDropWithInput (bitsDropWithInput
    (bitsDropWithInput hsw (uniform_sndBase.width.comp hk)) (uniform_odd.width.comp hk))
    (uniform_sndSalt.width.comp hk)) (uniform_sndOffsets.width.comp hk))
    (uniform_sndCoins.width.comp hk)) (uniform_sndRandomness.width.comp hk)

end Ppt

/-! ### One group -/

theorem finEquiv_symm_val : ∀ h : ZMod 2, (((ZMod.finEquiv 2).symm h : Fin 2) : ℕ) = h.val := by
  decide

/-- The coins of group `j` and head `h` (positions as unary numbers). -/
def coinWord (k : ℕ) (sw : List Bool) (j h : ℕ) : List Bool :=
  blockWord (bitsCode (ecSize k)).width h
    (blockWord (Global.SimQPT.both (bitsCode (ecSize k))).width j (coinsWord k sw))

theorem coinWord_exact (k : ℕ) (s : (shape k).Sender) (j : Fin (n k)) (h : ZMod 2) :
    coinWord k (word (sender k) s) j h.val = word (bitsCode (ecSize k)) (s.coins j h) := by
  rw [coinWord, coinsWord_exact]
  have hb := block_pi (Global.SimQPT.both (bitsCode (ecSize k))) s.coins j
  rw [show sndCoins k = (Global.SimQPT.both (bitsCode (ecSize k))).pi (n k) from rfl, hb,
    ← finEquiv_symm_val h]
  exact block_transfer (bitsCode (ecSize k)) (ZMod.finEquiv 2).symm.toEquiv (s.coins j) h

theorem coinWord_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {sw : I → List Bool} {j h : I → ℕ}
    (hk : ComputableInPolyTime k e encUnary) (hsw : ComputableInPolyTime sw e encBits)
    (hj : ComputableInPolyTime j e encUnary) (hh : ComputableInPolyTime h e encUnary) :
    ComputableInPolyTime (fun x => coinWord (k x) (sw x) (j x) (h x)) e encBits :=
  blockWord_ppt ((Wire.width_bits ecSize_ppt).comp hk) hh
    (blockWord_ppt ((Global.SimQPT.width_both (Wire.width_bits ecSize_ppt)).comp hk) hj
      (coinsWord_ppt hk hsw))

/-- The codec randomness of group `g` and branch `a`: input `(k, sender, group, branch)`. -/
def randAt (k : ℕ) (sw gw dw : List Bool) : List Bool :=
  branchWord ((bitsCode (label k)).width, dw,
    blockWord (Wire.branches (bitsCode (label k))).width (indexValue (n k) gw) (randWord k sw))

theorem randAt_exact (k : ℕ) (s : (shape k).Sender) (g : Fin (n k)) (a : Layout.Digit) :
    randAt k (word (sender k) s) (word (groupCode k) g) (word digitCode a) =
      word (bitsCode (label k)) (s.randomness g a) := by
  have hg : indexValue (n k) (word (groupCode k) g) = g := indexValue_fin _ _ _ g
  rw [randAt, randWord_exact, hg]
  have hb := block_pi (Wire.branches (bitsCode (label k))) s.randomness g
  rw [show sndRandomness k = (Wire.branches (bitsCode (label k))).pi (n k) from rfl, hb]
  exact branches_block (bitsCode (label k)) (s.randomness g) a

theorem randAt_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {sw gw dw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hsw : ComputableInPolyTime sw e encBits)
    (hgw : ComputableInPolyTime gw e encBits) (hdw : ComputableInPolyTime dw e encBits) :
    ComputableInPolyTime (fun x => randAt (k x) (sw x) (gw x) (dw x)) e encBits :=
  branchWord_ppt.comp (((Wire.width_bits label_ppt).comp hk).prod (hdw.prod
    (blockWord_ppt ((Wire.width_branches (Wire.width_bits label_ppt)).comp hk)
      (indexValue_ppt (n_ppt.comp hk) hgw) (randWord_ppt hk hsw))))

end BodyAux

end QromOT.BatchOT.Grouped.Lattice.Certified
