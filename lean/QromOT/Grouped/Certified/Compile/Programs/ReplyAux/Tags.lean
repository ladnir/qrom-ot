import QromOT.Grouped.Certified.Compile.Programs.ReplyAux.Decode
import QromOT.Grouped.Certified.Compile.Kernel.Linear
import QromOT.Grouped.Certified.Honest.StateAux.TapeSlots
import QromOT.Efficiency.Honest.Index

/-! # X1p2b: the tag reads of the reply

The last part of `Reads.reply`: with the sender tape `s`, the body `L`, the challenge `ρ`, the
tweak answer `v` and the check answer `A` in hand,

```
let δ := s.difference.val + P.tweak v
let tags ← gather S.enumCheck fun j => gather bitEnum fun b =>
  fetch S .tag (s.salt, ρ, j, b, lam P.π δ b (mix (P.column A j) s.base))
return ((L, tags), δ)
```

compiled (`ReplyAux.tail`) for every fetcher with the orders, by `Compiled.gather₂` over
`Check = Fin (count k)` (`finEnum`) and `ZMod 2 = Fin 2` (`finEnum 2`). The total read family at
the outer position `j` and inner position `j'` reads at `⟨j % count k⟩` and `⟨j' % 2⟩`
(`tagAt`); its address word is assembled from the sender-tape slots (`State.sndSlot*`), the
index words (`HonestQPTAddrWord.index`) and the label kernels (`LinearWord.colMixWord`,
`lamWord`, `deltaWord`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified.ReplyAux
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod)
open QromOT.BatchOT.Global.HonestQPTAddrWord renaming index → ixWord
open QromOT.BatchOT.Global.HonestQPTAddrWord (index_exact index_lift indexWidth)
open QromOT.BatchOT.Global.HonestQPTField renaming branch → headBit
open QromOT.BatchOT.Global.HonestQPTField (branch_lift)
open QromOT.BatchOT.Global.HonestQPTFrame (slice)
open FS.Growing FourWay
open FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit)
open FourWay.LinearWord (lamWord lamWord_ppt lamWord_exact deltaWord deltaWord_ppt
  deltaWord_exact colMixWord colMixWord_ppt colMixWord_exact labelsCode branch_zmod2)

/-! ### Words of the sender fields -/

section Fields
variable {α : Type} {i : α ↪ List Bool} {κ : α → ℕ} (hκ : ComputableInPolyTime κ i encUnary)
  (s : (a : α) → (shape (κ a)).Sender)
  (hs : ComputableInPolyTime (fun a => word (State.sender (κ a)) (s a)) i encBits)
include hκ hs

theorem salt_ppt : ComputableInPolyTime (fun a => word (bitsCode (2 * κ a)) (s a).salt) i
    encBits := by
  have h := State.sndSlotSalt.slice_ppt hκ hs
  have e : (fun a => slice (word (State.sender (κ a)) (s a)) (State.sndSlotSalt.off (κ a))
      (State.sndSlotSalt.field (κ a)).width) = fun a => word (bitsCode (2 * κ a)) (s a).salt :=
    funext fun a => State.sndSlotSalt.slice_word (κ a) (s a)
  rwa [e] at h

theorem base_ppt : ComputableInPolyTime (fun a => word (labelsCode (κ a)) (s a).base) i
    encBits := by
  have h := State.sndSlotBase.slice_ppt hκ hs
  have e : (fun a => slice (word (State.sender (κ a)) (s a)) (State.sndSlotBase.off (κ a))
      (State.sndSlotBase.field (κ a)).width) = fun a => word (labelsCode (κ a)) (s a).base :=
    funext fun a => State.sndSlotBase.slice_word (κ a) (s a)
  rwa [e] at h

theorem difference_ppt :
    ComputableInPolyTime (fun a => word (Sample.diffCode (κ a)) (s a).difference) i encBits := by
  have h := State.sndSlotDifference.slice_ppt hκ hs
  have e : (fun a => slice (word (State.sender (κ a)) (s a)) (State.sndSlotDifference.off (κ a))
      (State.sndSlotDifference.field (κ a)).width) =
      fun a => word (Sample.diffCode (κ a)) (s a).difference :=
    funext fun a => State.sndSlotDifference.slice_word (κ a) (s a)
  rwa [e] at h

end Fields

/-! ### The reads -/

/-- The sender's difference after the tweak. -/
abbrev tagDelta (k : ℕ) (s : (shape k).Sender) (v : (shape k).Answer .tweak) : (batch k).L :=
  s.difference.val + (batch k).tweak v

/-- One tag read. -/
abbrev tagRead (k : ℕ) (s : (shape k).Sender) (ρ : (shape k).Answer .challenge)
    (A : (shape k).Answer .check) (δ : (batch k).L) (j : (batch k).Check) (b : ZMod 2) :
    (shape k).Code ((shape k).Answer .tag) :=
  Reads.fetch (shape k) .tag (s.salt, ρ, j, b, lam (batch k).π δ b (mix ((batch k).column A j) s.base))

theorem count_pos (k : ℕ) : 0 < count k := by
  unfold count
  omega

/-- The check index at a natural position. -/
def checkAt (k j : ℕ) : (batch k).Check := ⟨j % count k, Nat.mod_lt _ (count_pos k)⟩

/-- The bit at a natural position. -/
def bitAt (j : ℕ) : ZMod 2 := (⟨j % 2, Nat.mod_lt _ two_pos⟩ : Fin 2)

/-- The total tag read family. -/
abbrev tagAt (k : ℕ) (s : (shape k).Sender) (ρ : (shape k).Answer .challenge)
    (A : (shape k).Answer .check) (δ : (batch k).L) (j j' : ℕ) :
    (shape k).Code ((shape k).Answer .tag) :=
  tagRead k s ρ A δ (checkAt k j) (bitAt j')

theorem checkAt_word (k j : ℕ) :
    word (checkIxCode k) (checkAt k j) = ixWord (Nat.clog 2 (count k)) (j % count k) :=
  (index_exact _ _).symm

theorem bitAt_word (j : ℕ) : word bitCode (bitAt j) = ixWord 1 (j % 2) :=
  (index_exact _ _).symm

theorem tagInput_word (k : ℕ) (x : (shape k).Input .tag) :
    word (inputCode k .tag) x = word (bitsCode (2 * k)) x.1 ++ (word (bitsCode (digestSize k)) x.2.1 ++
      (word (checkIxCode k) x.2.2.1 ++ (word bitCode x.2.2.2.1 ++
        word (bitsCode (label k)) x.2.2.2.2))) := by
  change word ((bitsCode (2 * k)).prod ((bitsCode (digestSize k)).prod
      ((checkIxCode k).prod (bitCode.prod (bitsCode (label k)))))) x = _
  rw [word_prod, word_prod, word_prod, word_prod]

/-- The word of the label of a tag read. -/
theorem tagLabel_word (k : ℕ) (s : (shape k).Sender) (v : (shape k).Answer .tweak)
    (A : (shape k).Answer .check) (j j' : ℕ) :
    word (bitsCode (label k)) (lam (batch k).π (tagDelta k s v) (bitAt j')
        (mix ((batch k).column A (checkAt k j)) s.base)) =
      lamWord (deltaWord (word (Sample.diffCode k) s.difference) (word (answerCode k .tweak) v))
        (headBit (ixWord 1 (j' % 2)))
        (colMixWord k (word (answerCode k .check) A) (j % count k) (word (labelsCode k) s.base)) := by
  have h2 : colMixWord k (word (answerCode k .check) A) (j % count k) (word (labelsCode k) s.base) =
      word (batch k).labCode (mix ((batch k).column A (checkAt k j)) s.base) :=
    colMixWord_exact k A (checkAt k j) s.base
  have h3 : headBit (ixWord 1 (j' % 2)) = branchBit (bitAt j') := by
    rw [← bitAt_word]; exact branch_zmod2 _
  rw [deltaWord_exact, h2, h3]
  exact (lamWord_exact k _ _ _).symm

end QromOT.BatchOT.Grouped.Lattice.Certified.ReplyAux
