import QromOT.Grouped.Certified.Compile.Programs.StartAux.Plumb
import QromOT.Grouped.Certified.Compile.Kernel.Linear
import QromOT.Grouped.Certified.Compile.Kernel.Regev

/-! # X1p1: the packet of one group (`Reads.firstGroup`) compiled

```
firstGroup r i = fetch .matrix i >>= fun A =>                       -- stageMatrix
  fetch .outer (i, r.choice i, r.z i) >>= fun F =>                    -- stageOuter
  let t := P.pubKey A (r.key i) - F
  fetch .inner (i, r.choice i, t, r.l i) >>= fun H =>                 -- stageInner
  pure (t, (S.layout.view (r.choice i)).symm (r.l i, r.z i + H))
```

Each stage is compiled for every fetcher, over every index type, for argument families with
polynomial-time code words (the group, the branch, the key coins and the two pads of the group);
the next stage is compiled over the index extended by the answer word, at the decoded answer
(`StartAux.fetchThen`). Word kernels: `RegevWord.keyWord` (the public key), `LinearWord.addWord`
(XOR on keys and pads), `LayoutKernel.viewWord` (the inverse view).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified.StartAux
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod)
open FS.Growing FourWay
open FourWay.LayoutKernel (viewWord viewWord_ppt viewWord_symm_exact dataCode padsCode)
open FourWay.LinearWord (addWord addWord_ppt addWord_exact)
open FourWay.RegevWord (keyWord keyWord_ppt keyWord_exact)

/-! ### The programs after each answer -/

/-- The packet of a group from its inner answer. -/
abbrev groupOut (k : ℕ) (c : Layout.Digit) (l z : (batch k).Pad) (t : (batch k).Key)
    (H : (batch k).Pad) : Layout.Packet (batch k).Key (shape k).D :=
  (t, ((shape k).layout.view c).symm (l, z + H))

/-- After the outer answer (`t` is the shifted key). -/
abbrev restInner (k : ℕ) (g : (shape k).G) (c : Layout.Digit) (l z : (batch k).Pad)
    (t : (batch k).Key) : (shape k).Code (Layout.Packet (batch k).Key (shape k).D) :=
  Reads.fetch (shape k) .inner (g, c, t, l) >>= fun H => pure (groupOut k c l z t H)

/-- After the matrix answer. -/
abbrev restOuter (k : ℕ) (g : (shape k).G) (c : Layout.Digit) (kc : (batch k).KeyCoins)
    (l z : (batch k).Pad) (A : (shape k).Answer .matrix) :
    (shape k).Code (Layout.Packet (batch k).Key (shape k).D) :=
  Reads.fetch (shape k) .outer (g, c, z) >>= fun F =>
    restInner k g c l z ((batch k).pubKey A kc - F)

/-- **The packet program is the fetch chain.** -/
theorem firstGroup_eq (k : ℕ) (r : (shape k).Receiver) (g : (shape k).G) :
    Reads.firstGroup r g =
      Reads.fetch (shape k) .matrix g >>= restOuter k g (r.choice g) (r.key g) (r.l g) (r.z g) :=
  rfl

/-! ### Words -/

theorem key_sub (k : ℕ) (a b : (batch k).Key) : a - b = a + b := by
  funext j
  change a j - b j = a j + b j
  generalize a j = x
  generalize b j = y
  fin_cases x <;> fin_cases y <;> rfl

/-- The word of the shifted key. -/
theorem shift_word (k : ℕ) (A : (shape k).Answer .matrix) (kc : (batch k).KeyCoins)
    (F : (batch k).Key) :
    word (batch k).keyCode ((batch k).pubKey A kc - F) =
      addWord (keyWord k (word (answerCode k .matrix) A) (word (bitsCode (kcSize k)) kc))
        (word (bitsCode (keySize k)) F) := by
  rw [keyWord_exact, key_sub]
  exact (addWord_exact (m := keySize k) _ F).symm

/-- The word of the packet. -/
theorem groupOut_word (k : ℕ) (c : Layout.Digit) (l z : (batch k).Pad) (t : (batch k).Key)
    (H : (batch k).Pad) :
    word (Wire.packet k) (groupOut k c l z t H) =
      word (bitsCode (keySize k)) t ++ viewWord (k, word digitCode c,
        word (bitsCode (n k * 2)) l ++
          addWord (word (bitsCode (n k * 2)) z) (word (bitsCode (n k * 2)) H)) := by
  have h1 : addWord (word (bitsCode (n k * 2)) z) (word (bitsCode (n k * 2)) H) =
      word (bitsCode (n k * 2)) (z + H) := addWord_exact (m := n k * 2) z H
  have h2 : word (padsCode k) (l, z + H) =
      word (bitsCode (n k * 2)) l ++ word (bitsCode (n k * 2)) (z + H) := word_prod _ _ _
  rw [h1, ← h2, viewWord_symm_exact]
  exact word_prod (bitsCode (keySize k)) (dataCode k) _

theorem inner_word (k : ℕ) (g : (shape k).G) (c : Layout.Digit) (t : (batch k).Key)
    (l : (batch k).Pad) :
    word (inputCode k .inner) (g, c, t, l) = word (groupCode k) g ++ (word digitCode c ++
      (word (bitsCode (keySize k)) t ++ word (bitsCode (n k * 2)) l)) := by
  change word ((groupCode k).prod (digitCode.prod ((bitsCode (keySize k)).prod
    (bitsCode (n k * 2))))) (g, c, t, l) = _
  rw [word_prod, word_prod, word_prod]

theorem outer_word (k : ℕ) (g : (shape k).G) (c : Layout.Digit) (z : (batch k).Pad) :
    word (inputCode k .outer) (g, c, z) = word (groupCode k) g ++ (word digitCode c ++
      word (bitsCode (n k * 2)) z) := by
  change word ((groupCode k).prod (digitCode.prod (bitsCode (n k * 2)))) (g, c, z) = _
  rw [word_prod, word_prod]

/-! ### The compiled stages -/

section Stages
variable {Op : Type} [DecidableEq Op] {β : Type} {e : β ↪ List Bool} {κ : β → ℕ}
  (F : Fetcher Op e κ) (hκ : ComputableInPolyTime κ e encUnary)
  (g : (b : β) → (shape (κ b)).G)
  (hg : ComputableInPolyTime (fun b => word (groupCode (κ b)) (g b)) e encBits)
  (c : β → Layout.Digit) (hc : ComputableInPolyTime (fun b => word digitCode (c b)) e encBits)
  (l : (b : β) → (batch (κ b)).Pad)
  (hl : ComputableInPolyTime (fun b => word (bitsCode (n (κ b) * 2)) (l b)) e encBits)
  (z : (b : β) → (batch (κ b)).Pad)
  (hz : ComputableInPolyTime (fun b => word (bitsCode (n (κ b) * 2)) (z b)) e encBits)

local notation "fst" => ComputableInPolyTime.fst e encBits

include hg hc hl in
theorem innerIn_ppt (t : (b : β) → (batch (κ b)).Key)
    (ht : ComputableInPolyTime (fun b => word (bitsCode (keySize (κ b))) (t b)) e encBits) :
    ComputableInPolyTime (fun b => word (inputCode (κ b) .inner) (g b, c b, t b, l b)) e encBits :=
  (ComputableInPolyTime.bitsAppend hg (ComputableInPolyTime.bitsAppend hc
    (ComputableInPolyTime.bitsAppend ht hl))).of_enc_eq fun b =>
      congrArg encBits (inner_word (κ b) (g b) (c b) (t b) (l b))

include hκ hc hl hz in
theorem groupOut_ppt (t : (b : β) → (batch (κ b)).Key)
    (ht : ComputableInPolyTime (fun b => word (bitsCode (keySize (κ b))) (t b)) e encBits) :
    ComputableInPolyTime (fun b' : β × List Bool => word (Wire.packet (κ b'.1))
      (groupOut (κ b'.1) (c b'.1) (l b'.1) (z b'.1) (t b'.1)
        (fullDec (answerCode (κ b'.1) .inner) (answer_full (κ b'.1) .inner) b'.2)))
      (encProd e encBits) encBits :=
  (ComputableInPolyTime.bitsAppend (ht.comp fst)
    (viewWord_ppt.comp ((hκ.comp fst).prod ((hc.comp fst).prod
      (ComputableInPolyTime.bitsAppend (hl.comp fst)
        (addWord_ppt (hz.comp fst) (answerDec_ppt hκ .inner))))))).of_enc_eq fun _ =>
    congrArg encBits (groupOut_word _ _ _ _ _ _)

/-- The inner fetch and the packet. -/
def stageInner (t : (b : β) → (batch (κ b)).Key)
    (ht : ComputableInPolyTime (fun b => word (bitsCode (keySize (κ b))) (t b)) e encBits) :
    Compiled F (fun b => Wire.packet (κ b)) (fun b => restInner (κ b) (g b) (c b) (l b) (z b) (t b)) :=
  fetchThen F hκ .inner (fun b => (g b, c b, t b, l b)) (innerIn_ppt g hg c hc l hl t ht)
    (fun b H => pure (groupOut (κ b) (c b) (l b) (z b) (t b) H))
    (Compiled.pure (ext F)
      (fun b' => groupOut (κ b'.1) (c b'.1) (l b'.1) (z b'.1) (t b'.1)
        (fullDec (answerCode (κ b'.1) .inner) (answer_full (κ b'.1) .inner) b'.2))
      (groupOut_ppt hκ c hc l hl z hz t ht))

include hg hc hz in
theorem outerIn_ppt :
    ComputableInPolyTime (fun b => word (inputCode (κ b) .outer) (g b, c b, z b)) e encBits :=
  (ComputableInPolyTime.bitsAppend hg (ComputableInPolyTime.bitsAppend hc hz)).of_enc_eq fun b =>
    congrArg encBits (outer_word (κ b) (g b) (c b) (z b))

include hκ in
theorem shift_ppt (kc : (b : β) → (batch (κ b)).KeyCoins)
    (hkc : ComputableInPolyTime (fun b => word (bitsCode (kcSize (κ b))) (kc b)) e encBits)
    (A : (b : β) → (shape (κ b)).Answer .matrix)
    (hA : ComputableInPolyTime (fun b => word (answerCode (κ b) .matrix) (A b)) e encBits) :
    ComputableInPolyTime (fun b' : β × List Bool => word (bitsCode (keySize (κ b'.1)))
      ((batch (κ b'.1)).pubKey (A b'.1) (kc b'.1) -
        fullDec (answerCode (κ b'.1) .outer) (answer_full (κ b'.1) .outer) b'.2))
      (encProd e encBits) encBits :=
  (addWord_ppt (keyWord_ppt (hκ.comp fst) (hA.comp fst) (hkc.comp fst))
    (answerDec_ppt hκ .outer)).of_enc_eq fun _ => congrArg encBits (shift_word _ _ _ _)

/-- The outer fetch. -/
def stageOuter (kc : (b : β) → (batch (κ b)).KeyCoins)
    (hkc : ComputableInPolyTime (fun b => word (bitsCode (kcSize (κ b))) (kc b)) e encBits)
    (A : (b : β) → (shape (κ b)).Answer .matrix)
    (hA : ComputableInPolyTime (fun b => word (answerCode (κ b) .matrix) (A b)) e encBits) :
    Compiled F (fun b => Wire.packet (κ b))
      (fun b => restOuter (κ b) (g b) (c b) (kc b) (l b) (z b) (A b)) :=
  fetchThen F hκ .outer (fun b => (g b, c b, z b)) (outerIn_ppt g hg c hc z hz)
    (fun b F' => restInner (κ b) (g b) (c b) (l b) (z b) ((batch (κ b)).pubKey (A b) (kc b) - F'))
    (stageInner (ext F) (hκ.comp fst) (fun b' => g b'.1) (hg.comp fst) (fun b' => c b'.1)
      (hc.comp fst) (fun b' => l b'.1) (hl.comp fst) (fun b' => z b'.1) (hz.comp fst)
      (fun b' => (batch (κ b'.1)).pubKey (A b'.1) (kc b'.1) -
        fullDec (answerCode (κ b'.1) .outer) (answer_full (κ b'.1) .outer) b'.2)
      (shift_ppt hκ kc hkc A hA))

/-- The matrix fetch: the whole packet program. -/
def stageMatrix (kc : (b : β) → (batch (κ b)).KeyCoins)
    (hkc : ComputableInPolyTime (fun b => word (bitsCode (kcSize (κ b))) (kc b)) e encBits) :
    Compiled F (fun b => Wire.packet (κ b))
      (fun b => Reads.fetch (shape (κ b)) .matrix (g b) >>=
        restOuter (κ b) (g b) (c b) (kc b) (l b) (z b)) :=
  fetchThen F hκ .matrix g hg (fun b A => restOuter (κ b) (g b) (c b) (kc b) (l b) (z b) A)
    (stageOuter (ext F) (hκ.comp fst) (fun b' => g b'.1) (hg.comp fst) (fun b' => c b'.1)
      (hc.comp fst) (fun b' => l b'.1) (hl.comp fst) (fun b' => z b'.1) (hz.comp fst)
      (fun b' => kc b'.1) (hkc.comp fst)
      (fun b' => fullDec (answerCode (κ b'.1) .matrix) (answer_full (κ b'.1) .matrix) b'.2)
      (answerDec_ppt hκ .matrix))

end Stages

end QromOT.BatchOT.Grouped.Lattice.Certified.StartAux
