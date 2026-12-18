import QromOT.Grouped.Certified.Compile.Programs.BodyAux.Plumb
import QromOT.Grouped.Certified.Compile.Kernel.Linear

/-! # X1p2a: `Reads.key` compiled

`Reads.key K g a` reads the inner pad of the packet `K g` at branch `a`, then the outer key mask
at the address shifted by that pad, and adds the mask to the key part of the packet. Word
kernels (`packetWord`, `innerInWord`, `outerInWord`, `keyOutWord`) with exactness on canonical
words, and the compiled form `Compiled.keyAt` over any fetcher, with the first message, the group
and the branch given by polynomial-time words.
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
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (length_word word_prod)
open FS.Growing FourWay
open QromOT.BatchOT.Global.RegevField (indexValue indexValue_ppt indexValue_fin)
open FourWay.LayoutKernel (blockWord blockWord_ppt block_pi innerWord innerWord_ppt
  innerProgram_exact viewWord viewWord_ppt viewWord_snd bits_width')
open FourWay.LinearWord (addWord addWord_ppt addWord_exact)

namespace BodyAux

/-! ### Word kernels -/

/-- The packet of group `g`: input `(k, first message word, group word)`. -/
def packetWord (k : ℕ) (kw gw : List Bool) : List Bool :=
  blockWord (Wire.packet k).width (indexValue (n k) gw) kw

theorem packetWord_exact (k : ℕ) (K : (shape k).First) (g : Fin (n k)) :
    packetWord k (word (Wire.first k) K) (word (groupCode k) g) = word (Wire.packet k) (K g) := by
  have hg : indexValue (n k) (word (groupCode k) g) = g := indexValue_fin _ _ _ g
  unfold packetWord
  rw [hg]
  exact block_pi (Wire.packet k) K g

theorem packetWord_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {kw gw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hkw : ComputableInPolyTime kw e encBits)
    (hgw : ComputableInPolyTime gw e encBits) :
    ComputableInPolyTime (fun x => packetWord (k x) (kw x) (gw x)) e encBits :=
  blockWord_ppt (Wire.width_packet.comp hk) (indexValue_ppt (n_ppt.comp hk) hgw) hkw

theorem packet_key (k : ℕ) (p : Layout.Packet (batch k).Key (shape k).D) :
    (word (Wire.packet k) p).take (keySize k) = word (batch k).keyCode p.1 := by
  have h : word (Wire.packet k) p =
      word (batch k).keyCode p.1 ++ word (LayoutKernel.dataCode k) p.2 := word_prod _ _ p
  rw [h]
  exact List.take_left' (by rw [length_word]; exact bits_width' _)

theorem packet_data (k : ℕ) (p : Layout.Packet (batch k).Key (shape k).D) :
    (word (Wire.packet k) p).drop (keySize k) = word (LayoutKernel.dataCode k) p.2 := by
  have h : word (Wire.packet k) p =
      word (batch k).keyCode p.1 ++ word (LayoutKernel.dataCode k) p.2 := word_prod _ _ p
  rw [h]
  exact List.drop_left' (by rw [length_word]; exact bits_width' _)

/-- The `.inner` input word: input `(k, first message, group, branch)`. -/
def innerInWord (k : ℕ) (kw gw dw : List Bool) : List Bool :=
  gw ++ (dw ++ innerWord (k, dw, packetWord k kw gw))

theorem innerInWord_exact (k : ℕ) (K : (shape k).First) (g : Fin (n k)) (a : Layout.Digit) :
    innerInWord k (word (Wire.first k) K) (word (groupCode k) g) (word digitCode a) =
      word (inputCode k .inner) (g, a, (shape k).layout.inner (K g) a) := by
  unfold innerInWord
  rw [packetWord_exact]
  have h := innerProgram_exact k (K g) a
  change innerWord _ = _ at h
  rw [h]
  exact ((word_prod (groupCode k) (digitCode.prod ((batch k).keyCode.prod (batch k).padCode))
    (g, a, (shape k).layout.inner (K g) a)).trans (congrArg (word (groupCode k) g ++ ·)
      (word_prod digitCode ((batch k).keyCode.prod (batch k).padCode)
        (a, (shape k).layout.inner (K g) a)))).symm

theorem innerInWord_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {kw gw dw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hkw : ComputableInPolyTime kw e encBits)
    (hgw : ComputableInPolyTime gw e encBits) (hdw : ComputableInPolyTime dw e encBits) :
    ComputableInPolyTime (fun x => innerInWord (k x) (kw x) (gw x) (dw x)) e encBits :=
  bitsAppend hgw (bitsAppend hdw (innerWord_ppt.comp (hk.prod (hdw.prod
    (packetWord_ppt hk hkw hgw)))))

/-- The `.outer` input word: input `(k, first message, group, branch, inner answer)`. -/
def outerInWord (k : ℕ) (kw gw dw hw : List Bool) : List Bool :=
  gw ++ (dw ++ addWord ((viewWord (k, dw, (packetWord k kw gw).drop (keySize k))).drop (n k * 2))
    hw)

theorem outerInWord_exact (k : ℕ) (K : (shape k).First) (g : Fin (n k)) (a : Layout.Digit)
    (H : (batch k).Pad) :
    outerInWord k (word (Wire.first k) K) (word (groupCode k) g) (word digitCode a)
        (word (bitsCode (n k * 2)) H) =
      word (inputCode k .outer) (g, a, ((shape k).layout.view a (K g).2).2 + H) := by
  unfold outerInWord
  rw [packetWord_exact, packet_data, viewWord_snd]
  have h := addWord_exact (m := n k * 2) (((shape k).layout.view a (K g).2).2) H
  exact (congrArg (fun z => word (groupCode k) g ++ (word digitCode a ++ z)) h).trans
    ((word_prod (groupCode k) (digitCode.prod (bitsCode (n k * 2)))
      (g, a, ((shape k).layout.view a (K g).2).2 + H)).trans (congrArg (word (groupCode k) g ++ ·)
        (word_prod digitCode (bitsCode (n k * 2)) (a, ((shape k).layout.view a (K g).2).2 + H)))).symm

theorem outerInWord_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {kw gw dw hw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hkw : ComputableInPolyTime kw e encBits)
    (hgw : ComputableInPolyTime gw e encBits) (hdw : ComputableInPolyTime dw e encBits)
    (hhw : ComputableInPolyTime hw e encBits) :
    ComputableInPolyTime (fun x => outerInWord (k x) (kw x) (gw x) (dw x) (hw x)) e encBits :=
  bitsAppend hgw (bitsAppend hdw (addWord_ppt
    (bitsDropWithInput (viewWord_ppt.comp (hk.prod (hdw.prod
      (bitsDropWithInput (packetWord_ppt hk hkw hgw) (keySize_ppt.comp hk)))))
      (unary_mul' (n_ppt.comp hk) (const 2))) hhw))

/-- The key: input `(k, first message, group, outer answer)`. -/
def keyOutWord (k : ℕ) (kw gw fw : List Bool) : List Bool :=
  addWord ((packetWord k kw gw).take (keySize k)) fw

theorem keyOutWord_exact (k : ℕ) (K : (shape k).First) (g : Fin (n k)) (F : (batch k).Key) :
    keyOutWord k (word (Wire.first k) K) (word (groupCode k) g) (word (bitsCode (keySize k)) F) =
      word (batch k).keyCode ((K g).1 + F) := by
  unfold keyOutWord
  rw [packetWord_exact, packet_key]
  exact addWord_exact (m := keySize k) (K g).1 F

theorem keyOutWord_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {kw gw fw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hkw : ComputableInPolyTime kw e encBits)
    (hgw : ComputableInPolyTime gw e encBits) (hfw : ComputableInPolyTime fw e encBits) :
    ComputableInPolyTime (fun x => keyOutWord (k x) (kw x) (gw x) (fw x)) e encBits :=
  addWord_ppt (bitsTakeWithInput (packetWord_ppt hk hkw hgw) (keySize_ppt.comp hk)) hfw

end BodyAux

/-! ### The compiled key -/

section Compiled
open BodyAux
variable {Op : Type} [DecidableEq Op] {β : Type} {e : β ↪ List Bool} {κ : β → ℕ}

theorem NoSample.key {k : ℕ} (K : (shape k).First) (g : (shape k).G) (a : (shape k).A) :
    NoSample (Reads.key K g a) :=
  (NoSample.fetch _ _ _).bind fun _ => (NoSample.fetch _ _ _).bind fun _ => NoSample.pure _

/-- `Reads.key` as a fetch followed by a mapped fetch. -/
theorem key_eq {k : ℕ} (K : (shape k).First) (g : (shape k).G) (a : (shape k).A) :
    Reads.key K g a = Reads.fetch (shape k) .inner (g, a, (shape k).layout.inner (K g) a) >>=
      fun H => (fun F' => (K g).1 + F') <$>
        Reads.fetch (shape k) .outer (g, a, ((shape k).layout.view a (K g).2).2 + H) := by
  simp only [Reads.key, map_eq_bind_pure_comp]
  rfl

/-- **`Reads.key` compiled** over any fetcher, for a first message, a group and a branch given by
polynomial-time words. -/
def Compiled.keyAt (F : Fetcher Op e κ) (hκ : ComputableInPolyTime κ e encUnary)
    (K : (b : β) → (shape (κ b)).First)
    (hK : ComputableInPolyTime (fun b => word (Wire.first (κ b)) (K b)) e encBits)
    (g : (b : β) → Fin (n (κ b)))
    (hg : ComputableInPolyTime (fun b => word (groupCode (κ b)) (g b)) e encBits)
    (d : β → Layout.Digit)
    (hd : ComputableInPolyTime (fun b => word digitCode (d b)) e encBits) :
    Compiled F (fun b => (batch (κ b)).keyCode) (fun b => Reads.key (K b) (g b) (d b)) :=
  have f₁ := ComputableInPolyTime.fst e encBits
  have f₂ := f₁.comp (ComputableInPolyTime.fst (encProd e encBits) encBits)
  Compiled.ofEq F (Compiled.bindD F
    (Compiled.fetch F hκ .inner
      (fun b => (g b, d b, (shape (κ b)).layout.inner (K b (g b)) (d b)))
      ((innerInWord_ppt hκ hK hg hd).of_enc_eq fun b =>
        congrArg encBits (innerInWord_exact (κ b) (K b) (g b) (d b)).symm))
    (fun b => answer_full (κ b) .inner)
    (fun b H => (fun F' => (K b (g b)).1 + F') <$> Reads.fetch (shape (κ b)) .outer
      (g b, d b, ((shape (κ b)).layout.view (d b) (K b (g b)).2).2 + H))
    (Compiled.map (Fetcher.ext F)
      (Compiled.fetch (Fetcher.ext F) (hκ.comp f₁) .outer
        (fun c => (g c.1, d c.1, ((shape (κ c.1)).layout.view (d c.1) (K c.1 (g c.1)).2).2 +
          fullDec (answerCode (κ c.1) .inner) (answer_full (κ c.1) .inner) c.2))
        ((outerInWord_ppt (hκ.comp f₁) (hK.comp f₁) (hg.comp f₁) (hd.comp f₁)
          (fullDec_ppt (fun b => answerCode (κ b) .inner) (fun b => answer_full (κ b) .inner)
            ((answerWidth .inner).comp hκ))).of_enc_eq fun c =>
          congrArg encBits (outerInWord_exact (κ c.1) (K c.1) (g c.1) (d c.1) _).symm))
      (fun c F' => (K c.1 (g c.1)).1 + F')
      (fun x => keyOutWord (κ x.1.1) (word (Wire.first (κ x.1.1)) (K x.1.1))
        (word (groupCode (κ x.1.1)) (g x.1.1)) x.2)
      (keyOutWord_ppt (hκ.comp f₂) (hK.comp f₂) (hg.comp f₂)
        (ComputableInPolyTime.snd (encProd e encBits) encBits))
      fun c y => keyOutWord_exact (κ c.1) (K c.1) (g c.1) y))
    fun b => (key_eq (K b) (g b) (d b)).symm

end Compiled

end QromOT.BatchOT.Grouped.Lattice.Certified
