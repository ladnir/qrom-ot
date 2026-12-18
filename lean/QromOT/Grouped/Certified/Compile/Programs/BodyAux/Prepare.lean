import QromOT.Grouped.Certified.Compile.Programs.BodyAux.Sender
import QromOT.Grouped.Certified.Compile.Kernel.Linear

/-! # X1p2a: `Reads.prepare` compiled

At the masked codec of `shape k`, `Reads.prepare s δ i a` is one `.pad` fetch at the codec
randomness `r = s.randomness i a`, followed by `pack`: the result is `(r, M + m)` for the fetched
pad pair `m` and the label vector `M j = s.base (coord (i, j)) + bits a j • δ` (`prepare_eq`).
Word kernels `padInWord`, `plainWord`, `prepOutWord` with exactness, and the compiled form
`Compiled.prepareAt` over any fetcher.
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
open FourWay.LayoutKernel (rowsWord rowsWord_ppt rowsWord_exact scaleWord scaleWord_ppt
  scaleWord_exact packWord packWord_ppt packProgram_exact)
open FourWay.LinearWord (addWord addWord_ppt addWord_bitsPi)
open FourWay.State (sender)

namespace BodyAux

/-- The `.pad` input word: input `(k, sender, group, branch)`. -/
def padInWord (k : ℕ) (sw gw dw : List Bool) : List Bool := gw ++ (dw ++ randAt k sw gw dw)

theorem padInWord_exact (k : ℕ) (s : (shape k).Sender) (g : Fin (n k)) (a : Layout.Digit) :
    padInWord k (word (sender k) s) (word (groupCode k) g) (word digitCode a) =
      word (inputCode k .pad) (g, a, s.randomness g a) := by
  unfold padInWord
  rw [randAt_exact]
  exact ((word_prod (groupCode k) (digitCode.prod (bitsCode (label k))) (g, a, s.randomness g a)).trans
    (congrArg (word (groupCode k) g ++ ·)
      (word_prod digitCode (bitsCode (label k)) (a, s.randomness g a)))).symm

theorem padInWord_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {sw gw dw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hsw : ComputableInPolyTime sw e encBits)
    (hgw : ComputableInPolyTime gw e encBits) (hdw : ComputableInPolyTime dw e encBits) :
    ComputableInPolyTime (fun x => padInWord (k x) (sw x) (gw x) (dw x)) e encBits :=
  bitsAppend hgw (bitsAppend hdw (randAt_ppt hk hsw hgw hdw))

/-- The label vector of group `g` and branch `a`: input `(k, sender, group, branch, δ)`. -/
def plainWord (k : ℕ) (sw gw dw δw : List Bool) : List Bool :=
  addWord (rowsWord (k, baseWord k sw, gw)) (scaleWord (k, dw, δw))

theorem plainWord_exact (k : ℕ) (s : (shape k).Sender) (g : Fin (n k)) (a : Layout.Digit)
    (δ : (batch k).L) :
    plainWord k (word (sender k) s) (word (groupCode k) g) (word digitCode a)
        (word (bitsCode (label k)) δ) =
      word ((bitsCode (label k)).pi 2)
        (fun j => s.base ((shape k).coord (g, j)) + (shape k).bits a j • δ) := by
  unfold plainWord
  rw [baseWord_exact]
  have h1 : rowsWord (k, word (State.sndBase k) s.base, word (groupCode k) g) =
      word ((bitsCode (label k)).pi 2) (fun j => s.base ((shape k).coord (g, j))) :=
    rowsWord_exact k s.base g
  have h2 : scaleWord (k, word digitCode a, word (bitsCode (label k)) δ) =
      word ((bitsCode (label k)).pi 2) (fun j => (shape k).bits a j • δ) :=
    scaleWord_exact k a δ
  exact (congrArg₂ addWord h1 h2).trans (addWord_bitsPi _ _)

theorem plainWord_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {sw gw dw δw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hsw : ComputableInPolyTime sw e encBits)
    (hgw : ComputableInPolyTime gw e encBits) (hdw : ComputableInPolyTime dw e encBits)
    (hδw : ComputableInPolyTime δw e encBits) :
    ComputableInPolyTime (fun x => plainWord (k x) (sw x) (gw x) (dw x) (δw x)) e encBits :=
  addWord_ppt (rowsWord_ppt.comp (hk.prod ((baseWord_ppt hk hsw).prod hgw)))
    (scaleWord_ppt.comp (hk.prod (hdw.prod hδw)))

/-- The prepared pair: input `(k, sender, group, branch, δ, pad answer)`. -/
def prepOutWord (k : ℕ) (sw gw dw δw mw : List Bool) : List Bool :=
  packWord (k, randAt k sw gw dw, mw, plainWord k sw gw dw δw)

theorem prepOutWord_exact (k : ℕ) (s : (shape k).Sender) (g : Fin (n k)) (a : Layout.Digit)
    (δ : (batch k).L) (m : Fin 2 → (batch k).L) :
    prepOutWord k (word (sender k) s) (word (groupCode k) g) (word digitCode a)
        (word (bitsCode (label k)) δ) (word ((bitsCode (label k)).pi 2) m) =
      word ((batch k).labCode.prod ((batch k).labCode.pi 2))
        ((shape k).codec.pack (fun _ => m) (s.randomness g a)
          (fun j => s.base ((shape k).coord (g, j)) + (shape k).bits a j • δ)) := by
  unfold prepOutWord
  rw [randAt_exact, plainWord_exact]
  exact packProgram_exact k (fun _ => m) (s.randomness g a) _

theorem prepOutWord_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ}
    {sw gw dw δw mw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hsw : ComputableInPolyTime sw e encBits)
    (hgw : ComputableInPolyTime gw e encBits) (hdw : ComputableInPolyTime dw e encBits)
    (hδw : ComputableInPolyTime δw e encBits) (hmw : ComputableInPolyTime mw e encBits) :
    ComputableInPolyTime (fun x => prepOutWord (k x) (sw x) (gw x) (dw x) (δw x) (mw x)) e
      encBits :=
  packWord_ppt.comp (hk.prod ((randAt_ppt hk hsw hgw hdw).prod (hmw.prod
    (plainWord_ppt hk hsw hgw hdw hδw))))

end BodyAux

/-! ### The compiled preparation -/

section Compiled
open BodyAux
variable {Op : Type} [DecidableEq Op] {β : Type} {e : β ↪ List Bool} {κ : β → ℕ}

/-- At the masked codec, `Reads.prepare` is one mapped `.pad` fetch. -/
theorem prepare_eq {k : ℕ} (s : (shape k).Sender) (δ : (batch k).L) (g : (shape k).G)
    (a : (shape k).A) :
    Reads.prepare s δ g a =
      (fun m => (shape k).codec.pack (fun _ => m) (s.randomness g a)
          (fun j => s.base ((shape k).coord (g, j)) + (shape k).bits a j • δ)) <$>
        Reads.fetch (shape k) .pad (g, a, s.randomness g a) := by
  unfold Reads.prepare
  rw [LayoutKernel.readPad_input]
  simp only [map_eq_bind_pure_comp, bind_assoc]
  rfl

theorem NoSample.prepare {k : ℕ} (s : (shape k).Sender) (δ : (batch k).L) (g : (shape k).G)
    (a : (shape k).A) : NoSample (Reads.prepare s δ g a) := by
  rw [prepare_eq]
  exact NoSample.map _ (NoSample.fetch _ _ _)

/-- **`Reads.prepare` compiled** over any fetcher, for a sender tape, a label, a group and a
branch given by polynomial-time words. -/
def Compiled.prepareAt (F : Fetcher Op e κ) (hκ : ComputableInPolyTime κ e encUnary)
    (s : (b : β) → (shape (κ b)).Sender)
    (hs : ComputableInPolyTime (fun b => word (sender (κ b)) (s b)) e encBits)
    (δ : (b : β) → (batch (κ b)).L)
    (hδ : ComputableInPolyTime (fun b => word (bitsCode (label (κ b))) (δ b)) e encBits)
    (g : (b : β) → Fin (n (κ b)))
    (hg : ComputableInPolyTime (fun b => word (groupCode (κ b)) (g b)) e encBits)
    (d : β → Layout.Digit)
    (hd : ComputableInPolyTime (fun b => word digitCode (d b)) e encBits) :
    Compiled F (fun b => (batch (κ b)).labCode.prod ((batch (κ b)).labCode.pi 2))
      (fun b => Reads.prepare (s b) (δ b) (g b) (d b)) :=
  have f₁ := ComputableInPolyTime.fst e encBits
  Compiled.ofEq F (Compiled.map F
    (Compiled.fetch F hκ .pad (fun b => (g b, d b, (s b).randomness (g b) (d b)))
      ((padInWord_ppt hκ hs hg hd).of_enc_eq fun b =>
        congrArg encBits (padInWord_exact (κ b) (s b) (g b) (d b)).symm))
    (fun b m => (shape (κ b)).codec.pack (fun _ => m) ((s b).randomness (g b) (d b))
      (fun j => (s b).base ((shape (κ b)).coord (g b, j)) + (shape (κ b)).bits (d b) j • δ b))
    (fun x => prepOutWord (κ x.1) (word (sender (κ x.1)) (s x.1)) (word (groupCode (κ x.1)) (g x.1))
      (word digitCode (d x.1)) (word (bitsCode (label (κ x.1))) (δ x.1)) x.2)
    (prepOutWord_ppt (hκ.comp f₁) (hs.comp f₁) (hg.comp f₁) (hd.comp f₁) (hδ.comp f₁)
      (ComputableInPolyTime.snd e encBits))
    fun b m => prepOutWord_exact (κ b) (s b) (g b) (d b) (δ b) m)
    fun b => (prepare_eq (s b) (δ b) (g b) (d b)).symm

end Compiled

end QromOT.BatchOT.Grouped.Lattice.Certified
