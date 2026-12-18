import QromOT.Grouped.Certified.Compile.Kernel.LinearAux.Mix
import QromOT.Grouped.Certified.Sample.Codes

/-! # X1k2 (part 2): label words of `batch k`

Labels are `Bits (label k)` under `(batch k).labCode = bitsCode (label k)`.

* `piBit`: the public bit `(batch k).π x = x 0`, the first bit of the word (`piBit_exact`);
* `lamWord δ v z`: `lam (batch k).π δ v z = z + (v + π z) • δ` (`lamWord_exact`);
* `tweakWord`: `(batch k).tweak v = Fin.cons 0 v` from the tweak answer `answerCode k .tweak`
  (`tweakWord_exact`);
* `diffWord`: the label of the sender's difference from its code `Sample.diffCode k`, which
  omits the first bit `δ 0 = 1` (`diffWord_exact`, from `Sample.word_diff`);
* `deltaWord`: the actual difference `s.difference.val + P.tweak v` of `Reads.reply`
  (`deltaWord_exact`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.LinearWord

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq FS.Growing FS.Asym.Narrow.BinaryWords
open QromOT.BatchOT.Global
open CertifiedNetworkPorts (word)
open FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit bitBranch)

variable {I : Type} {e : I ↪ List Bool}

theorem word_zmod2 (b : ZMod 2) : word zmod2Code b = [branchBit b] := by
  fin_cases b <;> rfl

/-- The label word: the first bit, then the rest. -/
theorem word_label (k : ℕ) (x : (batch k).L) :
    word (batch k).labCode x =
      branchBit (x (0 : Fin (tail k + 1))) :: List.ofFn (fun i : Fin (tail k) => branchBit (x i.succ)) := by
  change word (bitsCode (tail k + 1)) x = _
  rw [word_bits, List.ofFn_succ]

/-! ## The public bit -/

/-- `π x = x 0`: the first bit of the label word. -/
def piBit (u : List Bool) : Bool := u.headD false

theorem piBit_ppt {u : I → List Bool} (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x => piBit (u x)) e encBool :=
  (headD false).comp hu

theorem piBit_exact (k : ℕ) (x : (batch k).L) :
    piBit (word (batch k).labCode x) = branchBit ((batch k).π x) := by
  rw [word_label]
  rfl

/-- The public bit as a `zmod2Code` word. -/
def piWord (u : List Bool) : List Bool := [piBit u]

theorem piWord_ppt {u : I → List Bool} (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x => piWord (u x)) e encBits :=
  bitsCons (piBit_ppt hu) (const [])

theorem piWord_exact (k : ℕ) (x : (batch k).L) :
    piWord (word (batch k).labCode x) = word zmod2Code ((batch k).π x) := by
  rw [piWord, piBit_exact, word_zmod2]

/-! ## The slot label `lam` -/

/-- `lam π δ v z = z + (v + π z) • δ`, with `v` a branch bit. -/
def lamWord (δ : List Bool) (v : Bool) (z : List Bool) : List Bool :=
  maskAddWord z (Bool.xor v (piBit z)) δ

theorem lamWord_ppt {δ z : I → List Bool} {v : I → Bool}
    (hδ : ComputableInPolyTime δ e encBits) (hv : ComputableInPolyTime v e encBool)
    (hz : ComputableInPolyTime z e encBits) :
    ComputableInPolyTime (fun x => lamWord (δ x) (v x) (z x)) e encBits :=
  maskAddWord_ppt hz (bool_xor.comp (hv.prod (piBit_ppt hz))) hδ

theorem lamWord_exact (k : ℕ) (δ : (batch k).L) (b : ZMod 2) (z : (batch k).L) :
    lamWord (word (batch k).labCode δ) (branchBit b) (word (batch k).labCode z) =
      word (batch k).labCode (lam (batch k).π δ b z) := by
  rw [lamWord, piBit_exact, ← branch_add]
  exact maskAddWord_exact (m := label k) z (b + (batch k).π z) δ

/-! ## The tweak and the sender's difference -/

/-- `tweak v = Fin.cons 0 v`. -/
def tweakWord (w : List Bool) : List Bool := false :: w

theorem tweakWord_ppt {w : I → List Bool} (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => tweakWord (w x)) e encBits :=
  bitsCons (const false) hw

theorem tweakWord_exact (k : ℕ) (v : (batch k).TweakVal) :
    tweakWord (word (answerCode k .tweak) v) = word (batch k).labCode ((batch k).tweak v) := by
  rw [word_label]
  change false :: word (bitsCode (tail k)) v = _
  rw [word_bits]
  rfl

/-- The label of the sender's difference: `true`, then its code word. -/
def diffWord (w : List Bool) : List Bool := true :: w

theorem diffWord_ppt {w : I → List Bool} (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => diffWord (w x)) e encBits :=
  bitsCons (const true) hw

theorem diffWord_exact (k : ℕ) (δ : {δ : (batch k).L // (batch k).π δ = 1}) :
    diffWord (word (Sample.diffCode k) δ) = word (batch k).labCode δ.1 :=
  (Sample.word_diff k δ).symm

/-- The actual difference `s.difference.val + P.tweak v` of `Reads.reply`, from the difference
code and the tweak answer. -/
def deltaWord (d t : List Bool) : List Bool := addWord (diffWord d) (tweakWord t)

theorem deltaWord_ppt {d t : I → List Bool} (hd : ComputableInPolyTime d e encBits)
    (ht : ComputableInPolyTime t e encBits) :
    ComputableInPolyTime (fun x => deltaWord (d x) (t x)) e encBits :=
  addWord_ppt (diffWord_ppt hd) (tweakWord_ppt ht)

theorem deltaWord_exact (k : ℕ) (δ : {δ : (batch k).L // (batch k).π δ = 1})
    (v : (batch k).TweakVal) :
    deltaWord (word (Sample.diffCode k) δ) (word (answerCode k .tweak) v) =
      word (batch k).labCode (δ.1 + (batch k).tweak v) := by
  rw [deltaWord, diffWord_exact, tweakWord_exact]
  exact addWord_exact (m := label k) _ _

end QromOT.BatchOT.Grouped.Lattice.FourWay.LinearWord
