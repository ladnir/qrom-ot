import QromOT.Regev.Encoding.Basic
import QromOT.Efficiency.Passive.Row
import QromOT.Regev.Sound

/-! Concrete masking replaces a ciphertext's two tails. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.RegevField

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open FS.Growing CertifiedPartyUniform HonestQPTField
open CertifiedNetworkPorts (word)

variable (R : Row) (H : ∀ k, Hiding R k)

def tailCode (k : ℕ) : BitCode (rowHiding R k (H k)).Tail :=
  bitsCode (vSize k)

theorem tailWidth : HasWidth (tailCode R H) := bits_width_ppt vSize_ppt

theorem tailFull (k : ℕ) : Function.Surjective (tailCode R H k).enc := bits_full _

theorem tailValidity : HasValidation (tailCode R H) :=
  valid_full (tailWidth R H) (tailFull R H)

def maskTails : PassiveQPT.MaskTails (fun k => rowHiding R k (H k)) (tailCode R H) where
  run x := x.2.1.take (uSize x.1) ++ x.2.2
  ppt := bitsAppend
    (bitsTakeWithInput ((ComputableInPolyTime.snd _ _).fst')
      (uSize_ppt.comp (ComputableInPolyTime.fst _ _)))
    ((ComputableInPolyTime.snd _ _).snd')
  exact k c r := by
    change (word (ctCode k) c).take (uSize k) ++ word ((bitsCode (vSize k)).pi 2) r =
      word (ctCode k) (Passive.hideTails (rowHiding R k (H k)) c (r 0) (r 1))
    have hw : word ((bitsCode (vSize k)).pi 2) r =
        word (bitsCode (vSize k)) (r 0) ++ word (bitsCode (vSize k)) (r 1) := by
      rw [SimQPT.packed_vector]
      rw [show List.finRange 2 = [0,1] by decide]
      simp
    rw [show Passive.hideTails (rowHiding R k (H k)) c (r 0) (r 1) = (c.1,r 0,r 1) by
      simp [Passive.hideTails, rowHiding, replace]]
    simp only [ctCode, word_prod, hw]
    rw [List.take_left' ((length_word (bitsCode (uSize k)) c.1).trans (bits_width (uSize k)))]

end QromOT.BatchOT.Global.RegevField
