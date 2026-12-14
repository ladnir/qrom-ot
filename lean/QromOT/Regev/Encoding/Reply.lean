import QromOT.Regev.Encoding.Inputs
import QromOT.Efficiency.Oracle.Foreign.Family

/-! Full native reply codes and their main-oracle padding. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.RegevField

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open FS.Growing QromOT.BatchOTq CertifiedPartyUniform
open CertifiedNetworkPorts (word)

variable (R : Row)

def replyCode (k : ℕ) : (i : ForeignSeed.Kind) → BitCode (ForeignSeed.Result (params R k) i)
  | .inl .setupRow => bitsCode (aSize k)
  | .inl .setupShared => bitsCode 0
  | .inl .addrH => bitsCode (n k)
  | .inl .addrF => bitsCode (keySize k)
  | .inl .checkExp => gridCode (checks k) (Check.size (rows k) (checks k))
  | .inl .tweakExp => bitsCode (tail k)
  | .inl .bit => bitCode
  | .inl .out => bitsCode (n k)
  | .inr none | .inr (some false) => (BitCode.bits (digest k)).transfer (bitVecEquiv (digest k))
  | .inr (some true) => bitsCode (digest k)

theorem replyFull (k : ℕ) (i : ForeignSeed.Kind) :
    Function.Surjective (replyCode R k i).enc := by
  rcases i with d | (_ | (_ | _))
  · cases d
    · exact bits_full _
    · exact bits_full _
    · exact bits_full _
    · exact bits_full _
    · exact pi_full _ (bits_full _) _
    · exact bits_full _
    · exact bit_full
    · exact bits_full _
  · exact (bitVecEquiv _).surjective
  · exact (bitVecEquiv _).surjective
  · exact bits_full _

theorem replyWidth (i : ForeignSeed.Kind) : HasWidth (fun k => replyCode R k i) := by
  rcases i with d | (_ | (_ | _))
  · cases d
    · exact bits_width_ppt aSize_ppt
    · exact bits_width_ppt (const 0)
    · exact bits_width_ppt n_ppt
    · exact bits_width_ppt keySize_ppt
    · exact width_pi (bits_width_ppt (unary_add' (unary_add' rows_ppt checks_ppt) (const 1))) checks_ppt
    · exact bits_width_ppt tail_ppt
    · exact const 1
    · exact bits_width_ppt n_ppt
  · exact digest_ppt
  · exact digest_ppt
  · exact bits_width_ppt digest_ppt

theorem mainReply_le (k : ℕ) (d : Dom) :
    (replyCode R k (.inl d)).width ≤ (params R k).w := by
  cases d <;> change _ ≤ answers k <;> simp only [replyCode, bits_width, gridCode, BitCode.pi_width]
  all_goals unfold answers
  all_goals try change 1 ≤ _
  all_goals omega

theorem reply_le (k : ℕ) (i : ForeignSeed.Kind) :
    (replyCode R k i).width ≤ GlobalLayout.answerBits (params R k) := by
  rcases i with d | (_ | (_ | _))
  · exact (mainReply_le R k d).trans (Nat.le_max_left _ _)
  · exact (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  · exact (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  · exact (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)

theorem mainReply (k : ℕ) (d : Dom) (x : (params R k).In d) (y : (params R k).Out d) :
    SimQPT.mainWord (P := params R k) ⟨d,x⟩ y =
      word (replyCode R k (.inl d)) y ++
        List.replicate ((params R k).w - (replyCode R k (.inl d)).width) false := by
  have h : SimQPT.mainWord (P := params R k) ⟨d,x⟩ y =
      List.ofFn (bitVecEquiv (answers k) (extend (replyCode R k (.inl d)) (answers k) y)) := by
    cases d <;> rfl
  rw [h, extend, Equiv.apply_symm_apply]
  exact ofFn_padBits (mainReply_le R k d) _

end QromOT.BatchOT.Global.RegevField
