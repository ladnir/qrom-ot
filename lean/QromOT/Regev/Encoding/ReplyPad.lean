import QromOT.Regev.Encoding.Reply
import QromOT.Regev.Oracle.Frame

/-! Authenticated answer padding in the public word order. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.RegevField

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open FS.Growing QromOT.BatchOTq CertifiedPartyUniform
open CertifiedNetworkPorts (word)

variable {P : Params} {Sid : Type} [Session Sid]

theorem padAnswer (h : HashPort) (y : Fin (h.outputBits P) → Bool) :
    List.ofFn (GlobalLayout.pad (Sid := Sid) h y) =
      List.ofFn y ++ List.replicate (GlobalLayout.answerBits P - h.outputBits P) false := by
  have hle : h.outputBits P ≤ GlobalLayout.answerBits P := by
    cases h <;> simp [HashPort.outputBits, GlobalLayout.answerBits, le_max_iff]
  let u := Fin.append y (fun _ : Fin (GlobalLayout.answerBits P - h.outputBits P) => false)
  have hlen := Nat.add_sub_of_le hle
  have hu : List.ofFn (GlobalLayout.pad (Sid := Sid) h y) = List.ofFn u := by
    change List.ofFn (fun i => u (Fin.cast hlen.symm i)) = _
    apply List.ext_getElem
    · exact (List.length_ofFn.trans hlen.symm).trans List.length_ofFn.symm
    · intro i hi hj
      simp only [List.getElem_ofFn]
      rfl
  rw [hu]
  simp only [u, List.ofFn_fin_append, List.ofFn_const]

theorem mainReplyPadded (R : Row) (k : ℕ) (d : Dom)
    (x : (params R k).In d) (y : (params R k).Out d) :
    List.ofFn (AuthenticatedLayout.encodeAnswer (Sid := Sid)
      (⟨.main,⟨d,x⟩⟩ : AuthenticatedLayout.Key (params R k)) y) =
      word (replyCode R k (.inl d)) y ++
        List.replicate (GlobalLayout.answerBits (params R k) - (replyCode R k (.inl d)).width) false := by
  change List.ofFn (GlobalLayout.pad (Sid := Sid) .main (Compact.mainEnc (params R k) ⟨d,x⟩ y)) = _
  rw [padAnswer, show List.ofFn (Compact.mainEnc (params R k) ⟨d,x⟩ y) =
    SimQPT.mainWord ⟨d,x⟩ y from rfl, mainReply, List.append_assoc, ← List.replicate_add]
  have h₁ := mainReply_le R k d
  have h₂ : (params R k).w ≤ GlobalLayout.answerBits (params R k) := Nat.le_max_left _ _
  have hsub : ((params R k).w - (replyCode R k (.inl d)).width) +
      (GlobalLayout.answerBits (params R k) - (params R k).w) =
      GlobalLayout.answerBits (params R k) - (replyCode R k (.inl d)).width := by omega
  rw [show HashPort.main.outputBits (params R k) = (params R k).w by rfl, hsub]

theorem replyPadded (R : Row) (k : ℕ) (i : ForeignSeed.Kind)
    (x : ForeignSeed.Arg (params R k) i) (y : ForeignSeed.Result (params R k) i) :
    List.ofFn (AuthenticatedLayout.encodeAnswer (Sid := Sid) (RegevGates.key (params R k) i x)
      (RegevGates.val (params R k) i x y)) =
      word (replyCode R k i) y ++ List.replicate
        (GlobalLayout.answerBits (params R k) - (replyCode R k i).width) false := by
  rcases i with d | (_ | (_ | _))
  · exact mainReplyPadded R k d x y
  · exact padAnswer (P := params R k) (Sid := Sid) .bind (bitVecEquiv (digest k) y)
  · exact padAnswer (P := params R k) (Sid := Sid) .first (bitVecEquiv (digest k) y)
  · exact padAnswer (P := params R k) (Sid := Sid) .challenge (code (params R k).Seed y)

end QromOT.BatchOT.Global.RegevField
