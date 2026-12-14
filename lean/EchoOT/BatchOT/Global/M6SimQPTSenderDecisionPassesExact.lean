import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionResult

namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact CorruptSender
open M6NetworkCodecs M6NetworkPorts M6HonestQPTState M6HonestQPTField M6HonestQPTTags
open M6HonestQPTOrder M6HonestQPTReadWord M6HonestQPTRecord M6HonestQPTSparse

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {Sid : Type} [Session Sid]

theorem decisionPasses_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (seed : (F k).Seed) (ks : (F k).Row → ZMod 2 → (F k).KeyCoins)
    (f : (F k).Flight4) (b : (F k).Row → ZMod 2) (t : List (Entry (F k))) :
    let V := (table (R.fallback k) t).viewAt f.1.1 seed
    let cols := checkColumns A B I k (mainWord (F k) .checkExp V.checkVal)
      (word (rows (F k) (F k).labCode) (labelsAt V ks f.1 b))
    decisionPasses sid R A B I k (word (F k).saltCode f.1.1) (word (F k).seedCode seed)
      (word (tagVector (F k) (D k)) f.2) cols (t.map (entry sid)) = passes V ks f b := by
  dsimp only
  rw [decisionPasses,checkColumns_exact]
  let V := (table (R.fallback k) t).viewAt f.1.1 seed
  have one (j : (F k).Check) := plainTagCheck_exact sid R A B I k j f.1.1 seed
    (checkLab V ks f.1 b j) f.2 t
  let cs := (List.finRange (Fintype.card (F k).Check)).map
    (fun i => (List.ofFn (fun x => decide ((F k).column V.checkVal ((D k).checks.symm i) ((F k).rowEnum.symm x) = 1)),
      word (F k).labCode (checkLab V ks f.1 b ((D k).checks.symm i))))
  have col (j : Fin (Fintype.card (F k).Check)) :
      (cs[j.val]?.getD ([],[])).2 = word (F k).labCode (checkLab V ks f.1 b ((D k).checks.symm j)) := by
    simp [cs,List.finRange,List.map_ofFn,j.isLt]
  apply Bool.eq_iff_iff.mpr
  simp only [passes,List.all_eq_true,decide_eq_true_eq]
  let q := fun j => plainTagCheck sid R A B I k j (word (F k).saltCode f.1.1) (word (F k).seedCode seed)
    (cs[j]?.getD ([],[])).2 (word (tagVector (F k) (D k)) f.2) (t.map (entry sid))
  constructor
  · intro h j
    have h' := h ((D k).checks j).val (List.mem_range.mpr ((D k).checks j).isLt)
    change q ((D k).checks j).val = true at h'
    dsimp only [q] at h'
    rw [col ((D k).checks j),Equiv.symm_apply_apply,one j,decide_eq_true_eq] at h'
    exact h'
  · intro h i hi
    let j := (D k).checks.symm ⟨i,List.mem_range.mp hi⟩
    have he : ((D k).checks j).val = i := congrArg Fin.val (Equiv.apply_symm_apply _ _)
    change q i = true
    dsimp only [q]
    rw [← he,col ((D k).checks j),Equiv.symm_apply_apply,one j,decide_eq_true_eq]
    exact h j

end EchoOT.BatchOT.Global.M6SimQPTExplicit
