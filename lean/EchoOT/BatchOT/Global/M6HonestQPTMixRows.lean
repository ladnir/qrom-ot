import EchoOT.BatchOT.Global.M6HonestQPTFirstActivation
import EchoOT.BatchOT.Global.M6HonestQPTMix

/-! Indexed inner products driven by packed row and column words. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTField

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, M6NetworkCodecs.Fields (F k)}

private theorem word_fold (A : Algebra F D) (k : ℕ) {J : Type} (as : J → ZMod 2)
    (zs : J → (F k).L) (xs : List J) (z : (F k).L) :
    (xs.map (fun j => (word zmod2Code (as j),word (F k).labCode (zs j)))).foldl
      (mixStep A k) (word (F k).labCode z) =
      word (F k).labCode (z + (xs.map (fun j => as j • zs j)).sum) := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.foldl_cons,mixStep_exact,ih,List.sum_cons,add_assoc]

def mixRows (A : Algebra F D) (k : ℕ) (term : ℕ → Term) : Word :=
  mixWord A k ((List.range (Fintype.card (F k).Row)).map term)

theorem mixRows_exact (A : Algebra F D) (k : ℕ) (term : ℕ → Term)
    (weights : (F k).Row → ZMod 2) (labels : (F k).Row → (F k).L)
    (ht : ∀ i, term ((F k).rowEnum i).val = (word zmod2Code (weights i),word (F k).labCode (labels i))) :
    mixRows A k term = word (F k).labCode (mix weights labels) := by
  let es := List.finRange (Fintype.card (F k).Row) |>.map (F k).rowEnum.symm
  have hterms : (List.range (Fintype.card (F k).Row)).map term =
      es.map (fun i => (word zmod2Code (weights i),word (F k).labCode (labels i))) := by
    unfold es
    rw [List.map_range_eq_ofFn,List.map_map]
    change _ = (List.ofFn id).map _
    rw [List.map_ofFn]
    congr 1
    funext i
    simpa only [Equiv.apply_symm_apply,Function.comp_apply,id_eq] using ht ((F k).rowEnum.symm i)
  rw [mixRows,hterms,mixWord,A.zero_exact,word_fold,zero_add]
  congr 1
  have hperm : es.Perm (Finset.univ : Finset (F k).Row).toList := by
    refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).2 ?_
    · exact (List.nodup_finRange _).map (F k).rowEnum.symm.injective
    · intro i
      simp [es,List.mem_map,Equiv.symm_apply_eq]
  rw [(hperm.map fun i => weights i • labels i).sum_eq]
  simp [mix]

theorem mixRows_lift (A : Algebra F D)
    (hwidth : ComputableInPolyTime (fun k => (F k).labCode.width) encUnary encUnary)
    (hcount : ComputableInPolyTime (fun k => Fintype.card (F k).Row) encUnary encUnary)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {term : α → ℕ → Term}
    (hk : ComputableInPolyTime k input encUnary)
    (ht : ComputableInPolyTime (fun p : α × ℕ => term p.1 p.2) (encProd input encUnary) encTerm) :
    ComputableInPolyTime (fun a => mixRows A (k a) (term a)) input encBits := by
  exact mixWord_lift A hwidth hk
    (mapWithInput (ComputableInPolyTime.range.comp (hcount.comp hk)) (f := term) ht)

end EchoOT.BatchOT.Global.M6HonestQPTField
