import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionPrep

namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact CorruptSender
open M6NetworkCodecs M6NetworkPorts M6HonestQPTState M6HonestQPTField M6HonestQPTTags
open M6HonestQPTAddrWord M6HonestQPTOrder M6HonestQPTReadWord M6HonestQPTRecord M6HonestQPTSparse

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {Sid : Type} [Session Sid]

private def typedSecond (D : Fields P) (V : View P) (s : P.Seed)
    (ks : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) (b : P.Row → ZMod 2) : List P.Addr :=
  ((List.finRange (Fintype.card P.Check)).map fun j =>
    decisionPoint V s ks f b (none,D.checks.symm j) ::
      (List.finRange (Fintype.card P.Row)).map fun i =>
        decisionPoint V s ks f b (some (P.rowEnum.symm i),D.checks.symm j)).flatten

private theorem typedSecond_toFinset (D : Fields P) (V : View P) (s : P.Seed)
    (ks : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) (b : P.Row → ZMod 2) :
    (typedSecond D V s ks f b).toFinset = decisionTags V s ks f b := by
  ext x
  simp only [typedSecond,decisionTags,List.mem_toFinset,List.mem_flatten,List.mem_map,List.mem_finRange,
    true_and,Finset.mem_image,Finset.mem_univ]
  constructor
  · rintro ⟨_,⟨j,rfl⟩,h⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(none,D.checks.symm j),rfl⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact ⟨(some (P.rowEnum.symm i),D.checks.symm j),rfl⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    cases i with
    | none => exact ⟨_,⟨D.checks j,rfl⟩,List.mem_cons.mpr (Or.inl (by simp))⟩
    | some i => exact ⟨_,⟨D.checks j,rfl⟩,
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨P.rowEnum i,List.mem_finRange _,by simp⟩)⟩

theorem decisionRoundTwo_exact (sid : Sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (V : View (F k)) (s : (F k).Seed)
    (ks : (F k).Row → ZMod 2 → (F k).KeyCoins) (f : (F k).Flight4) (b : (F k).Row → ZMod 2) :
    decisionRoundTwo sid A I k (word (F k).saltCode f.1.1) (word (F k).seedCode s)
      (List.ofFn (fun i => word (F k).labCode (diff V ks f.1 ((F k).rowEnum.symm i))))
      (checkColumns A B I k (mainWord (F k) .checkExp V.checkVal) (word (rows (F k) (F k).labCode) (labelsAt V ks f.1 b))) =
      (readOrder (decisionTags V s ks f b)).map (keyWord sid) := by
  rw [← typedSecond_toFinset (D k),← physicalBatch_exact,decisionRoundTwo,checkColumns_exact]
  congr 1
  rw [typedSecond,List.map_flatten,List.map_map,List.map_range_eq_ofFn,List.finRange,List.map_ofFn]
  rw [List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply,List.map_cons,List.map_ofFn,List.getElem?_ofFn,j.isLt,dite_true,Option.getD_some]
  have hp := plainTagAddr_exact A I k ((D k).checks.symm j) f.1.1 s (checkLab V ks f.1 b ((D k).checks.symm j))
  rw [Equiv.apply_symm_apply] at hp
  erw [hp]
  congr 1
  simp only [List.finRange,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  have hs := shiftedTagAddr_exact A I k ((D k).checks.symm j) f.1.1 s
    (checkLab V ks f.1 b ((D k).checks.symm j)) (diff V ks f.1 ((F k).rowEnum.symm i))
  rw [Equiv.apply_symm_apply] at hs
  exact hs

end EchoOT.BatchOT.Global.M6SimQPTExplicit
