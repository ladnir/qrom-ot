import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionVectorExact

namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact CorruptSender
open M6NetworkCodecs M6NetworkPorts M6HonestQPTState M6HonestQPTField M6HonestQPTTags
open M6HonestQPTReadWord M6HonestQPTSparse M6HonestQPTRecord

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {Sid : Type} [Session Sid]

theorem classCandidate_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D)
    (B : Crypto F D T) (I : CheckIndex F D) (k : ℕ) (cfg : SimConfig (F k)) (hs : cfg.solve.Correct)
    (seed : (F k).Seed) (ks : (F k).Row → ZMod 2 → (F k).KeyCoins) (f : (F k).Flight4)
    (b : (F k).Row → ZMod 2) (delta : (F k).L) (t : List (Entry (F k))) :
    let V := (table (R.fallback k) t).viewAt f.1.1 seed
    let cols := checkColumns A B I k (mainWord (F k) .checkExp V.checkVal)
      (word (rows (F k) (F k).labCode) (labelsAt V ks f.1 b))
    let deltas := List.ofFn (fun i => word (F k).labCode (diff V ks f.1 ((F k).rowEnum.symm i)))
    classCandidate sid R A B I k (word (F k).saltCode f.1.1) (word (F k).seedCode seed)
      (word (tagVector (F k) (D k)) f.2) (word (F k).labCode delta) deltas cols (t.map (entry sid)) =
    decide ((F k).π delta = 1 ∧ (cfg.solve ((F k).column V.checkVal)
      (fun i => decide (diff V ks f.1 i = delta)) (fun j => !tagCond V ks f b delta j)).isSome = true) := by
  dsimp only
  rw [classCandidate,A.parity.exact,branch_word,checkColumns_exact,List.map_ofFn,List.map_range_eq_ofFn]
  let V := (table (R.fallback k) t).viewAt f.1.1 seed
  let a := (F k).column V.checkVal
  let m := fun i => decide (diff V ks f.1 i = delta)
  let e := fun j => !tagCond V ks f b delta j
  have hm : (fun i : Fin (Fintype.card (F k).Row) =>
      decide (word (F k).labCode (diff V ks f.1 ((F k).rowEnum.symm i)) = word (F k).labCode delta)) =
      fun i => m ((F k).rowEnum.symm i) := by
    funext i
    simp only [m,(word (F k).labCode).injective.eq_iff]
  conv_lhs =>
    arg 2
    arg 3
    change List.ofFn (fun i => decide (word (F k).labCode (diff V ks f.1 ((F k).rowEnum.symm i)) = word (F k).labCode delta))
    rw [hm]
  have hc (j : Fin (Fintype.card (F k).Check)) :
      (List.ofFn (fun i => decide (a ((D k).checks.symm j) ((F k).rowEnum.symm i) = 1)),
        !shiftedTagCheck sid R A B I k j.val (word (F k).saltCode f.1.1) (word (F k).seedCode seed)
        (word (F k).labCode (checkLab V ks f.1 b ((D k).checks.symm j))) (word (F k).labCode delta)
        (word (tagVector (F k) (D k)) f.2) (t.map (entry sid))) =
      (List.ofFn (fun i => GaussF2.ofZ (a ((D k).checks.symm j) ((F k).rowEnum.symm i))),e ((D k).checks.symm j)) := by
    have hh := shiftedTagCheck_exact sid R A B I k ((D k).checks.symm j) f.1.1 seed
      (checkLab V ks f.1 b ((D k).checks.symm j)) delta f.2 t
    rw [Equiv.apply_symm_apply] at hh
    rw [hh]
    rfl
  have hg := packedClassCheck_exact (D k).checks cfg.solve hs a m e
  simp only [List.finRange,List.map_ofFn] at hg
  conv_lhs =>
    arg 2
    arg 2
    rw [show List.ofFn _ = List.ofFn (fun j =>
      (List.ofFn (fun i => GaussF2.ofZ (a ((D k).checks.symm j) ((F k).rowEnum.symm i))),e ((D k).checks.symm j))) from by
        congr 1
        funext j
        simp only [List.finRange,List.map_ofFn,List.getElem?_ofFn,j.isLt,dite_true,Option.getD_some,Function.comp_apply]
        exact hc j]
  erw [hg]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  rfl

theorem classSelect_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D)
    (B : Crypto F D T) (I : CheckIndex F D) (k : ℕ) (cfg : SimConfig (F k))
    (hc : cfg.rows = (List.finRange (Fintype.card (F k).Row)).map (F k).rowEnum.symm) (hs : cfg.solve.Correct)
    (seed : (F k).Seed) (ks : (F k).Row → ZMod 2 → (F k).KeyCoins) (f : (F k).Flight4)
    (b : (F k).Row → ZMod 2) (t : List (Entry (F k))) :
    let V := (table (R.fallback k) t).viewAt f.1.1 seed
    let cols := checkColumns A B I k (mainWord (F k) .checkExp V.checkVal)
      (word (rows (F k) (F k).labCode) (labelsAt V ks f.1 b))
    let deltas := List.ofFn (fun i => word (F k).labCode (diff V ks f.1 ((F k).rowEnum.symm i)))
    classSelect sid R A B I k (word (F k).saltCode f.1.1) (word (F k).seedCode seed)
      (word (tagVector (F k) (D k)) f.2) deltas cols (t.map (entry sid)) =
      (findClass cfg V ks f b).map (word (F k).labCode) := by
  dsimp only
  unfold classSelect findClass
  let V := (table (R.fallback k) t).viewAt f.1.1 seed
  let Δ := diff V ks f.1
  let w := word (F k).labCode
  let c := fun i => (F k).π (Δ i) = 1 ∧
    (cfg.solve ((F k).column V.checkVal) (fun j => decide (Δ j = Δ i)) (fun j => !tagCond V ks f b (Δ i) j)).isSome = true
  let ds := List.ofFn (fun i => w (Δ ((F k).rowEnum.symm i)))
  let cols := checkColumns A B I k (mainWord (F k) .checkExp V.checkVal)
    (word (rows (F k) (F k).labCode) (labelsAt V ks f.1 b))
  let q := fun delta => classCandidate sid R A B I k (word (F k).saltCode f.1.1) (word (F k).seedCode seed)
    (word (tagVector (F k) (D k)) f.2) delta ds cols (t.map (entry sid))
  have H (i) : q (w (Δ i)) = decide (c i) := classCandidate_exact sid R A B I k cfg hs seed ks f b (Δ i) t
  change ds.find? q = (cfg.rows.findSome? (fun i => if c i then some (Δ i) else none)).map w
  have hd : ds = cfg.rows.map (w ∘ Δ) := by
    rw [hc,List.map_map,List.finRange,List.map_ofFn]
    rfl
  rw [hd]
  generalize cfg.rows = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.find?_cons,List.findSome?_cons,Function.comp_apply,H]
    by_cases h : c i
    · simp [h]
    · simpa [h] using ih

end EchoOT.BatchOT.Global.M6SimQPTExplicit
