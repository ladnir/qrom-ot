import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionGaussBridge

/-! Uniform encoded masked homogeneous system consumed by the class search. -/
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib Cslib.Complexity.XORSAT.Dense EchoOT.BatchOT
open Turing.MultiTapeTM ComputableInPolyTime

def excludedWords (n : ℕ) (mask : List Bool) : System :=
  ((List.range n).filter (fun i => !(mask[i]?.getD false))).map fun i =>
    ⟨(List.range n).map (fun j => decide (j = i)),false⟩

def activeWords (cols : List (List Bool × Bool)) : System :=
  (cols.filter Prod.snd).map fun x => ⟨x.1,false⟩

def maskedKernel (n : ℕ) (cols : List (List Bool × Bool)) (mask : List Bool) : Bool :=
  kernelNonzero ⟨n,activeWords cols ++ excludedWords n mask⟩

theorem excludedWords_ppt :
    ComputableInPolyTime (fun p : ℕ × List Bool => excludedWords p.1 p.2)
      (encProd encUnary encBits) encSystem := by
  unfold excludedWords
  fun_prop

theorem activeWords_ppt :
    ComputableInPolyTime activeWords (encList (encProd encBits encBool)) encSystem := by
  unfold activeWords
  fun_prop

theorem maskedKernel_ppt :
    ComputableInPolyTime (fun p : ℕ × List (List Bool × Bool) × List Bool => maskedKernel p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList (encProd encBits encBool)) encBits)) encBool := by
  apply kernelNonzero_ppt.comp
  unfold activeWords
  have he := excludedWords_ppt
  have ha := activeWords_ppt
  fun_prop

private theorem range_as_finRange {X : Type} (n : ℕ) (f : ℕ → X) :
    (List.range n).map f = (List.finRange n).map (fun j => f j.val) := by
  rw [List.map_range_eq_ofFn,List.finRange,List.map_ofFn]
  rfl

theorem excludedWords_exact {n : ℕ} (mask : Fin n → Bool) :
    excludedWords n (List.ofFn mask) = systemRows (GaussF2.exclusions mask) := by
  have r : List.range n = (List.finRange n).map Fin.val := by
    calc
      _ = (List.range n).map id := (List.map_id _).symm
      _ = _ := range_as_finRange n id
  unfold excludedWords systemRows GaussF2.exclusions
  rw [r,List.filter_map,List.map_map,List.map_map]
  congr 1
  · funext i
    apply congrArg (fun x => (⟨x,false⟩ : Row))
    rw [List.map_map,List.finRange,List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    simp [GaussF2.unitEqn,Fin.ext_iff]
  · apply congrArg (fun f => (List.finRange n).filter f)
    funext i
    simp

theorem activeWords_exact {m n : ℕ} (a : Fin m → GaussF2.Eqn n) (eqs : Fin m → Bool) :
    activeWords ((List.finRange m).map fun j => (List.ofFn (a j),eqs j)) =
      systemRows (((List.finRange m).filter eqs).map a) := by
  simp only [activeWords,List.filter_map,List.map_map,systemRows]
  rfl

theorem maskedKernel_exact {m n : ℕ} (a : Fin m → GaussF2.Eqn n) (eqs : Fin m → Bool) (mask : Fin n → Bool) :
    maskedKernel n ((List.finRange m).map fun j => (List.ofFn (a j),eqs j)) (List.ofFn mask) =
      (GaussF2.findNonzeroOn mask (((List.finRange m).filter eqs).map a)).isSome := by
  rw [maskedKernel,activeWords_exact,excludedWords_exact,GaussF2.findNonzeroOn]
  simpa only [systemRows,List.map_append] using
    kernelNonzero_isSome (((List.finRange m).filter eqs).map a ++ GaussF2.exclusions mask)

end EchoOT.BatchOT.Global.M6SimQPTExplicit
