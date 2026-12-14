import QromOT.Efficiency.Simulator.Sender.DecisionGauss
import QromOT.Efficiency.Execution.PartyUniformVector

namespace QromOT.BatchOT.Global.SimQPTExplicit
open Cslib Cslib.Complexity.XORSAT.Dense QromOT.BatchOT
open CertifiedPartyUniform

private theorem listDot_eval {n : ℕ} (e x : Fin n → Bool) :
    BitString.listDot (List.ofFn e) (List.ofFn x) = GaussF2.eval e x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,BitString.listDot_cons]
    change _ + BitString.listDot (List.ofFn (Fin.tail e)) (List.ofFn (Fin.tail x)) = _
    rw [ih]
    rfl

def systemRows {n : ℕ} (sys : GaussF2.System n) : System := sys.map (fun e => ⟨List.ofFn e,false⟩)

theorem holdsRows {n : ℕ} (sys : GaussF2.System n) (x : Fin n → Bool) :
    Holds (systemRows sys) (List.ofFn x) ↔ GaussF2.Sat sys x := by
  constructor
  · intro h e he
    exact (listDot_eval e x) ▸ h ⟨List.ofFn e,false⟩ (List.mem_map.mpr ⟨e,he,rfl⟩)
  · intro h r hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    exact (listDot_eval e x).trans (h e he)

private theorem ofFn_nonzero {n : ℕ} (x : Fin n → Bool) : true ∈ List.ofFn x ↔ x ≠ fun _ => false := by
  simp only [List.mem_ofFn,ne_eq]
  constructor
  · rintro ⟨j,h⟩ eq
    rw [eq] at h
    contradiction
  · intro h
    by_contra hn
    apply h
    funext j
    exact Bool.eq_false_of_not_eq_true (fun hj => hn ⟨j,hj⟩)

theorem kernelNonzero_isSome {n : ℕ} (sys : GaussF2.System n) :
    kernelNonzero ⟨n,systemRows sys⟩ = (GaussF2.findNonzero sys).isSome := by
  have hw : Width n (systemRows sys) := by
    intro e he
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
    exact List.length_ofFn
  have hh : ∀ e ∈ systemRows sys, e.rhs = false := by
    intro e he
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
    rfl
  apply Bool.eq_iff_iff.mpr
  rw [kernelNonzero_exact n _ hw hh]
  cases h : GaussF2.findNonzero sys with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,iff_false]
    rintro ⟨a,ha,hnz,hs⟩
    let x : Fin n → Bool := CertifiedSetupWords.getWord n a
    have hword : List.ofFn x = a := ofFn_getWord ha
    rw [← hword] at hnz hs
    exact ((ofFn_nonzero x).mp hnz) (GaussF2.findNonzero_complete h x ((holdsRows sys x).mp hs))
  | some x =>
    simp only [Option.isSome_some,iff_true]
    obtain ⟨hs,hnz⟩ := GaussF2.findNonzero_sound h
    exact ⟨List.ofFn x,List.length_ofFn,(ofFn_nonzero x).mpr hnz,(holdsRows sys x).mpr hs⟩

end QromOT.BatchOT.Global.SimQPTExplicit
