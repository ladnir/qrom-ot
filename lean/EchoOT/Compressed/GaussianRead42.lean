import EchoOT.Compressed.GaussianBlock42
import EchoOT.Compressed.AsymRead38

/-! # Exact recovery of one independent error tape after the secret -/
noncomputable section
namespace EchoOT.BatchOT.FS.Growing38.Regev
open Cslib Kernel

theorem slice_append {s m t : ℕ} (v : Bits s) (w : Bits (m*t)) (i : Fin m) :
    slice (coin (Fin.append v w)) (s + i.val * t) t =
      List.ofFn (fun j : Fin t => decide (splitTapes m t w i j = 1)) := by
  rw [slice, ← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map]
  apply congrArg List.ofFn
  funext j
  let ix : Fin (m*t) := finProdFinEquiv (i,j)
  have heq : s + i.val * t + j.val = (Fin.natAdd s ix).val := by
    simp [ix,finProdFinEquiv, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm]
  change (coin _).getD (s + i.val * t + j.val) false = decide (w ix = 1)
  have h := atBit_coin (Fin.append v w) (Fin.natAdd s ix).val
  rw [atBit_raw _ (Fin.natAdd s ix), Fin.append_right, atBit_getD, ← heq] at h
  generalize (coin (Fin.append v w)).getD (s + i.val * t + j.val) false = b at *
  generalize w ix = z at *
  fin_cases z <;> cases b <;> first | rfl | contradiction

end EchoOT.BatchOT.FS.Growing38.Regev
