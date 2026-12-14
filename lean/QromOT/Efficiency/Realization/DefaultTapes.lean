import QromOT.Efficiency.Realization.InitFamily

/-! Sample the real protocol's initial tapes from the shared primitive samplers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedStrictDefault

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTState (TapeFields rows sendCoins recvCoins)
open HonestQPTFrame (FieldWidths)
open CertifiedFixedCodec HonestQPTFamily CertifiedProfile PassiveQPTInit
open Turing.MultiTapeTM ComputableInPolyTime
open scoped ENNReal NNReal

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, Receiver.Rows.RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}
  [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] [∀ k, Nonempty (F k).Salt]
  [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  {encS : ∀ k, ProbComp (F k).EncCoins} {keyS : ∀ k, ProbComp (F k).KeyCoins}
  (w : FieldWidths F D T) (sc : HonestFields (T := T) (D := D) (tail := tail) encS keyS)

def recvCoinsDraw :
    EncodedSampler (fun k => recvCoins (F k) (T k) (D k)) (fun k => (recvCoinsS (F k) (keyS k)).eval) := by
  let s := (EncodedSampler.bit.uniformRows (F := F) w.rows).prod
    ((sc.keygen.rowSample (F := F) w.rows).prod
      ((sc.pad.uniformRows (F := F) w.rows).prod ((sc.pad.uniformRows (F := F) w.rows).prod
        (sc.seed.prod sc.outSeed))))
  refine (s.transfer _).withLaw fun k => ?_
  simp [recvCoinsS, ProbComp.eval_uniform, ProbComp.eval_bind, PMF.map_bind, PMF.map_comp, Function.comp_def]

theorem sendError (a : ScalarAccuracy sc) (k : ℕ) :
    (sendCoinsDraw w sc).error k ≤ PassiveQPTInit.simError sc a k := by
  refine le_trans ?_ (primitiveError_bound sc w a k)
  unfold primitiveError
  have h0 : (sendCoinsDraw w sc).error k ≤
      (passiveNonce w sc).error k + sc.seed.error k + sc.outSeed.error k + (sendTape w sc).error k :=
    le_add_self
  exact h0.trans (by
    repeat first | exact le_rfl | apply le_trans _ le_self_add)

theorem recvError (a : ScalarAccuracy sc) (k : ℕ) :
    (recvCoinsDraw w sc).error k ≤ PassiveQPTInit.simError sc a k := by
  let R : ℝ≥0∞ := Fintype.card (F k).Row
  let e : ℝ≥0∞ := a.bound k
  change R * 0 + (R * sc.keygen.error k + (R * sc.pad.error k + (R * sc.pad.error k +
    (sc.seed.error k + sc.outSeed.error k)))) ≤ _
  calc
    _ ≤ R * 0 + (R * e + (R * e + (R * e + (e + e)))) := by
      gcongr <;> first | exact a.keygen k | exact a.pad k | exact a.seed k | exact a.outSeed k
    _ = e * (3 * R + 2) := by ring
    _ ≤ e * (18 * R + (F k).n + 11) := by
      have hh : 3 * R + 2 ≤ 18 * R + (F k).n + 11 := by
        have hr : (3 : ℝ≥0∞) * R ≤ 18 * R := by gcongr; norm_num
        exact add_le_add (hr.trans le_self_add) (by norm_num)
      exact mul_le_mul_of_nonneg_left hh bot_le
    _ = _ := by simp [PassiveQPTInit.simError,PassiveQPTInit.multiplicity,R,e,ENNReal.coe_mul,Nat.cast_add,Nat.cast_mul]

end QromOT.BatchOT.Global.CertifiedStrictDefault
