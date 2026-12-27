import QromOT.Grouped.EightDecodeCount

/-! # Expected witness counts for honest delivery -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH
open Cslib Finset Fallback Soft169.Decoder Suite.Encoding.Decoding
open QromOT.BatchOT.Grouped.Eight.Ring
open QromOT.BatchOTq.Passive.Dec
open scoped Classical
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 2000000

abbrev scheme (S : Suite) := Lattice.suite {S with parity := parity} decoder

def observation (S : Suite) (x : Input (scheme S)) : (Pos → ℕ) × Seed :=
  let (t,a,c,A,o,d) := x
  let H := head A o (triples c.1) c.2.1
  let m := splitTail parity (roundTail (product (triples c.1) (Lattice.publicKey A t,d)) (c.2.2 a))
  (coordinates o (Lattice.secret t) H m.1 d,m.2)

def chargeMean (S : Suite) : ℝ :=
  average (law (S := scheme S) coins Lattice.key.eval)
    (fun x => cost (observation S x).1 (observation S x).2)

theorem group_bound (S : Suite) :
    perGroup (scheme S) coins Lattice.key.eval ≤ chargeMean S := by
  rw [perGroup,toReal_toOuterMeasure_eq_average]
  refine average_mono _ fun x => ?_
  obtain ⟨t,a,c,A,o,d⟩ := x
  let x : Input (scheme S) := ⟨t,a,c,A,o,d⟩
  refine le_trans ?_ (pointwise (observation S x).1 (observation S x).2)
  split
  · rename_i h
    simp only [Set.mem_ofPred_eq,fails,scheme,Lattice.suite,decoder] at h
    rw [ite_eq_left (show decideWord (observation S x).1 ≠ (observation S x).2 from by dsimp only [x,observation]; exact h)]
  · split <;> norm_num

open Suite.Encoding Suite.Encoding.Transcript.MaskGame.Stop

theorem decoder_bound {S : Suite} {Sid : Type} [Fintype Sid] [DecidableEq Sid]
    (E : (scheme S).Encoding Sid) (sid : Sid) (e : ZMod (Fintype.card Coins) ≃ Coins) :
    Honest.decoderError E sid (senderCoins e) Lattice.key ≤
      Fintype.card S.G * (chargeMean S + (2:ℝ)⁻¹ ^ 289) :=
  (fair E sid Lattice.key e).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (group_bound S) _) (Nat.cast_nonneg _))

end QromOT.BatchOT.Grouped.Eight.BCH
